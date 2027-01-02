#!/usr/bin/env bash
# Runs the examples and certifies programs at the limits of the JIT with a small native stack.
# Every invocation gets its own directory below the work directory and keeps it after a failure.
# usage: scripts/limits.sh [WORK_DIRECTORY]
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
work=${1:-$root/build/limits}
mkdir -p "$work"
work=$(mktemp -d "$(cd "$work" && pwd)/run.XXXXXX")
ulimit -s 4096

# Sets the variable `$1` to `$3` copies of `$2`. Without a subshell, a failure ends the script.
repeat() {
  local -n result=$1
  local text=$2 count=$3 length=$((${#2} * $3))
  result=''
  while [ "$count" -gt 0 ]; do
    if [ $((count % 2)) -eq 1 ]; then result+=$text; fi
    text+=$text
    count=$((count / 2))
  done
  if [ "${#result}" != "$length" ]; then
    echo "$1 has ${#result} characters instead of $length"
    return 1
  fi
}

# A command that hangs ends with exit code 124, which no case expects.
jit() { timeout -k 5 120 "$root/build/jit-blood" "$@"; }
checker() { timeout -k 5 120 "$root/proof/.lake/build/bin/certify" "$@"; }

expect() {
  local name=$1 wanted=$2 status=0 out err
  shift 2
  rm -f "$work/$name.out" "$work/$name.err"
  exec {out}>"$work/$name.out" {err}>"$work/$name.err"
  "$@" >&"$out" 2>&"$err" || status=$?
  exec {out}>&- {err}>&-
  if [ "$status" != "$wanted" ]; then
    echo "$name: exit code $status instead of $wanted, see $work/$name.err"
    return 1
  fi
  echo "$name: exit code $wanted as expected"
}

# Like `expect` for a successful command that prints exactly the line `wanted`.
returns() {
  local name=$1 wanted=$2
  shift 2
  expect "$name" 0 "$@"
  printf '%s\n' "$wanted" | cmp - "$work/$name.out"
  cmp /dev/null "$work/$name.err"
}

# Like `expect` for a program that ends with the trap `wanted`, with or without its place.
traps() {
  local name=$1 wanted=$2
  shift 2
  expect "$name" 101 "$@"
  printf 'trap: %s\n' "$wanted" | cmp - <(sed -E 's/ at .+:[0-9]+:[0-9]+$//' "$work/$name.err")
  cmp /dev/null "$work/$name.out"
}

# Like `expect` for exit code `status` with exactly the message `wanted`.
complains() {
  local name=$1 status=$2 wanted=$3
  shift 3
  expect "$name" "$status" "$@"
  printf 'jit-blood: %s\n' "$wanted" | cmp - "$work/$name.err"
  cmp /dev/null "$work/$name.out"
}

# A refusal, which comes before the program runs.
refuses() {
  local name=$1
  shift
  complains "$name" 2 "$@"
}

# A run that breaks off.
breaks_off() {
  local name=$1
  shift
  complains "$name" 1 "$@"
}

# Whether a certificate has exactly `functions` functions and `nodes` nodes.
has_size() {
  local name=$1 functions=$2 nodes=$3 size
  size=$(awk '/^fn / { functions++ } NR > 2 && !functions { nodes++ } END { print functions + 0, nodes + 0 }' "$work/$name.cert")
  [ "$size" = "$functions $nodes" ]
}

# Entry, status, value and spent fuel of the only run in a certificate.
recorded_run() {
  awk '/^entry / { entry = $2 }
    /^run / { runs++; fuel = $2 }
    /^end / { print entry, $2, $3, fuel - $4 }
    END { if (runs != 1) print runs + 0, "runs" }' "$work/$1.cert"
}

# The context and the arguments that a certificate has to record for these options of the JIT.
inputs() {
  local context='' numbers=''
  while [ $# -gt 0 ]; do
    case $1 in
    --context)
      context=$(od -An -v -tx1 "$2" | tr -d ' \n')
      shift
      ;;
    --*) shift ;;
    *) numbers+=" $1" ;;
    esac
    shift
  done
  echo "${context:--}$numbers"
}

# Whether the last line of a certificate has its end.
is_complete() {
  if [ -n "$(tail -c 1 "$2")" ]; then
    echo "$1: the last line of the certificate is incomplete"
    return 1
  fi
}

# Certifies a program of this size whose first function runs, spends `fuel` units and ends
# with `status` and `value`.
certify() {
  local name=$1 functions=$2 nodes=$3 status=$4 value=$5 fuel=$6 wanted=$7 bytes
  shift 7
  expect "$name.certificate" 0 jit certificate "$work/$name.blood" "$@" --observe
  cmp /dev/null "$work/$name.certificate.err"
  mv "$work/$name.certificate.out" "$work/$name.cert"
  is_complete "$name" "$work/$name.cert"
  if [ "$(recorded_run "$name")" != "0 $status $value $fuel" ]; then
    echo "$name: the certificate records '$(recorded_run "$name")' instead of '0 $status $value $fuel'"
    return 1
  fi
  if [ "$(sed -n 's/^run [0-9]* 10000 //p' "$work/$name.cert")" != "$(inputs "$@")" ]; then
    echo "$name: the certificate records other arguments or another context"
    return 1
  fi
  if ! has_size "$name" "$functions" "$nodes"; then
    echo "$name: the certificate does not have $functions functions and $nodes nodes"
    return 1
  fi
  if [ "$wanted" = accepted ]; then
    expect "$name" 0 checker "$work/$name.cert"
    bytes=$(awk '/^code / { print length($2) / 2 }' "$work/$name.cert")
    echo "certified $work/$name.cert: $bytes bytes, 1 runs" | cmp - "$work/$name.out"
    cmp /dev/null "$work/$name.err"
  else
    expect "$name" 1 checker "$work/$name.cert"
    echo "rejected $work/$name.cert: $wanted" | cmp - "$work/$name.err"
    cmp /dev/null "$work/$name.out"
  fi
}

in_megabytes() {
  local limit=$1
  shift
  (ulimit -v $((limit * 1024)) && "$@")
}

example() {
  local wanted=$1 name=$2
  shift 2
  returns "$name" "$wanted" jit run "$root/examples/$name.blood" "$@"
}

example 25 primes 100
example 55 fib 10
printf 7 >"$work/one_line.txt"
example 1 count_lines 7 --context "$work/one_line.txt"
printf '7\n1\n77' >"$work/three_lines.txt"
example 2 count_lines 7 --context "$work/three_lines.txt"
printf '7\n\n' >"$work/empty_line.txt"
example 1 count_lines 7 --context "$work/empty_line.txt"

repeat body x 1000
printf '%s' "$body" >"$work/thousand.txt"
example 600 best_part 100 --context "$work/thousand.txt" --host "$root/examples/best_part_host.blood"

printf 'start\nerror disk: full\nerror  network down: retry\nerr\nerror\nend' >"$work/log.txt"
example 'an error without a message' ask_lines --context "$work/log.txt" --host "$root/examples/ask_lines_host.blood"
printf 'start\nerror disk: full\nerror  network down: retry\nend' >"$work/log.txt"
example 'network down' ask_lines --context "$work/log.txt" --host "$root/examples/ask_lines_host.blood"
example 'no errors' ask_lines --host "$root/examples/ask_lines_host.blood"

refused() {
  local name=$1 wanted=$2
  refuses "$name" "$work/$name.blood:$wanted" jit run "$work/$name.blood"
}
printf 'fn main() { }\n// \303(\n' >"$work/malformed.blood"
refused malformed '2:5: the source is not valid UTF-8'
printf 'fn main() { }%*s\n' 1048576 '' >"$work/oversized.blood"
refused oversized '1:1: the source exceeds 1 MiB'
printf 'fn assert(b: bool) { }\nfn main() { assert(false) }\n' >"$work/keyword.blood"
refused keyword '1:4: `assert` is a keyword or an unsupported construct'

echo 'fn main(n: u64) -> u64 { for i in 0..n { ask(i) }; n }' >"$work/requests.blood"
refused requests '1:42: unknown function `ask`'
echo 'fn ask(i: u64) { }' >"$work/silent.blood"
certify requests 1 25 0 500 1001 accepted 500 --host "$work/silent.blood"
sed -n '/^run /,$p' "$work/requests.cert" >"$work/requests.calls"
awk -v fuel="$(sed -n 's/^run \([0-9]*\) .*/\1/p' "$work/requests.cert")" 'BEGIN {
  printf "run %d 10000 - 500\n", fuel
  for (i = 0; i < 500; i++) printf "ask %d 0 %d\nanswer 0\n", fuel - 2 - 2 * i, i
  printf "end 0 500 %d\n", fuel - 1001
}' | cmp - "$work/requests.calls"
expect most_requests 0 jit certificate "$work/requests.blood" 4096 --host "$work/silent.blood" --fuel 10000 --observe
cmp /dev/null "$work/most_requests.err"
sed '/^run /,$d' "$work/requests.cert" >"$work/most_requests.wanted"
awk 'BEGIN {
  print "run 10000 10000 - 4096"
  for (i = 0; i < 4096; i++) printf "ask %d 0 %d\nanswer 0\n", 9998 - 2 * i, i
  print "end 0 4096 1807"
}' >>"$work/most_requests.wanted"
cmp "$work/most_requests.wanted" "$work/most_requests.out"
breaks_off too_many_requests 'a certificate records at most 4096 calls of host functions' jit certificate "$work/requests.blood" 4097 --host "$work/silent.blood" --observe
expect many_requests 0 jit run "$work/requests.blood" 20000 --host "$work/silent.blood" --fuel 50000 --trace
echo 20000 | cmp - "$work/many_requests.out"
awk 'BEGIN { for (i = 0; i < 20000; i++) printf "ask %d 0 %d\nanswer 0\n", 49998 - 2 * i, i }' | cmp - "$work/many_requests.err"
traps request_fuel fuel_exhausted jit run "$work/requests.blood" 5 --host "$work/silent.blood" --fuel 9
echo 'fn ask(i: u64) { let _ = 7 / (3 - i) }' >"$work/divides.blood"
traps host_trap division_by_zero jit run "$work/requests.blood" 9 --host "$work/divides.blood"
echo "trap: division_by_zero at $work/divides.blood:1:26" | cmp - "$work/host_trap.err"
echo 'fn ask(i: u64) { x }' >"$work/broken.blood"
refuses broken_host "$work/broken.blood:1:18: unknown name \`x\`" jit run "$work/requests.blood" 9 --host "$work/broken.blood"
echo 'fn ask(i: u64) { let a = i; let b = a; let c = b; let d = c; let e = d; let f = e; let g = f; let h = g; let j = h; let k = j; let l = k; let m = l; let _ = m }' >"$work/wide.blood"
printf 'fn main(n: u64) -> u64 {\n    let v: Vec<u64> = []\n    for i in 0..n { v.push(i) }\n    v[n - 1]\n}\n' >"$work/long_list.blood"
returns long_list 8388599 jit run "$work/long_list.blood" 8388600
breaks_off longer_list 'the lists or texts of the program need more than 64 MiB or find no free range of addresses' jit run "$work/long_list.blood" 8388601
cat >"$work/long_built.blood" <<'PROGRAM'
fn main(n: u64, m: u64) -> u64 {
    let part = "0123456789abcdef"
    for i in 0..6 { part.push(part.clone()) }
    let s = ""
    for i in 0..n { s.push(part) }
    for i in 0..m { s.push("x") }
    s.len()
}
PROGRAM
returns long_built 66560007 jit run "$work/long_built.blood" 65000 7
breaks_off longer_built 'the lists or texts of the program need more than 64 MiB or find no free range of addresses' jit run "$work/long_built.blood" 65536 1
cat >"$work/dropped.blood" <<'PROGRAM'
fn main(doublings: u64, n: u64) -> u64 {
    let part = "0123456789abcdef"
    for i in 0..doublings { part.push(part.clone()) }
    let total: u64 = 0
    for i in 0..n {
        let s = "$part$i"
        total += s.len()
    }
    total
}
PROGRAM
returns dropped_texts 16777218890 in_megabytes 384 jit run "$work/dropped.blood" 20 1000
traps copied_texts fuel_exhausted jit run "$work/dropped.blood" 20 10000000 --fuel 10000000
cat >"$work/spent.blood" <<'PROGRAM'
fn main(n: u64) -> u64 {
    let part = "0123456789abcdef"
    for i in 0..12 { part.push(part.clone()) }
    let sum = part.len()
    for i in 0..n { sum += 1 }
    sum
}
PROGRAM
returns spent_texts 66536 jit run "$work/spent.blood" 1000 --fuel 2000
traps spent_texts fuel_exhausted jit run "$work/spent.blood" 1000 --fuel 1200
# Checks that a certificate for these options has `requests` requests, answers for all but the
# last one, which is `last`, and no end.
stops_early() {
  local name=$1 requests=$2 last=$3 kinds=r i
  shift 3
  for ((i = 1; i < requests; i++)); do kinds+=aa; done
  expect "$name.certificate" 0 jit certificate "$@" --observe
  mv "$work/$name.certificate.out" "$work/$name.cert"
  if [ "$(sed -n '/^run /,$p' "$work/$name.cert" | awk '{ kinds = kinds substr($1, 1, 1) } END { print kinds }')" != "${kinds}a" ] || [ "$(tail -n 1 "$work/$name.cert")" != "$last" ]; then
    echo "$name: the certificate does not end with the request '$last' behind $((requests - 1)) answered ones"
    exit 1
  fi
  expect "$name" 0 checker "$work/$name.cert"
}
stops_early copied_texts 18 'ask 9963 13 9224873969739366400 1' "$work/dropped.blood" 16 10 --fuel 10000
stops_early spent_texts 12 'ask 1176 12 9223466319976890368 9223466319976890368' "$work/spent.blood" 1000 --fuel 1200
echo 'fn main(n: u64) -> u64 { one() + give(n) }' >"$work/gives.blood"
printf 'fn one() -> u64 { 1 }\nfn give(n: u64) -> u64 {\n    let part = "0123456789abcdef"\n    for i in 0..n { part.push(part.clone()) }\n    part.len()\n}\n' >"$work/full.blood"
returns filled_host 67108865 jit run "$work/gives.blood" 22 --host "$work/full.blood"
breaks_off full_host 'cannot run `give`: the lists or texts of the program need more than 64 MiB or find no free range of addresses' jit run "$work/gives.blood" 23 --host "$work/full.blood"
echo 'fn main(n: u64) -> u64 { give(n) }' >"$work/gives_once.blood"
stops_early full_first 1 'ask 999 1 23' "$work/gives_once.blood" 23 --host "$work/full.blood" --fuel 1000
stops_early full_host 2 'ask 998 1 23' "$work/gives.blood" 23 --host "$work/full.blood" --fuel 1000
stops_early longest_text 23 'ask 121212073 12 9319449974297067520 9319449974297067520' "$work/dropped.blood" 23 0
echo 'fn main(d: [u8]) -> [u8] { d }' >"$work/returned.blood"
head -c 65536 /dev/zero >"$work/zeros.bin"
expect returned_text 0 jit run "$work/returned.blood" --fuel 256 --context "$work/zeros.bin"
traps unpaid_text fuel_exhausted jit run "$work/returned.blood" --fuel 255 --context "$work/zeros.bin"
breaks_off no_record 'a run that ends for lack of fuel or memory has a record only with 1 to 4096 requests' jit certificate "$work/returned.blood" --fuel 255 --context "$work/zeros.bin" --observe
breaks_off wide_host 'cannot run `ask`: the call depth needs more stack memory than allowed' jit run "$work/requests.blood" 9 --host "$work/wide.blood" --stack 1
returns unused_host 0 jit run "$work/requests.blood" 0 --host "$work/wide.blood" --stack 1
echo 'fn ask(i: u64) { while true { } }' >"$work/endless.blood"
traps host_fuel fuel_exhausted jit run "$work/requests.blood" 9 --host "$work/endless.blood" --fuel 1000
for name in first second; do printf 'fn %s(n: u64) -> u64 { let i: u64 = 0; while i < n { i += 1 }; i }\n' "$name"; done >"$work/counts.blood"
echo 'fn main(n: u64, m: u64) -> u64 { first(n) + second(m) }' >"$work/shares.blood"
returns first_share 400000000 jit run "$work/shares.blood" 400000000 0 --host "$work/counts.blood"
returns second_share 400000000 jit run "$work/shares.blood" 0 400000000 --host "$work/counts.blood"
traps shared_fuel fuel_exhausted jit run "$work/shares.blood" 400000000 400000000 --host "$work/counts.blood"

echo 'fn main(text: str) -> u64 { text.len() }' >"$work/valid.blood"
printf '\303\251' >"$work/valid.txt"
returns valid_text 2 jit run "$work/valid.blood" --context "$work/valid.txt"
printf '\303(' >"$work/invalid.txt"
refuses invalid_text 'the context is not valid UTF-8' jit run "$work/valid.blood" --context "$work/invalid.txt"
echo 'fn main(a: [u8], b: [u8]) -> bool { a == b }' >"$work/two_texts.blood"
refuses two_texts 'an entry function takes at most one `[u8]` or `str`' jit run "$work/two_texts.blood"
echo 'fn echo(text: [u8]) -> [u8] { text }' >"$work/echo.blood"
echo 'fn main() -> [u8] { echo("") }' >"$work/empty_answer.blood"
refuses empty_answer "$work/empty_answer.blood:1:19: \`main\` can only return an empty literal, whose parts Blood lets nobody return; use a \`[u8]\` constant" jit run "$work/empty_answer.blood" --host "$work/echo.blood"
printf 'fn main(ctx: [u8]) -> u64 {\n    let n: u64 = 0\n    for b in echo(ctx) { n += b.to_u64() }\n    n\n}\n' >"$work/reads.blood"
repeat body x 4096
printf '%s' "$body" >"$work/reads.txt"
returns most_reads 491520 jit run "$work/reads.blood" --host "$work/echo.blood" --context "$work/reads.txt"
breaks_off too_many_reads 'a certificate records at most 4096 calls of host functions' jit certificate "$work/reads.blood" --host "$work/echo.blood" --context "$work/reads.txt" --observe
printf '%s' "${body:0:300}" >"$work/reads.txt"
certify reads 1 42 0 36000 602 accepted --host "$work/echo.blood" --context "$work/reads.txt"
sed -nE 's/^ask [0-9]+ /ask /p; /^answer /p' "$work/reads.cert" >"$work/reads.calls"
{
  printf 'ask 0 300\nanswer %u\n' $(((2147483648 << 32) + 300))
  for ((i = 2147483648; i < 2147483948; i++)); do printf 'ask 1 %d\nanswer 120\n' "$i"; done
} | cmp - "$work/reads.calls"
{
  printf 'struct Wide { x0: u64'
  printf ', x%d: u64' {1..15}
  printf ' }\nfn main(n: u64) -> u64 {\n'
  for i in {1..104}; do
    printf 'let w%d = Wide { x0: n' "$i"
    printf ', x%d: n' {1..15}
    printf ' }\n'
  done
  printf 'w104.x15\n}\n'
} >"$work/wide_structs.blood"
certify wide_structs 1 14665 0 7 0 accepted 7
{
  printf 'enum Wide { '
  printf 'V%d, ' {0..254}
  printf 'V255(u64'
  printf ', u64%.0s' {1..14}
  printf ') }\nfn main(n: u64) -> u64 {\n    let w = Wide.V255(n'
  printf ', n + %d' {1..14}
  printf ')\n    match w {\n'
  for i in {0..254}; do printf '        .V%d => %d\n' "$i" "$i"; done
  printf '        .V255(a, _, _, _, _, _, _, _, _, _, _, _, _, _, b) => a * b\n    }\n}\n'
} >"$work/wide_enums.blood"
certify wide_enums 1 1798 0 147 0 accepted 7
awk 'BEGIN {
  long = sprintf("%200s", "")
  gsub(/ /, "x", long)
  print "fn main(n: u64) -> u64 {\n    match word(n) {"
  for (i = 0; i < 256; i++) printf "        \"%s%d\" => %d\n", long, i, i
  printf "        _ => 999\n    }\n}\nfn word(n: u64) -> str { if n == 7 { \"%s255\" } else { \"\" } }\n", long
}' >"$work/wide_matches.blood"
certify wide_matches 4 28700 0 255 94512 accepted 7
awk 'BEGIN {
  for (e = 0; e < 8; e++) {
    printf "@derive(Eq)\nenum E%d { ", e
    for (v = 0; v < 200; v++) printf "V%d(%s)%s", v, e == 7 ? "u64" : "E" e + 1, v < 199 ? ", " : " }\n"
  }
  print "fn main() { }\nfn same(a: E0, b: E0) -> bool { a == b }"
}' >"$work/nested_enums.blood"
refuses nested_enums "$work/nested_enums.blood:18:38: the program is too large from here on" in_megabytes 384 timeout 20 "$root/build/jit-blood" run "$work/nested_enums.blood"
awk 'BEGIN {
  print "@derive(Eq)\nenum E0 { A(u64) }"
  for (e = 1; e < 15; e++) printf "@derive(Eq)\nenum E%d { A(E%d), B(E%d), C(E%d) }\n", e, e - 1, e - 1, e - 1
  print "fn main() { }\nfn same(a: E14, b: E14) -> bool { a == b }"
}' >"$work/doubling_enums.blood"
refuses doubling_enums "$work/doubling_enums.blood:32:40: the program is too large from here on" in_megabytes 384 timeout 20 "$root/build/jit-blood" run "$work/doubling_enums.blood"
echo 'fn main(n: u64) -> u64 { std.bytes.find_byte("abc", n, 3, 99) }' >"$work/contract.blood"
certify contract 3 418 7 0 1 accepted 4
traps contract_run requires_violation jit run "$work/contract.blood" 4

output_to() {
  local target=$1
  shift
  jit "$@" >&"$target"
}
errors_to() {
  local target=$1
  shift
  jit "$@" 2>&"$target"
}
# Neither results nor messages can be written to `target`.
undelivered() {
  local name=$1 target=$2
  expect "$name.output" 1 output_to "$target" run "$root/examples/fib.blood" 10
  echo 'jit-blood: cannot write the output' | cmp - "$work/$name.output.err"
  expect "$name.certificate" 1 output_to "$target" certificate "$root/examples/fib.blood" 10
  echo 'jit-blood: cannot write the output' | cmp - "$work/$name.certificate.err"
  expect "$name.refusal" 1 errors_to "$target" run "$work/keyword.blood"
  cmp /dev/null "$work/$name.refusal.out"
  expect "$name.trap" 1 errors_to "$target" run "$root/examples/fib.blood" 10 --fuel 0
  cmp /dev/null "$work/$name.trap.out"
}
traps no_fuel fuel_exhausted jit run "$root/examples/fib.blood" 10 --fuel 0
printf 'fn main() -> u64 { 1 }\nfn twice(n: u64) -> u64 { n + n }\n' >"$work/two_entries.blood"
returns second_entry 14 jit run "$work/two_entries.blood" 7 --entry twice
expect unobserved.certificate 0 jit certificate "$work/two_entries.blood" --entry twice
cmp /dev/null "$work/unobserved.certificate.err"
is_complete unobserved "$work/unobserved.certificate.out"
awk '/^entry / { print } /^(run|ask|answer|end) / { print "a run" }' "$work/unobserved.certificate.out" | cmp - <(echo 'entry 1')
returns unobserved "certified $work/unobserved.certificate.out: $(awk '/^code / { print length($2) / 2 }' "$work/unobserved.certificate.out") bytes, 0 runs" checker "$work/unobserved.certificate.out"
exec {full}>/dev/full
undelivered full "$full"
exec {closed}> >(exec true)
wait $!
undelivered closed "$closed"
exec {full}>&- {closed}>&-

repeat sum +0 500000
echo "fn main(b: u8) -> u8 { b$sum }" >"$work/chain.blood"
refuses chain_memory "$work/chain.blood:1:24: this expression has too many operators" in_megabytes 128 jit run "$work/chain.blood" 1
repeat body 'b+=0;' 208000
printf 'fn main() -> u8 {\n    let b: u8 = 0\n%s\n    b\n}\n' "$body" >"$work/large.blood"
returns large_memory 0 in_megabytes 384 jit run "$work/large.blood" --depth 10

repeat body '0123456789abcde ' 65000
printf 'const TEXT: [u8] = "%s"\n\nfn main(ctx: [u8]) -> u64 { if ctx == TEXT { TEXT.find(0, TEXT.len(), "e 1") } else { 1 } }\n' "$body" >"$work/long_text.blood"
printf '%s' "$body" >"$work/long_text.txt"
returns long_text_memory 1040000 in_megabytes 384 jit run "$work/long_text.blood" --context "$work/long_text.txt"
certify long_text 5 520665 0 1 1 accepted
truncate -s 1G "$work/gigabyte.bin"
echo 'fn main(ctx: [u8]) -> u64 { echo(ctx).len() + echo(ctx).len() }' >"$work/answers.blood"
cat >"$work/not_copied.blood" <<'EOF'
fn main(d: str, n: u64) -> u64 {
    let s = ""
    s.push(d)
    s.push("")
    for _ in 0..n { s.push("x") }
    s.len()
}
EOF
returns not_copied 1073741824 jit run "$work/not_copied.blood" 0 --context "$work/gigabyte.bin"
breaks_off copied_context 'the lists or texts of the program need more than 64 MiB or find no free range of addresses' jit run "$work/not_copied.blood" 1 --context "$work/gigabyte.bin"
returns answers 2147483648 jit run "$work/answers.blood" --host "$work/echo.blood" --context "$work/gigabyte.bin"
echo 'fn main(ctx: [u8]) { while echo(ctx).len() > 0 { } }' >"$work/endless_answers.blood"
traps endless_answers fuel_exhausted jit run "$work/endless_answers.blood" --host "$work/echo.blood" --context "$work/gigabyte.bin" --fuel 10000000
traps unpaid_answer fuel_exhausted in_megabytes 1600 jit run "$work/endless_answers.blood" --host "$work/echo.blood" --context "$work/gigabyte.bin" --fuel 10
printf 'fn main(ctx: [u8], more: u64) -> u64 {\n    let a = echo(ctx)\n    let b = echo(ctx[1048576..])\n    let c = echo(ctx[..more])\n    a.len() + b.len() + c.len()\n}\n' >"$work/most_answers.blood"
returns most_answers 2146435072 jit run "$work/most_answers.blood" 0 --host "$work/echo.blood" --context "$work/gigabyte.bin"
breaks_off one_answer_more 'the lists or texts of the program need more than 64 MiB or find no free range of addresses' jit run "$work/most_answers.blood" 1 --host "$work/echo.blood" --context "$work/gigabyte.bin"
printf 'fn main(ctx: [u8], more: u64) -> u64 {\n    let a = echo(ctx)\n    let b = echo(ctx[1048576..])\n    let s = if more > 0 { "a$more" } else { "" }\n    a.len() + b.len() + s.len()\n}\n' >"$work/no_addresses.blood"
returns no_addresses 2146435072 jit run "$work/no_addresses.blood" 0 --host "$work/echo.blood" --context "$work/gigabyte.bin"
breaks_off no_address_left 'the lists or texts of the program need more than 64 MiB or find no free range of addresses' jit run "$work/no_addresses.blood" 1 --host "$work/echo.blood" --context "$work/gigabyte.bin"
rm "$work/gigabyte.bin"

repeat sum +0 250
repeat body "x=0$sum;" 2048
echo "fn main() -> u8 { let x: u8 = 0;$body x }" >"$work/sums.blood"
seeds=
for i in $(seq 1000); do seeds+="let v$i = seed()"$'\n'; done
for count in 600 700; do
  repeat body $'while false { while false { } }\n' $count
  printf 'fn seed() -> [u8] { "a" }\nfn main() -> [u8] {\n%s%sv1\n}\n' "$seeds" "$body" >"$work/changes_$count.blood"
done
returns most_changes a in_megabytes 384 jit run "$work/changes_600.blood"
refuses changes_memory "$work/changes_700.blood:1702:29: the program is too large from here on" in_megabytes 384 jit run "$work/changes_700.blood"
seeds=
for i in $(seq 1000); do seeds+="let v$i: [u8] = \"\""$'\n'; done
for count in 2097 2098; do
  repeat body $'while false { }\n' $count
  printf 'fn main() -> [u8] {\n%s%s"a"\n}\n' "$seeds" "$body" >"$work/places_$count.blood"
done
returns most_places a in_megabytes 384 jit run "$work/places_2097.blood"
refuses places_memory "$work/places_2098.blood:3099:15: the program is too large from here on" in_megabytes 384 jit run "$work/places_2098.blood"
refuses sums_memory "$work/sums.blood:1:703579: the program is too large from here on" in_megabytes 384 jit run "$work/sums.blood" --depth 10
many_moves=$(
  printf 'fn all('
  for i in {0..63}; do printf 'a%s: str, ' "$i"; done
  printf ') -> u64 { 1 }\nfn main() -> u64 {\n'
  for i in {0..999}; do printf '    let s%s = "a"\n' "$i"; done
  printf '    all('
  for i in {0..62}; do printf 's%s, ' "$i"; done
)
repeat body '${if true{s63}else{s63}}' 35000
printf '%s"%s")\n}\n' "$many_moves" "$body" >"$work/many_moves.blood"
refuses many_moves "$work/many_moves.blood:1003:840314: this expression changes or moves a \`str\` variable whose text is in use; do that in a statement of its own" timeout 10 "$root/build/jit-blood" run "$work/many_moves.blood"
repeat body $'for i in 0..0 { }\n' 3200
printf 'priv fn main() {\n    if false {\n%s    }\n    main()\n}\n' "$body" >"$work/frames.blood"
for count in 1701 1702 13000; do
  awk -v count="$count" 'BEGIN {
    for (e = 0; e < 16; e++) {
      printf "struct E%d { ", e
      for (f = 0; f < 16; f++) printf "f%d: u64%s", f, f < 15 ? ", " : " }\n"
      list = list (e ? "," : "") "E" e
    }
    for (i = 0; i < count; i++) printf "fn a%d()fails{%s}{}\n", i, list
  }' >"$work/wide_errors_$count.blood"
done
awk 'BEGIN {
  name = "f"
  while (length(name) < 64) name = name name
  name = name substr(name, 1, 62)
  for (e = 0; e < 16; e++) {
    printf "struct E%d { ", e
    for (f = 10; f < 26; f++) printf "%s%d: u64%s", name, f, f < 25 ? ", " : " }\n"
    list = list (e ? "," : "") "E" e
  }
  for (i = 0; i < 13000; i++) printf "fn a%d()fails{%s}{}\n", i, list
}' >"$work/long_errors.blood"
printf 'fn main() -> u64 {\n    a7() ?? return 5\n    1\n}\n' >"$work/calls_host.blood"
returns wide_errors_1701 1 in_megabytes 384 jit run "$work/calls_host.blood" --host "$work/wide_errors_1701.blood"
for name in wide_errors_1702 wide_errors_13000 long_errors; do
  refuses "$name" 'the errors of the host functions need more than 16 MiB' in_megabytes 256 jit run "$work/calls_host.blood" --host "$work/$name.blood"
done
refuses frames_refused 'the call depth needs more stack memory than allowed' in_megabytes 512 jit run "$work/frames.blood"
traps frames_shallow call_depth_exceeded in_megabytes 512 jit run "$work/frames.blood" --depth 1000

returns executable_reads 55 timeout -k 5 120 setarch x86_64 --read-implies-exec "$root/build/jit-blood" run "$root/examples/fib.blood" 10

in_one_megabyte_stack() {
  (ulimit -s 1024 && "$@")
}
repeat sum +1 998
echo "fn main() -> u64 { 1$sum }" >"$work/chain_literal.blood"
echo "fn main() -> u64 { let x: u64 = 1; x$sum }" >"$work/chain_typed.blood"
repeat sum +1 800
repeat opened '(' 60
repeat closed ')' 60
echo "fn main() -> u64 { let x: u64 = 1; ${opened}x$sum$closed }" >"$work/chain_grouped.blood"
repeat opened 'if x > 1 { ' 30
repeat closed ' } else { 2 }' 30
echo "fn main() -> u64 { let x: u64 = 2; ${opened}x$sum$closed }" >"$work/chain_nested.blood"
run_with_small_stack() {
  returns "$1" "$2" in_one_megabyte_stack jit run "$work/$1.blood"
}
run_with_small_stack chain_literal 999
run_with_small_stack chain_typed 999
run_with_small_stack chain_grouped 801
run_with_small_stack chain_nested 802

repeat sum +0 333
echo "fn main() -> u8 { 1$sum }" >"$work/deepest.blood"
certify deepest 1 1999 0 1 0 accepted
echo "fn main() -> u8 { 1$sum+0 }" >"$work/too_deep.blood"
refuses too_deep "$work/too_deep.blood:1:19: this function has an expression with too many operators" jit certificate "$work/too_deep.blood"
repeat body 'b+=0;' 50000
printf 'fn main() -> u8 {\n    let b: u8 = 0\n%s\n    b\n}\n' "$body" >"$work/shallow.blood"
certify shallow 1 400004 0 0 0 accepted
seq -f 'fn a%.0f() { }' 10000 >"$work/definitions.txt"
repeat body $'z()\n' 30000
printf 'fn main() {\n%s}\nfn z() { }\n' "$body" >"$work/functions.blood"
cat "$work/definitions.txt" >>"$work/functions.blood"
if [ "$(grep -c '^fn ' "$work/functions.blood")" != 10002 ]; then
  echo "functions: the program is incomplete"
  exit 1
fi
certify functions 10002 100002 0 0 30000 accepted
if has_size shallow 10002 100002; then
  echo "has_size: another certificate has the size of functions"
  exit 1
fi
repeat sum ' + 1' 500
echo "priv fn main() -> u64 { main()$sum }" >"$work/recursion.blood"
certify recursion 1 1002 6 0 10000 'the replay has no result, for example because its calls nest too deeply'
rm -r "$work"
