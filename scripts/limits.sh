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

# Like `expect` for a program that ends with the trap `wanted`.
traps() {
  local name=$1 wanted=$2
  shift 2
  expect "$name" 101 "$@"
  printf 'trap: %s\n' "$wanted" | cmp - "$work/$name.err"
  cmp /dev/null "$work/$name.out"
}

# Like `expect` for a refusal with exactly the message `wanted`.
refuses() {
  local name=$1 wanted=$2
  shift 2
  expect "$name" 2 "$@"
  printf 'jit-blood: %s\n' "$wanted" | cmp - "$work/$name.err"
  cmp /dev/null "$work/$name.out"
}

# Whether a certificate has exactly `functions` functions and `nodes` nodes.
has_size() {
  local name=$1 functions=$2 nodes=$3 size
  size=$(awk '/^fn / { functions++ } NR > 2 && !functions { nodes++ } END { print functions + 0, nodes + 0 }' "$work/$name.cert")
  [ "$size" = "$functions $nodes" ]
}

# Certifies a program of this size whose observed run ends with `status` and `value`.
certify() {
  local name=$1 functions=$2 nodes=$3 status=$4 value=$5 wanted=$6 bytes
  expect "$name.certificate" 0 "$root/build/jit-blood" certificate "$work/$name.blood" --observe
  cmp /dev/null "$work/$name.certificate.err"
  mv "$work/$name.certificate.out" "$work/$name.cert"
  if [ "$(grep -c '^run ' "$work/$name.cert")" != 1 ] || [ "$(grep -c "^run [0-9]* [0-9]* $status $value " "$work/$name.cert")" != 1 ]; then
    echo "$name: the certificate has no run with status $status and value $value"
    return 1
  fi
  if ! has_size "$name" "$functions" "$nodes"; then
    echo "$name: the certificate does not have $functions functions and $nodes nodes"
    return 1
  fi
  if [ "$wanted" = accepted ]; then
    expect "$name" 0 "$root/proof/.lake/build/bin/certify" "$work/$name.cert"
    bytes=$(awk '/^code / { print length($2) / 2 }' "$work/$name.cert")
    echo "certified $work/$name.cert: $bytes bytes, 1 runs" | cmp - "$work/$name.out"
    cmp /dev/null "$work/$name.err"
  else
    expect "$name" 1 "$root/proof/.lake/build/bin/certify" "$work/$name.cert"
    echo "rejected $work/$name.cert: $wanted" | cmp - "$work/$name.err"
    cmp /dev/null "$work/$name.out"
  fi
}

example() {
  local wanted=$1 name=$2
  shift 2
  returns "$name" "$wanted" "$root/build/jit-blood" run "$root/examples/$name.blood" "$@"
}

example 25 primes 100
example 55 fib 10
printf 7 >"$work/one_line.txt"
example 1 count_lines 7 --context "$work/one_line.txt"
printf '7\n1\n77' >"$work/three_lines.txt"
example 2 count_lines 7 --context "$work/three_lines.txt"
printf '7\n\n' >"$work/empty_line.txt"
example 1 count_lines 7 --context "$work/empty_line.txt"

refused() {
  local name=$1 wanted=$2
  refuses "$name" "$work/$name.blood:$wanted" "$root/build/jit-blood" run "$work/$name.blood"
}
printf 'fn main() { }\n// \303(\n' >"$work/malformed.blood"
refused malformed '2:5: the source is not valid UTF-8'
printf 'fn main() { }%*s\n' 1048576 '' >"$work/oversized.blood"
refused oversized '1:1: the source exceeds 1 MiB'
printf 'fn assert(b: bool) { }\nfn main() { assert(false) }\n' >"$work/keyword.blood"
refused keyword '1:4: `assert` is a keyword or an unsupported construct'

output_to() {
  local target=$1
  shift
  "$root/build/jit-blood" "$@" >&"$target"
}
errors_to() {
  local target=$1
  shift
  "$root/build/jit-blood" "$@" 2>&"$target"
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
traps no_fuel fuel_exhausted "$root/build/jit-blood" run "$root/examples/fib.blood" 10 --fuel 0
exec {full}>/dev/full
undelivered full "$full"
exec {closed}> >(exec true)
wait $!
undelivered closed "$closed"
exec {full}>&- {closed}>&-

in_megabytes() {
  local limit=$1
  shift
  (ulimit -v $((limit * 1024)) && exec "$@")
}
repeat sum +0 500000
echo "fn main(b: u8) -> u8 { b$sum }" >"$work/chain.blood"
refuses chain_memory "$work/chain.blood:1:24: this expression has too many operators" in_megabytes 128 "$root/build/jit-blood" run "$work/chain.blood" 1
repeat body 'b+=0;' 208000
printf 'fn main() -> u8 {\n    let b: u8 = 0\n%s\n    b\n}\n' "$body" >"$work/large.blood"
returns large_memory 0 in_megabytes 384 "$root/build/jit-blood" run "$work/large.blood" --depth 10

repeat sum +0 250
repeat body "x=0$sum;" 2048
echo "fn main() -> u8 { let x: u8 = 0;$body x }" >"$work/sums.blood"
refuses sums_memory "$work/sums.blood:1:703579: the program is too large from here on" in_megabytes 384 "$root/build/jit-blood" run "$work/sums.blood" --depth 10
repeat body $'for i in 0..0 { }\n' 3200
printf 'priv fn main() {\n    if false {\n%s    }\n    main()\n}\n' "$body" >"$work/frames.blood"
refuses frames_refused 'the call depth needs more stack memory than allowed' in_megabytes 512 "$root/build/jit-blood" run "$work/frames.blood"
traps frames_shallow call_depth_exceeded in_megabytes 512 "$root/build/jit-blood" run "$work/frames.blood" --depth 1000

returns executable_reads 55 setarch x86_64 --read-implies-exec "$root/build/jit-blood" run "$root/examples/fib.blood" 10

in_one_megabyte_stack() {
  (ulimit -s 1024 && exec "$@")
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
  returns "$1" "$2" in_one_megabyte_stack "$root/build/jit-blood" run "$work/$1.blood"
}
run_with_small_stack chain_literal 999
run_with_small_stack chain_typed 999
run_with_small_stack chain_grouped 801
run_with_small_stack chain_nested 802

repeat sum +0 333
echo "fn main() -> u8 { 1$sum }" >"$work/deepest.blood"
certify deepest 1 1999 0 1 accepted
echo "fn main() -> u8 { 1$sum+0 }" >"$work/too_deep.blood"
refuses too_deep "$work/too_deep.blood:1:19: this function has an expression with too many operators" "$root/build/jit-blood" certificate "$work/too_deep.blood"
repeat body 'b+=0;' 50000
printf 'fn main() -> u8 {\n    let b: u8 = 0\n%s\n    b\n}\n' "$body" >"$work/shallow.blood"
certify shallow 1 400004 0 0 accepted
seq -f 'fn a%.0f() { }' 10000 >"$work/definitions.txt"
repeat body $'z()\n' 30000
printf 'fn main() {\n%s}\nfn z() { }\n' "$body" >"$work/functions.blood"
cat "$work/definitions.txt" >>"$work/functions.blood"
if [ "$(grep -c '^fn ' "$work/functions.blood")" != 10002 ]; then
  echo "functions: the program is incomplete"
  exit 1
fi
certify functions 10002 100002 0 0 accepted
if has_size shallow 10002 100002; then
  echo "has_size: another certificate has the size of functions"
  exit 1
fi
repeat sum ' + 1' 500
echo "priv fn main() -> u64 { main()$sum }" >"$work/recursion.blood"
certify recursion 1 1002 6 0 'the replay has no result, for example because its calls nest too deeply'
rm -r "$work"
