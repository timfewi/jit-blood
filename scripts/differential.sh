#!/usr/bin/env bash
# Runs random programs and the fixed cases in tests/order, tests/texts, tests/numbers and
# tests/options through the JIT, the official compiler and the Lean interpreter. The official
# compiler sees the functions of the host as part of the program and writes a trace of every
# call to them, which has to match the requests and answers in the certificate. Every invocation
# gets its own directory below the work directory and keeps it after a failure.
# usage: scripts/differential.sh [FIRST_SEED] [GROUPS] [WORK_DIRECTORY]
set -euo pipefail

first=${1:-1}
groups=${2:-16}
for number in "$first" "$groups"; do
  if ! [[ $number =~ ^[1-9][0-9]{0,17}$ ]]; then
    echo "$number is not a number from 1 to 999999999999999999" >&2
    exit 2
  fi
done
root=$(cd "$(dirname "$0")/.." && pwd)
work=${3:-$root/build/differential}
mkdir -p "$work"
work=$(mktemp -d "$(cd "$work" && pwd)/run.XXXXXX")
jit=$root/build/jit-blood
fuzz=$root/build/fuzz
certify=$root/proof/.lake/build/bin/certify
traps_known='integer_overflow|division_by_zero|shift_out_of_bounds|bounds_check|requires_violation'
export root jit fuzz certify work traps_known

# Shortens the diagnostics of an official trap to its name. Leaves a file with any other line
# as it is and returns 1, or 2 if it cannot be read. A broken contract also names its caller.
name_trap() {
  local name
  # shellcheck disable=SC2016
  name=$(awk 'BEGIN {
    file = ARGV[1]
    while ((got = (getline line < file)) > 0) {
      if (count == 0 && !blamed && line ~ /^blood blame: caller /) {
        blamed = 1
        continue
      }
      if (++count == 1 && line ~ /^blood trap: [^ ]+ in [^ ]+ at [^ ]+(: .*)?$/) {
        split(line, words, " ")
        name = words[3]
      } else if (count == 1 || line !~ /^(backtrace:|  #[0-9]+ ([^ ]+ \(0x[0-9a-f]+\)|0x[0-9a-f]+))$/) {
        unexpected = 1
      }
    }
    if (got < 0) exit 2
    if (count == 0 || unexpected || blamed != (name == "requires_violation")) exit 1
    print name
  }' "$1") || return $?
  echo "trap: $name" >"$1"
}
export -f name_trap

# Status and value of an official run as a certificate records them, for a text its bytes as
# hexadecimal digits instead of the value. A certificate ends with an open request if the host itself traps.
outcome() {
  local text
  if [ "$2" = text ] && [ ! -s "$1/official.err" ]; then
    echo "0 x$(head -c -1 "$1/official.out" | od -An -v -tx1 | tr -d ' \n')"
    return
  fi
  text=$(cat "$1/official.out" "$1/official.err")
  case $text in
  true) echo 0 1 ;;
  false) echo 0 0 ;;
  'trap: integer_overflow') echo 1 0 ;;
  'trap: division_by_zero') echo 2 0 ;;
  'trap: shift_out_of_bounds') echo 3 0 ;;
  'trap: bounds_check') echo 4 0 ;;
  'trap: requires_violation') echo 7 0 ;;
  *) echo "0 $text" ;;
  esac
}
export -f outcome

# Prints a version of the host file `$1` for the official compiler that traces each call from
# the program with its arguments and its result, unless it ends with a trap. Calls inside the
# file stay untraced, like in the JIT.
trace_host() {
  local names
  names=$(sed -nE 's/^pub fn ([a-z0-9_]+)\(.*/\1/p' "$1" | paste -sd '|')
  sed -E "s/\b($names)\(/untraced_\1(/g" "$1"
  cat <<'END'

fn shown(text: [u8]) -> str {
    let out = std.bytes.Bytes.new()
    out.push_byte('x')
    for b in text { out.push_hex(b.to_u64(), 2, .Lower) }
    std.bytes.Bytes.into_str_lossy(move out)
}
END
  awk '/^pub fn / {
    head = $0
    sub(/ *\{.*/, "", head)
    name = $3
    sub(/\(.*/, "", name)
    list = head
    sub(/^[^(]*\(/, "", list)
    sub(/\).*/, "", list)
    trace = "ask " count++
    values = ""
    parts = split(list, parameters, ", *")
    for (i = 1; i <= parts; i++) {
      is_text = parameters[i] ~ /: (str|\[u8\])$/
      sub(/:.*/, "", parameters[i])
      trace = trace (is_text ? " ${shown(" parameters[i] ")}" : " $" parameters[i])
      values = values (i > 1 ? ", " : "") parameters[i]
    }
    printf "%s {\n    let _ = dbg(\"%s\")\n    ", head, trace
    if (head ~ / -> /) printf "let traced = untraced_%s(%s)\n    let _ = dbg(\"answer %s\")\n    traced\n}\n", name, values, head ~ / -> \[u8\]$/ ? "${shown(traced)}" : "$traced"
    else printf "untraced_%s(%s)\n    let _ = dbg(\"answer 0\")\n}\n", name, values
  }' "$1"
}
export -f trace_host

# Prints a version of the program `$1` for the official compiler that traces the content of every
# `Option` that a function returns, with 0 for `.None`. The searches of the library belong to
# these functions, but only with a named text in front of them.
trace_options() {
  local names
  if grep -E '[^A-Za-z0-9_]\.rfind|std\.bytes\.rfind' "$1" >&2; then
    echo 'a search from the end needs a named text in front of it' >&2
    return 1
  fi
  names=$(sed -nE 's/^(pub |priv )?fn ([a-z0-9_]+)\(.*\) -> Option<.*/\2/p' "$1" | paste -sd '|')
  sed -E "s/^((pub |priv )?fn )(${names:-none})\(/\1untraced_\3(/; s/\b([A-Za-z0-9_]+)\.(rfind(_byte)?)\(/traced_\2(\1, /g" "$1"
  cat <<'END'

fn untraced_traced_rfind(d: [u8], needle: [u8]) -> Option<u64> { d.rfind(needle) }
fn untraced_traced_rfind_byte(d: [u8], c: u8) -> Option<u64> { d.rfind_byte(c) }
END
  { cat "$1" && printf 'fn traced_rfind(d: [u8], needle: [u8]) -> Option<u64> {\nfn traced_rfind_byte(d: [u8], c: u8) -> Option<u64> {\n'; } |
    awk '/^(pub |priv )?fn .*\) -> Option<(u64|u8|bool)> \{/ {
      head = $0
      sub(/^(pub |priv )?fn /, "", head)
      sub(/ *\{.*/, "", head)
      name = list = head
      sub(/\(.*/, "", name)
      sub(/^[^(]*\(/, "", list)
      sub(/\).*/, "", list)
      gsub(/: [^,]*/, "", list)
      empty = head ~ /<bool>$/ ? "false" : "0"
      printf "\nfn %s {\n    let traced = untraced_%s(%s)\n    let _ = dbg(\"kept ${traced ?? %s}\")\n    traced\n}\n", head, name, list, empty
    }'
}
export -f trace_options

# Prints how many functions the file `$2` declares before the function `$1`. Certificates number
# them in this order.
position() {
  awk -v name="$1" '/^(pub |priv )?fn / {
    sub(/^(pub |priv )?fn /, "")
    sub(/\(.*/, "")
    if ($0 == name) print count + 0
    count++
  }' "$2"
}
export -f position

# Prints the bytes of the strings in the certificate `$1` as hexadecimal digits. The function
# that reads them holds eight in each number, the first one in the lowest byte. A comparison
# follows the other numbers of that function.
certified_strings() {
  local group
  awk 'previous == "lit 4293918720" && /^bin sub / { reads = 1 }
    { previous = $0 }
    reads == 1 && $1 == "set" { reads = 2; next }
    reads != 2 { next }
    $1 == "bin" { exit }
    $1 == "cmp" { held = "" }
    $1 == "lit" { if (held != "") print held; held = $2 }' "$1" |
    while read -r group; do printf '%016x' "$group"; done |
    sed -E 's/(..)(..)(..)(..)(..)(..)(..)(..)/\8\7\6\5\4\3\2\1/g'
}
export -f certified_strings

# Prints `x` and the bytes of the text that the word `$1` describes as hexadecimal digits, or a
# message if they do not exist. The context `$2`, the answers of the host `$3` and the strings
# of the program `$4` have the same form without the `x`.
certified_text() {
  local address=$((($1 >> 32) & 4294967295)) length=$(($1 & 4294967295)) bytes
  if ((address < 2147483648)); then
    bytes=${2#-}
  elif ((address < 4293918720)); then
    address=$((address - 2147483648))
    bytes=$3
  else
    address=$((address - 4293918720))
    bytes=$4
  fi
  if ((2 * (address + length) > ${#bytes})); then
    echo "text outside of its bytes"
  else
    echo "x${bytes:$((2 * address)):$((2 * length))}"
  fi
}
export -f certified_text

# Prints the calls of host functions in the certificate `$1`, whose host has `$2` functions,
# in the form of the trace `$3`, which tells the texts from the numbers. The context `$4` and
# the strings `$5` are those of `certified_text`. Behind the functions of the host follows one
# that reads a byte of an answer and one that keeps a word and returns the one before. No trace
# shows their calls, so they are checked here. A call can only name bytes of earlier answers, and
# a text that the host answers follows them. The words come in pairs: a function gives one away
# and its caller fetches it directly afterwards by giving a zero, which costs one unit of fuel. The file `$1.events` gets
# the words, the positions of the bytes read and the calls of host functions in their order. No
# official trace shows which bytes a program reads. So the bytes in random programs are only
# checked for their positions and values, and a needless read in one goes unnoticed. Fixed cases
# with a file `reads.txt` compare them with expected ones.
certified_calls() {
  local words traced answers='' read_at='' kept=0 given='' waits='' i
  if [ -n "$(tail -c 1 "$1")" ]; then echo "the last line of the certificate is incomplete"; fi
  sed -n '/^ask /p; /^answer /p' "$1" >"$1.calls" || return 1
  : >"$1.events" || return 1
  while read -r -a words; do
    if [ "${words[0]}" = ask ] && [ -n "$read_at" ]; then echo "no answer for byte $read_at of the answers"; fi
    if [ "${words[0]}" = ask ] && [ -n "$given" ]; then echo "no answer for the kept word $given"; fi
    if [ "${words[0]}" = ask ] && ((words[2] >= $2)) && [ ${#words[@]} != 4 ]; then echo "a kept word or a byte has ${#words[@]} fields: ${words[*]}"; fi
    if [ "${words[0]}" = answer ] && [ ${#words[@]} != 2 ]; then echo "an answer to a kept word or another call has ${#words[@]} fields"; fi
    if [ "${words[0]}" = ask ] && [ "${words[2]}" = "$(($2 + 1))" ]; then
      given=${words[3]}
      if [ -n "$waits" ] && [ "$given" != 0 ]; then echo "a caller fetches a kept word with $given"; fi
      if [ -n "$waits" ] && [ "${words[1]}" != "$((waits - 1))" ]; then echo "something runs before the caller fetches the kept word $kept"; fi
      if [ -n "$waits" ]; then waits=; else
        waits=${words[1]}
        echo "kept $given" >>"$1.events"
      fi
      continue
    fi
    if [ "${words[0]}" = answer ] && [ -n "$given" ]; then
      if [ "${words[1]}" != "$kept" ]; then echo "the kept word is ${words[1]} instead of $kept"; fi
      kept=$given
      given=
      continue
    fi
    if [ -n "$waits" ]; then echo "nobody fetches the kept word $kept"; fi
    waits=
    if [ "${words[0]}" = ask ] && [ "${words[2]}" = "$2" ]; then
      read_at=$((${words[3]} - 2147483648))
      echo "byte $read_at" >>"$1.events"
      continue
    fi
    if [ "${words[0]}" = answer ] && [ -n "$read_at" ]; then
      if ((read_at < 0 || read_at >= ${#answers} / 2)) || [ "${answers:$((2 * read_at)):2}" != "$(printf '%02x' "${words[1]}")" ]; then echo "wrong byte $read_at of the answers"; fi
      read_at=
      continue
    fi
    read_at=
    if [ "${words[0]}" = ask ]; then echo call >>"$1.events"; fi
    read -r -a traced <&3 || traced=()
    if [ "${words[0]}" = answer ] && [[ ${traced[1]:-} == x* ]]; then
      if [ "${words[1]}" != "$(printf '%u' $(((2147483648 + ${#answers} / 2) << 32 | (${#traced[1]} - 1) / 2)))" ]; then echo "an answer does not follow the earlier ones"; fi
      answers+=${traced[1]#x}
    fi
    for i in "${!words[@]}"; do
      if [[ ${traced[i]:-} == x* ]]; then words[i]=$(certified_text "${words[i]}" "$4" "$answers" "$5"); fi
    done
    echo "${words[*]}"
  done <"$1.calls" 3<"$3"
  if [ -n "$read_at" ]; then echo "no answer for byte $read_at of the answers"; fi
  if [ -n "$given" ]; then echo "no answer for the kept word $given"; fi
  if [ -n "$waits" ]; then echo "nobody fetches the kept word $kept"; fi
}
export -f certified_calls

check_group() {
  set +e -uo pipefail
  local certified context wanted recorded ending argument functions plain expected=40 seed=$1 dir=$work/$1 run=0 requests=0 mismatches=0 traps=0 certificates=()
  mkdir -p "$dir"
  if [ "$seed" = order ]; then
    cp "$root"/tests/order/* "$dir/" || return 1
    expected=219
  elif [ "$seed" = texts ]; then
    cp "$root"/tests/texts/* "$dir/" || return 1
    expected=110
  elif [ "$seed" = numbers ]; then
    cp "$root"/tests/numbers/* "$dir/" || return 1
    expected=273
  elif [ "$seed" = options ]; then
    cp "$root"/tests/options/* "$dir/" || return 1
    expected=228
  elif ! "$fuzz" "$seed" "$dir" || [ ! -s "$dir/runs.txt" ]; then
    echo "seed $seed: the generator failed"
    return 1
  fi
  rm -f "$dir/cases"
  mkdir -p "$dir/traced" && cp "$dir"/{main,package}.blood "$dir/traced/" && trace_options "$dir/cases.blood" >"$dir/traced/cases.blood" && trace_host "$dir/host.blood" >"$dir/traced/host.blood" || return 1
  if ! (cd "$dir" && blood build cases.main -o cases >build.log 2>&1); then
    echo "seed $seed: the official compiler refuses the program, see $dir/build.log"
    return 1
  fi
  if ! (cd "$dir/traced" && blood build --dev cases.main -o cases >build.log 2>&1); then
    echo "seed $seed: the official compiler refuses the traced program, see $dir/traced/build.log"
    return 1
  fi
  context=$(od -An -v -tx1 "$dir/context.bin" | tr -d ' \n')
  context=${context:--}
  functions=$(grep -c '^pub fn ' "$dir/host.blood")
  while read -r entry arguments || [ -n "$entry" ]; do
    local status observed certificate traced answers strings events kind=number
    if grep -q "^pub fn $entry(.*) -> \[u8\] {" "$dir/cases.blood"; then kind=text; fi
    rm -f "$dir"/{official,jit,traced}.{out,err} "$dir/$run.cert"
    (cd "$dir" && timeout -k 5 120 ./cases "$run" context.bin >official.out 2>official.err)
    status=$?
    if [ "$status" = 101 ]; then
      name_trap "$dir/official.err"
      if [ $? = 2 ]; then
        echo "seed $seed run $run ($entry $arguments): the official diagnostics are unreadable"
        return 1
      fi
      traps=$((traps + 1))
    fi
    if ! { [ "$status" = 0 ] && { [ "$kind" = text ] || grep -Eqx '[0-9]+|true|false' "$dir/official.out"; } && [ ! -s "$dir/official.err" ]; } &&
      ! { [ "$status" = 101 ] && grep -Eqx "trap: ($traps_known)" "$dir/official.err" && [ ! -s "$dir/official.out" ]; }; then
      echo "seed $seed run $run ($entry $arguments): the official program ended with $status and neither a result nor a known trap"
      mismatches=$((mismatches + 1))
    fi
    # shellcheck disable=SC2086
    timeout -k 5 120 "$jit" run "$dir/cases.blood" --host "$dir/host.blood" $arguments --entry "$entry" --context "$dir/context.bin" --trace >"$dir/jit.out" 2>"$dir/jit.err"
    observed=$?
    # shellcheck disable=SC2086
    timeout -k 5 120 "$jit" run "$dir/cases.blood" --host "$dir/host.blood" $arguments --entry "$entry" --context "$dir/context.bin" >"$dir/plain.out" 2>"$dir/plain.err"
    plain=$?
    if [ "$plain" != "$status" ] || ! cmp -s "$dir/official.out" "$dir/plain.out" || ! cmp -s "$dir/official.err" "$dir/plain.err"; then
      echo "seed $seed run $run ($entry $arguments): without a trace the jit ends with '$(cat "$dir/plain.out" "$dir/plain.err")' ($plain)"
      mismatches=$((mismatches + 1))
    fi
    # shellcheck disable=SC2086
    timeout -k 5 120 "$jit" certificate "$dir/cases.blood" --host "$dir/host.blood" $arguments --entry "$entry" --context "$dir/context.bin" --observe >"$dir/$run.cert" 2>"$dir/certificate.err"
    certificate=$?
    certificates+=("$dir/$run.cert")
    ending=$(outcome "$dir" "$kind")
    answers=$(sed -n 's/^answer x//p' "$dir/jit.err" | tr -d '\n')
    strings=$(certified_strings "$dir/$run.cert")
    if [ "$status" = 101 ] && [[ $(tail -n 1 "$dir/$run.cert") == 'ask '* ]]; then ending=; fi
    wanted="$ending $context"
    for argument in $arguments; do
      case $argument in true) wanted+=' 1' ;; false) wanted+=' 0' ;; *) wanted+=" $argument" ;; esac
    done
    recorded=$(sed -n 's/^end \([0-9]* [0-9]*\) [0-9]*$/\1/p' "$dir/$run.cert")
    if [ "$kind" = text ] && [[ $recorded == '0 '* ]]; then recorded="0 $(certified_text "${recorded#* }" "$context" "$answers" "$strings")"; fi
    if [ "$(sed -n '2s/^entry //p' "$dir/$run.cert")" != "$(position "$entry" "$dir/cases.blood")" ]; then
      echo "seed $seed run $run ($entry $arguments): the certificate is for another function"
      mismatches=$((mismatches + 1))
    fi
    recorded="$recorded $(sed -n 's/^run [0-9]* [0-9]* //p' "$dir/$run.cert")"
    if [ "$certificate" != 0 ] || [ -s "$dir/certificate.err" ] || [ "$recorded" != "$wanted" ]; then
      echo "seed $seed run $run ($entry $arguments): the certificate records '$recorded' instead of '$wanted' ($certificate) $(head -n 1 "$dir/certificate.err")"
      mismatches=$((mismatches + 1))
    fi
    (cd "$dir/traced" && timeout -k 5 120 ./cases "$run" ../context.bin >../traced.out 2>../traced.err)
    traced=$?
    if ! sed -E '/^blood (blame|trap)/,$!{/^(host\.blood:[0-9]+: (ask|answer)|cases\.blood:[0-9]+: kept) /d}' "$dir/traced.err" >"$dir/traced.trap" ||
      ! sed -nE 's/^host\.blood:[0-9]+: ((ask|answer) .*)$/\1/p' "$dir/traced.err" | sed 's/ true\b/ 1/g; s/ false\b/ 0/g' >"$dir/$run.traced" ||
      ! sed -nE 's/^cases\.blood:[0-9]+: (kept .*)$/\1/p; s/^host\.blood:[0-9]+: ask .*$/call/p' "$dir/traced.err" | sed 's/ true$/ 1/; s/ false$/ 0/' >"$dir/$run.kept" ||
      ! sed -nE '/^(ask|answer) /p' "$dir/jit.err" >"$dir/jit.calls" ||
      ! sed -E 's/^ask [0-9]+ /ask /' "$dir/jit.calls" >"$dir/$run.asked" ||
      ! certified_calls "$dir/$run.cert" "$functions" "$dir/jit.calls" "$context" "$strings" >"$dir/certificate.calls" ||
      ! cat "$dir/certificate.calls" "$dir/official.err" >"$dir/wanted.err"; then
      echo "seed $seed run $run ($entry $arguments): the host calls are unreadable"
      return 1
    fi
    if [ "$traced" = 101 ]; then name_trap "$dir/traced.trap"; fi
    if [ "$traced" != "$status" ] || ! cmp -s "$dir/official.out" "$dir/traced.out" || ! cmp -s "$dir/official.err" "$dir/traced.trap"; then
      echo "seed $seed run $run ($entry $arguments): the traced program ends with '$(cat "$dir/traced.out" "$dir/traced.trap")' ($traced)"
      mismatches=$((mismatches + 1))
    fi
    requests=$((requests + $(grep -c '^ask ' "$dir/$run.asked")))
    if [ -e "$dir/reads.txt" ]; then
      events=
      if grep -q '^byte ' "$dir/$run.cert.events"; then events=$(paste -sd ' ' "$dir/$run.cert.events"); fi
      if [ "$events" != "$(sed -n "s/^$entry $arguments: //p" "$dir/reads.txt")" ]; then
        echo "seed $seed run $run ($entry $arguments): the requests '$events' differ from reads.txt"
        mismatches=$((mismatches + 1))
      fi
    fi
    if ! sed '/^byte /d' "$dir/$run.cert.events" | cmp -s "$dir/$run.kept" -; then
      echo "seed $seed run $run ($entry $arguments): the contents of options differ, see $dir/$run.kept and $dir/$run.cert.events"
      mismatches=$((mismatches + 1))
    fi
    if ! cmp -s "$dir/$run.traced" "$dir/$run.asked"; then
      echo "seed $seed run $run ($entry $arguments): the host calls differ, see $dir/$run.traced and $dir/$run.asked"
      mismatches=$((mismatches + 1))
    fi
    if ! cmp -s "$dir/official.out" "$dir/jit.out" || ! cmp -s "$dir/wanted.err" "$dir/jit.err" || [ "$status" != "$observed" ]; then
      echo "seed $seed run $run ($entry $arguments): official '$(cat "$dir/official.out" "$dir/wanted.err")' ($status), jit '$(cat "$dir/jit.out" "$dir/jit.err")' ($observed)"
      mismatches=$((mismatches + 1))
    fi
    run=$((run + 1))
  done <"$dir/runs.txt"
  if [ "$run" != "$expected" ] || [ "$run" != "$(grep -c '^    if run == ' "$dir/main.blood")" ]; then
    echo "seed $seed: $run runs instead of $expected"
    return 1
  fi
  if ! timeout -k 5 600 "$certify" "${certificates[@]}" >"$dir/certify.log" 2>&1; then
    grep '^rejected' "$dir/certify.log" | head -n 3
    mismatches=$((mismatches + 1))
  fi
  if [ -n "$(grep -Hc '^code ' "${certificates[@]}" | grep -v ':1$')" ]; then
    echo "seed $seed: a certificate does not have exactly one line of code"
    mismatches=$((mismatches + 1))
  fi
  if ! awk '/^code / { printf "certified %s: %d bytes, 1 runs\n", FILENAME, length($2) / 2 }' "${certificates[@]}" | cmp -s - "$dir/certify.log"; then
    echo "seed $seed: the checker does not report each certificate once with its run, see $dir/certify.log"
    mismatches=$((mismatches + 1))
  fi
  certified=$(grep -c '^certified' "$dir/certify.log")
  if [ "$certified" != "$run" ]; then
    echo "seed $seed: $certified of $run certificates were accepted"
    mismatches=$((mismatches + 1))
  fi
  echo "seed $seed: $run runs, $traps traps, $requests requests, $certified certified, $mismatches mismatches"
  [ "$mismatches" = 0 ]
}
export -f check_group

# Checks `name_trap` itself, also with more unexpected output than a pipe can hold.
check_name_trap() {
  local sample=$work/diagnostics.txt status=0 trap='blood trap: bounds_check in cases.main at main.blood:3:4: index 9'
  printf '%s\nbacktrace:\n  #0 0x4f\n' "$trap" >"$sample"
  name_trap "$sample" && echo 'trap: bounds_check' | cmp - "$sample" || return 1
  printf 'blood trap: shift_out_of_bounds in cases:cases.f at cases.blood:9\nbacktrace:\n  #0 cases_cases.f (0x4f)\n  #1 0x7e\n' >"$sample"
  name_trap "$sample" && echo 'trap: shift_out_of_bounds' | cmp - "$sample" || return 1
  printf 'blood blame: caller cases.f at cases.blood:9:2\nblood trap: requires_violation in std.bytes.find at bytes.blood:1:2\n' >"$sample"
  name_trap "$sample" && echo 'trap: requires_violation' | cmp - "$sample" || return 1
  printf 'blood blame: caller cases.f at cases.blood:9:2\n%s\n' "$trap" >"$sample"
  if name_trap "$sample"; then return 1; fi
  { printf '%s\nunexpected\n' "$trap" && seq 100000; } >"$sample.long"
  cp "$sample.long" "$sample" || return 1
  name_trap "$sample" || status=$?
  [ "$status" = 1 ] && cmp "$sample.long" "$sample" || return 1
  status=0
  name_trap "$work" 2>/dev/null || status=$?
  [ "$status" = 2 ]
}

# Checks that `certified_calls` accepts a pair of kept words and names each kind of mistake. The
# host has three functions here, so the fourth number reads bytes and the fifth keeps words.
check_kept_words() {
  local sample=$work/kept.txt none=$work/no_trace.txt case found
  : >"$none"
  printf 'ask 9 4 7\nanswer 0\nask 8 4 0\nanswer 7\n' >"$sample"
  [ -z "$(certified_calls "$sample" 3 "$none" - '')" ] && [ "$(cat "$sample.events")" = 'kept 7' ] || return 1
  for case in 'ask 9 4 1\nanswer 0\n' 'ask 9 4 7 42\nanswer 0\nask 8 4 0\nanswer 7\n' 'ask 9 4 7\nanswer 0\nask 8 4 0 42\nanswer 7\n' 'ask 9 4 7\nanswer 0 1\nask 8 4 0\nanswer 7\n' 'ask 9 4 7\nanswer 0\nask 7 4 0\nanswer 7\n' 'ask 9 4 7\nanswer 0\nask 8 4 5\nanswer 7\n' 'ask 9 4 7\nanswer 0\nask 8 4 0\nanswer 6\n' \
    'ask 9 4 7\nanswer 3\nask 8 4 0\nanswer 7\n' 'ask 9 4 7\nanswer 0\nask 8 4 0\n' 'ask 9 4 7\nanswer 0\nask 8 1 0\nanswer 5\nask 7 4 0\nanswer 7\n'; do
    printf '%b' "$case" >"$sample"
    found=$(certified_calls "$sample" 3 "$none" - '')
    [[ $found == *'kept word'* ]] || return 1
  done
}

if ! check_name_trap; then
  echo 'the check of official diagnostics is broken' >&2
  exit 1
fi
if ! check_kept_words; then
  echo 'the check of kept words is broken' >&2
  exit 1
fi

{ echo order && echo texts && echo numbers && echo options && seq "$first" $((first + groups - 1)); } | xargs -P "${JOBS:-8}" -I{} bash -c 'check_group {}'
rm -r "$work"
