#!/usr/bin/env bash
# Runs random programs and the fixed cases in tests/order through the JIT, the official
# compiler and the Lean interpreter. Every invocation gets its own directory below the work
# directory and keeps it after a failure.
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
traps_known='integer_overflow|division_by_zero|shift_out_of_bounds|bounds_check'
export root jit fuzz certify work traps_known

# Shortens the diagnostics of an official trap to its name. Leaves a file with any other line
# as it is and returns 1, or 2 if it cannot be read.
name_trap() {
  local name
  # shellcheck disable=SC2016
  name=$(awk 'BEGIN {
    file = ARGV[1]
    while ((got = (getline line < file)) > 0) {
      if (++count == 1 && line ~ /^blood trap: [^ ]+ in [^ ]+ at [^ ]+(: .*)?$/) {
        split(line, words, " ")
        name = words[3]
      } else if (count == 1 || line !~ /^(backtrace:|  #[0-9]+ 0x[0-9a-f]+)$/) {
        unexpected = 1
      }
    }
    if (got < 0) exit 2
    if (count == 0 || unexpected) exit 1
    print name
  }' "$1") || return $?
  echo "trap: $name" >"$1"
}
export -f name_trap

# Status and value of an official run as a certificate records them.
outcome() {
  local text
  text=$(cat "$1/official.out" "$1/official.err")
  case $text in
  true) echo 0 1 ;;
  false) echo 0 0 ;;
  'trap: integer_overflow') echo 1 0 ;;
  'trap: division_by_zero') echo 2 0 ;;
  'trap: shift_out_of_bounds') echo 3 0 ;;
  'trap: bounds_check') echo 4 0 ;;
  *) echo "0 $text" ;;
  esac
}
export -f outcome

check_group() {
  set +e -uo pipefail
  local certified context wanted recorded argument expected=40 seed=$1 dir=$work/$1 run=0 mismatches=0 traps=0 certificates=()
  mkdir -p "$dir"
  if [ "$seed" = order ]; then
    cp "$root"/tests/order/* "$dir/" || return 1
    expected=174
  elif ! "$fuzz" "$seed" "$dir" || [ ! -s "$dir/runs.txt" ]; then
    echo "seed $seed: the generator failed"
    return 1
  fi
  rm -f "$dir/cases"
  if ! (cd "$dir" && blood build cases.main -o cases >build.log 2>&1); then
    echo "seed $seed: the official compiler refuses the program, see $dir/build.log"
    return 1
  fi
  context=$(od -An -v -tx1 "$dir/context.bin" | tr -d ' \n')
  context=${context:--}
  while read -r entry arguments || [ -n "$entry" ]; do
    local status observed certificate
    rm -f "$dir"/{official,jit}.{out,err} "$dir/$run.cert"
    (cd "$dir" && ./cases "$run" context.bin >official.out 2>official.err)
    status=$?
    if [ "$status" = 101 ]; then
      name_trap "$dir/official.err"
      if [ $? = 2 ]; then
        echo "seed $seed run $run ($entry $arguments): the official diagnostics are unreadable"
        return 1
      fi
      traps=$((traps + 1))
    fi
    if ! { [ "$status" = 0 ] && grep -Eqx '[0-9]+|true|false' "$dir/official.out" && [ ! -s "$dir/official.err" ]; } &&
      ! { [ "$status" = 101 ] && grep -Eqx "trap: ($traps_known)" "$dir/official.err" && [ ! -s "$dir/official.out" ]; }; then
      echo "seed $seed run $run ($entry $arguments): the official program ended with $status and neither a result nor a known trap"
      mismatches=$((mismatches + 1))
    fi
    # shellcheck disable=SC2086
    "$jit" run "$dir/cases.blood" $arguments --entry "$entry" --context "$dir/context.bin" >"$dir/jit.out" 2>"$dir/jit.err"
    observed=$?
    # shellcheck disable=SC2086
    "$jit" certificate "$dir/cases.blood" $arguments --entry "$entry" --context "$dir/context.bin" --observe >"$dir/$run.cert" 2>"$dir/certificate.err"
    certificate=$?
    certificates+=("$dir/$run.cert")
    wanted="$(outcome "$dir") $context"
    for argument in $arguments; do
      case $argument in true) wanted+=' 1' ;; false) wanted+=' 0' ;; *) wanted+=" $argument" ;; esac
    done
    recorded="$(sed -n 's/^run [0-9]* [0-9]* \([0-9]* [0-9]*\) [0-9]* /\1 /p' "$dir/$run.cert")"
    if [ "$certificate" != 0 ] || [ -s "$dir/certificate.err" ] || [ "$recorded" != "$wanted" ]; then
      echo "seed $seed run $run ($entry $arguments): the certificate records '$recorded' instead of '$wanted' ($certificate) $(head -n 1 "$dir/certificate.err")"
      mismatches=$((mismatches + 1))
    fi
    if ! cmp -s "$dir/official.out" "$dir/jit.out" || ! cmp -s "$dir/official.err" "$dir/jit.err" || [ "$status" != "$observed" ]; then
      echo "seed $seed run $run ($entry $arguments): official '$(cat "$dir/official.out" "$dir/official.err")' ($status), jit '$(cat "$dir/jit.out" "$dir/jit.err")' ($observed)"
      mismatches=$((mismatches + 1))
    fi
    run=$((run + 1))
  done <"$dir/runs.txt"
  if [ "$run" != "$expected" ] || [ "$run" != "$(grep -c '^    if run == ' "$dir/main.blood")" ]; then
    echo "seed $seed: $run runs instead of $expected"
    return 1
  fi
  if ! "$certify" "${certificates[@]}" >"$dir/certify.log" 2>&1; then
    grep '^rejected' "$dir/certify.log" | head -n 3
    mismatches=$((mismatches + 1))
  fi
  certified=$(grep -c '^certified' "$dir/certify.log")
  if [ "$certified" != "$run" ]; then
    echo "seed $seed: $certified of $run certificates were accepted"
    mismatches=$((mismatches + 1))
  fi
  echo "seed $seed: $run runs, $traps traps, $certified certified, $mismatches mismatches"
  [ "$mismatches" = 0 ]
}
export -f check_group

# Checks `name_trap` itself, also with more unexpected output than a pipe can hold.
check_name_trap() {
  local sample=$work/diagnostics.txt status=0 trap='blood trap: bounds_check in cases.main at main.blood:3:4: index 9'
  printf '%s\nbacktrace:\n  #0 0x4f\n' "$trap" >"$sample"
  name_trap "$sample" && echo 'trap: bounds_check' | cmp - "$sample" || return 1
  { printf '%s\nunexpected\n' "$trap" && seq 100000; } >"$sample.long"
  cp "$sample.long" "$sample" || return 1
  name_trap "$sample" || status=$?
  [ "$status" = 1 ] && cmp "$sample.long" "$sample" || return 1
  status=0
  name_trap "$work" 2>/dev/null || status=$?
  [ "$status" = 2 ]
}

if ! check_name_trap; then
  echo 'the check of official diagnostics is broken' >&2
  exit 1
fi

{ echo order && seq "$first" $((first + groups - 1)); } | xargs -P "${JOBS:-8}" -I{} bash -c 'check_group {}'
rm -r "$work"
