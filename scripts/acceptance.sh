#!/usr/bin/env bash
# Checks that the JIT refuses programs that official Blood refuses. The programs are in
# tests/refused/programs.txt. A line `=== TYPE` starts the body of a function `main` with this
# result, which tests/refused/preamble.blood follows. A line `=== file` starts a whole file, with
# the namespace declared in front of it if it does not declare one itself. `<NAME>` stands for the
# namespace and `<CR>` for a carriage return. The file messages.txt next to them has a line for each
# program with the kinds of errors from official Blood and the message of the JIT, so that a program
# which both refuse for another reason than before is noticed. Another list can be given.
# usage: scripts/acceptance.sh [PROGRAMS]
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
jit=$root/build/jit-blood
programs=${1:-$root/tests/refused/programs.txt}
messages=$(dirname "$programs")/messages.txt
work=$root/build/acceptance
mkdir -p "$work"
work=$(mktemp -d "$work/run.XXXXXX")
export jit work

# Every program has a namespace of its own, so none can cause an error in another one.
if ! awk '
  /\r/ {
    print "line " NR " holds a carriage return, write it as <CR>"
    bad = 1
  }
  /^===/ {
    kind = substr($0, 5)
    if ($0 !~ /^=== (file|\(\)|u64|u8|bool|\[u8\]|str)$/) {
      print "line " NR " starts no known kind of program: " $0
      bad = 1
    }
    next
  }
  /p[0-9][0-9][0-9][0-9][0-9]/ || $1 == "good" || kind == "file" && /namespace/ && $0 !~ /^(pub )?namespace <NAME>([. ]|$)/ {
    print "line " NR " names another program or its own namespace without `<NAME>`: " $0
    bad = 1
  }
  END { exit bad }
' "$programs" >&2; then exit 1; fi

mkdir "$work/programs" "$work/messages"
printf 'Package {\n    name: "programs"\n}\n' >"$work/programs/package.blood"
awk -v directory="$work/programs" -v preamble="$root/tests/refused/preamble.blood" '
  function start(chosen) {
    name = chosen
    file = directory "/" name ".blood"
    if (kind != "file") {
      printf "namespace %s\nfn main(d: [u8], n: u64, m: u64, a: u8, b: u8, p: bool, q: bool)%s {\n", name, kind == "()" ? "" : " -> " kind >file
    }
    lines = ""
    named = 0
  }
  function finish() {
    if (kind != "file") {
      printf "}\n" >file
      while ((getline line < preamble) > 0) print line >file
      close(preamble)
    } else {
      if (!named) printf "namespace %s\n", name >file
      printf "%s", lines >file
    }
    close(file)
  }
  BEGIN {
    kind = "u64"
    start("good")
    print "g(n)" >file
  }
  /^=== / {
    finish()
    kind = substr($0, 5)
    start(sprintf("p%05d", ++count))
    next
  }
  {
    if (/namespace <NAME>/) named = 1
    gsub(/<CR>/, "\r")
    gsub(/<NAME>/, name)
    if (kind != "file") {
      print >file
      next
    }
    lines = lines $0 "\n"
  }
  END { finish(); print count + 0 >(directory "/../count") }
' "$programs"
count=$(cat "$work/count")

# Without a program that both accept, a mistake in the preamble would hide every other one.
"$jit" certificate "$work/programs/good.blood" --entry main >/dev/null

# The JIT has to refuse each program with exit code 2 and a message that names a place in it.
check_program() {
  local file entry status reason place
  place='^:[0-9]+:[0-9]+: .'
  for file in "$@"; do
    entry=main
    if ! grep -q 'fn main\b' "$file"; then entry=$(sed -nE 's/.*\bfn ([A-Za-z_0-9]+).*/\1/p' "$file" | head -n 1); fi
    status=0
    timeout -k 5 60 "$jit" certificate "$file" --entry "${entry:-main}" >"$file.out" 2>"$file.err" || status=$?
    reason=$(head -n 1 "$file.err")
    if [ "$status" != 2 ] || [ -s "$file.out" ] || [[ $reason != "jit-blood: $file:"* ]] ||
      ! [[ ${reason#"jit-blood: $file"} =~ $place ]]; then
      echo "the JIT does not refuse this program ($status):"
      cat "$file"
    else
      echo "${reason#"jit-blood: $file:"}" | sed -E 's/\bp[0-9]{5}\b/<NAME>/g' >"$work/messages/$(basename "$file" .blood)"
    fi
    rm "$file.out" "$file.err"
  done
}
export -f check_program
find "$work/programs" -name 'p[0-9]*.blood' -print0 | sort -z | xargs -0 -n 50 -P "${JOBS:-8}" bash -c 'check_program "$@"' _ >"$work/accepted"

# Official Blood stops at the first kind of error, so the refused files leave the package until
# it accepts the rest. Only the main place of a refusal, at the end of its first line, counts.
mkdir "$work/refused"
while ! (cd "$work/programs" && blood --db "$work/db" --all-errors --no-color check >"$work/check.log" 2>&1); do
  sed -nE 's/^\[([a-z]+)\] (rejected|unsupported) ([a-z_]+)\b.* (at |\(in )(\.\/)?(p[0-9]{5})\.blood:[0-9]+:[0-9]+(\)| .*)?$/\6 \1 \3/p' "$work/check.log" >>"$work/kinds"
  mapfile -t found < <(sed -nE 's/^\[[a-z]+\] (rejected|unsupported) .* (at |\(in )(\.\/)?((p[0-9]{5}|good)\.blood):[0-9]+:[0-9]+(\)| .*)?$/\4/p' "$work/check.log" | sort -u)
  moved=0
  for name in "${found[@]}"; do
    if [ -e "$work/programs/$name" ]; then
      mv "$work/programs/$name" "$work/refused/"
      moved=$((moved + 1))
    fi
  done
  if [ "$moved" = 0 ]; then
    echo 'the official compiler fails without naming a program:' >&2
    head -n 20 "$work/check.log" >&2
    exit 1
  fi
done
refused=$(find "$work/refused" -name 'p[0-9]*.blood' | wc -l)
find "$work/programs" -name 'p[0-9]*.blood' -exec sh -c 'echo "official Blood accepts this program:"; cat "$1"' _ {} \; >"$work/official"
cat "$work/accepted" "$work/official"
echo "acceptance: $count programs, official Blood refuses $refused, the JIT accepts $(grep -c '^the JIT does not refuse' "$work/accepted" || true)"
if [ ! -e "$work/programs/good.blood" ]; then
  echo 'official Blood refuses the control program' >&2
  exit 1
fi
for file in "$work/messages"/p*; do
  name=$(basename "$file")
  kinds=$(sed -n "s/^$name //p" "$work/kinds" | sort -u | paste -sd ,)
  echo "$kinds | $(<"$file")"
done >"$work/messages.txt"
if { [ -e "$messages" ] || [ $# = 0 ]; } && ! diff "$messages" "$work/messages.txt"; then
  echo "programs are refused for other reasons than $messages says; read them and copy $work/messages.txt" >&2
  exit 1
fi
if [ "$count" = 0 ] || [ "$refused" != "$count" ] || [ -s "$work/accepted" ]; then exit 1; fi
rm -r "$work"
