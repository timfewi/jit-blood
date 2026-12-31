#!/usr/bin/env bash
# Runs random programs and the fixed cases in tests/order, tests/texts, tests/numbers,
# tests/options, tests/errors, tests/literals, tests/lists and tests/hosts through the JIT, the
# official compiler and the Lean interpreter. The official compiler sees the functions of the
# host as part of the program and writes a trace of every call to them, which has to match the
# requests and answers in the certificate, and of the fields if the entry function fails. Every invocation gets its own directory below the work directory and keeps it
# after a failure.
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

# Shortens the message of an official `main` that failed to the name of its error, without the
# namespace of the program. Leaves any other file as it is and returns 1.
name_failure() {
  local name
  [ "$(grep -c '' "$1")" = 1 ] && name=$(grep -Ex 'blood failure: [A-Za-z0-9_.]+' "$1") || return 1
  name=${name#blood failure: }
  echo "failure: ${name#cases.}" >"$1"
}
export -f name_failure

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
  '') echo 0 0 ;;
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

# Prints the names of all errors in the order of their numbers in the JIT: those of `std`, those
# that functions of the host file `$1` list and the structs of the program `$2`.
error_names() {
  { printf 'std.NotFound\nstd.Malformed\nstd.Overflow\n' && sed -nE 's/^(pub )?fn .* fails \{ *([^}]*[^ }]) *\}.*/\2/p' "$1" | sed 's/, */\n/g' && sed -nE 's/^struct ([A-Za-z0-9_]+) .*/\1/p' "$2"; } | awk '!seen[$0]++'
}
export -f error_names

# Prints a line for each function of the host file `$1` with the numbers of its errors in the
# order of its list. The file `$2` has the names of all errors.
host_errors() {
  awk 'FNR == NR { number[$0] = FNR; next }
    /^(pub )?fn / {
      line = ""
      if (match($0, / fails \{[^}]*\}/)) {
        list = substr($0, RSTART + 8, RLENGTH - 9)
        gsub(/ /, "", list)
        count = split(list, names, ",")
        for (i = 1; i <= count; i++) line = line (i > 1 ? " " : "") number[names[i]]
      }
      print line
    }' "$2" "$1"
}
export -f host_errors

# Prints a version of the host file `$1` for the official compiler that traces each call from
# the program with its arguments and its result or its error, unless it ends with a trap. Calls
# inside the file stay untraced, like in the JIT. Functions without `pub` follow the others there.
# A program always takes the result of a call that can fail and did not.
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
  awk 'BEGIN { fields["std.Malformed"] = "at" }
  FNR == NR {
    if (/^struct [A-Za-z0-9_]+ \{ [a-z].*\}$/) {
      name = $2
      list = $0
      sub(/^[^{]*\{ */, "", list)
      sub(/ *\}$/, "", list)
      gsub(/: [^,]*/, "", list)
      fields[name] = list
    }
    next
  }
  /^pub fn / {
    head = $0
    fallible = match(head, / fails \{[^}]*\}/)
    if (fallible) {
      errors = substr(head, RSTART + 8, RLENGTH - 9)
      head = substr(head, 1, RSTART + RLENGTH - 1)
    } else sub(/ *\{.*/, "", head)
    result = head
    sub(/ fails .*/, "", result)
    if (!sub(/^.*\) -> /, "", result)) result = ""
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
    printf "%s {\n    let _ = dbg(\"%s\")\n    %suntraced_%s(%s)", head, trace, result == "" ? "" : "let traced = ", name, values
    if (fallible) {
      printf " catch {\n"
      gsub(/ /, "", errors)
      parts = split(errors, listed, ",")
      for (i = 1; i <= parts; i++) {
        trace = "answer fails " (i - 1)
        kept = split(fields[listed[i]], names, ", *")
        for (j = 1; j <= kept; j++) trace = trace " $" names[j]
        printf "        %s { %s } => {\n            let _ = dbg(\"%s\")\n            fail %s { %s }\n        }\n", listed[i], fields[listed[i]], trace, listed[i], fields[listed[i]]
      }
      printf "    }"
    }
    printf "\n    let _ = dbg(\"answer %s\")\n", result == "" ? "0" : result == "[u8]" ? "${shown(traced)}" : "$traced"
    if (fallible && result != "") printf "    let _ = dbg(\"take 0\")\n"
    printf result == "" ? "}\n" : "    traced\n}\n"
  }' "$1" "$1"
}
export -f trace_host

# Prints for each entry function of the program `$1` that can fail one more, which writes the
# fields of its error into the trace. The host file `$2` declares structs as well.
trace_ends() {
  awk 'BEGIN { fields["std.Malformed"] = "at" }
  /^struct [A-Za-z0-9_]+ \{ [a-z].*\}$/ {
    name = $2
    list = $0
    sub(/^[^{]*\{ */, "", list)
    sub(/ *\}$/, "", list)
    gsub(/: [^,]*/, "", list)
    fields[name] = list
  }
  FILENAME == ARGV[2] && /^pub fn .* fails \{/ {
    match($0, / fails \{[^}]*\}/)
    errors = substr($0, RSTART + 8, RLENGTH - 9)
    head = substr($0, 8, RSTART + RLENGTH - 8)
    name = values = head
    sub(/\(.*/, "", name)
    sub(/^[^(]*\(/, "", values)
    sub(/\).*/, "", values)
    gsub(/: [^,]*/, "", values)
    ends = ends "\npub fn ended_" head " {\n    " name "(" values ") catch {\n"
    gsub(/ /, "", errors)
    parts = split(errors, listed, ",")
    for (i = 1; i <= parts; i++) {
      trace = "fields"
      kept = split(fields[listed[i]], names, ", *")
      for (j = 1; j <= kept; j++) trace = trace " $" names[j]
      ends = ends "        " listed[i] " { " fields[listed[i]] " } => {\n            let _ = dbg(\"" trace "\")\n            fail " listed[i] " { " fields[listed[i]] " }\n        }\n"
    }
    ends = ends "    }\n}\n"
  }
  END { printf "%s", ends }' "$2" "$1"
}
export -f trace_ends

# Prints a version of the program `$1`, whose host file is `$2`, for the official compiler that
# traces each word which a function hands over besides its result: the content of an `Option` with 0 for `.None`, the
# result of a function that can fail and the fields of an error where it arises. The searches of
# the library belong to these functions, but only with a named text in front of them, and so do
# `to_str` and, with a named list, `get` and `pop`. The trace shows a list with its elements. A `fail`
# with fields needs all of them in its line and no other braces. The trace has the register of
# each word and also tells which ones the caller takes: all words of a result, and those fields
# of an error that an arm names. Such an arm gets another one with the same pattern in front of
# it, whose condition writes the trace and is false.
trace_words() {
  local names errors left
  if grep -E '[^A-Za-z0-9_]\.(rfind|get\(|pop\(|to_str\()|std\.bytes\.rfind' "$1" >&2; then
    echo 'a search from the end, get, pop and to_str need a name in front of them' >&2
    return 1
  fi
  names=$(sed -nE 's/^(pub |priv )?fn ([a-z0-9_]+)\(.*\)( -> (Option<.*|.* fails )).*/\2/p' "$1" | paste -sd '|')
  errors=$(sed -nE 's/^struct ([A-Za-z0-9_]+) \{ [a-z].*\}$/\1/p' "$1" "$2" | paste -sd '|')
  errors="${errors:+$errors|}std\.Malformed"
  sed -E "s/^((pub |priv )?fn )(${names:-none})\(/\1untraced_\3(/; s/\b([A-Za-z0-9_]+)\.(rfind(_byte)?)\(/traced_\2(\1, /g; s/\bstd\.num\.parse_u64\(/traced_parse_u64(/g
    s/\bstd\.(text\.from_utf8_slice|bytes\.to_str)\(/traced_to_str(/g; s/\b([A-Za-z0-9_]+)\.to_str\(\)/traced_to_str(\1)/g
    s/\b([A-Za-z0-9_]+)\.get\(/traced_get(\1, /g; s/\b([A-Za-z0-9_]+)\.pop\(/traced_pop(mut \1/g
    s/\bfail ($errors) (\{[^{}]*\})/fail traced_\1(\1 \2)/g; s/\btraced_std\.Malformed/traced_Malformed/g" "$1" >"$1.traced" || return 1
  left=$(grep -E "\bfail ($errors) " "$1.traced")
  if [ -n "$left" ]; then
    echo "these errors cannot be traced: $left" >&2
    return 1
  fi
  sed -nE 's/^struct ([A-Za-z0-9_]+) \{ ([a-z].*[^ ]) *\}$/\1 \2/p' "$1" "$2" >"$1.structs" || return 1
  awk 'FILENAME == ARGV[1] {
      name = $1
      sub(/^[^ ]+ /, "")
      count = split($0, fields, ", *")
      for (i = 1; i <= count; i++) { sub(/:.*/, "", fields[i]); register[name, fields[i]] = i - 1 }
      next
    }
    BEGIN { register["Malformed", "at"] = 0 }
    {
      rest = $0
      line = ""
      while (match(rest, /[A-Z][A-Za-z0-9_]* \{ [^{}]* \} =>/)) {
        pattern = substr(rest, RSTART, RLENGTH - 3)
        name = list = pattern
        sub(/ .*/, "", name)
        sub(/^[^{]*\{ /, "", list)
        sub(/ \}$/, "", list)
        condition = ""
        count = split(list, fields, ", *")
        for (i = 1; i <= count; i++) {
          bound = fields[i]
          sub(/:.*/, "", fields[i])
          if (bound !~ /: _$/ && (name, fields[i]) in register) condition = condition (condition == "" ? "" : " || ") "took(" register[name, fields[i]] ")"
        }
        before = substr(rest, 1, RSTART - 1)
        prefix = before ~ /std\.$/ ? "std." : ""
        line = line before pattern (condition == "" ? " =>" : " if " condition " => return untaken(), " prefix pattern " =>")
        rest = substr(rest, RSTART + RLENGTH)
      }
      print line rest
    }' "$1.structs" "$1.traced"
  cat <<'END'

fn untaken<T>() -> T { untaken<T>() }

fn took(register: u64) -> bool {
    let _ = dbg("take $register")
    false
}

fn traced_get<T: Clone + Show>(v: Vec<T>, i: u64) -> T fails { std.NotFound } {
    let traced = v.get_cloned(i) ?? fail std.NotFound {}
    let _ = dbg("kept 0 $traced")
    let _ = took(0)
    traced
}
fn traced_pop<T: Show>(mut v: Vec<T>) -> T fails { std.NotFound } {
    let traced = v.pop()?
    let _ = dbg("kept 0 $traced")
    let _ = took(0)
    traced
}
fn untraced_traced_rfind(d: [u8], needle: [u8]) -> Option<u64> { d.rfind(needle) }
fn untraced_traced_rfind_byte(d: [u8], c: u8) -> Option<u64> { d.rfind_byte(c) }
fn untraced_traced_parse_u64(s: str) -> u64 fails { std.Malformed, std.Overflow } {
    std.num.parse_u64(s) catch { std.Malformed { at } => fail traced_Malformed(std.Malformed { at }), _ => ? }
}
fn untraced_traced_to_str(d: [u8]) -> str fails { std.Malformed } {
    std.bytes.to_str(d) catch { std.Malformed { at } => fail traced_Malformed(std.Malformed { at }) }
}
fn traced_Malformed(move e: std.Malformed) -> std.Malformed {
    let _ = dbg("kept 0 ${e.at}")
    e
}
END
  awk '{
      name = $1
      sub(/^[^ ]+ /, "")
      printf "\nfn traced_%s(move e: %s) -> %s {\n", name, name, name
      count = split($0, fields, ", *")
      for (i = 1; i <= count; i++) {
        sub(/:.*/, "", fields[i])
        printf "    let _ = dbg(\"kept %d ${e.%s}\")\n", i - 1, fields[i]
      }
      printf "    e\n}\n"
    }' "$1.structs"
  { cat "$1" && printf 'fn traced_rfind(d: [u8], needle: [u8]) -> Option<u64> {\nfn traced_rfind_byte(d: [u8], c: u8) -> Option<u64> {\nfn traced_parse_u64(s: str) -> u64 fails { std.Malformed, std.Overflow } {\nfn traced_to_str(d: [u8]) -> str fails { std.Malformed } {\n'; } |
    awk '/^(pub |priv )?fn .*\) -> (Option<|.* fails )/ {
      head = $0
      sub(/^(pub |priv )?fn /, "", head)
      fallible = head ~ / fails \{/
      if (fallible) match(head, / fails \{[^}]*\}/)
      else match(head, / *\{/)
      head = fallible ? substr(head, 1, RSTART + RLENGTH - 1) : substr(head, 1, RSTART - 1)
      name = list = result = head
      sub(/\(.*/, "", name)
      sub(/^[^(]*\(/, "", list)
      sub(/\).*/, "", list)
      gsub(/: [^,]*/, "", list)
      sub(/^.*\) -> /, "", result)
      sub(/ fails .*/, "", result)
      printf "\nfn %s {\n    let traced = untraced_%s(%s)%s\n", head, name, list, fallible ? "?" : ""
      if (result ~ /^Option/) {
        if (fallible) printf "    let _ = dbg(\"kept 0 ${traced is .Some(_)}\")\n"
        printf "    let _ = dbg(\"kept %d ${traced ?? %s}\")\n", fallible, result ~ /<bool>$/ ? "false" : "0"
        if (fallible) printf "    let _ = took(0)\n"
        printf "    let _ = took(%d)\n", fallible
      } else if (result ~ /^Vec/) {
        printf "    let shown = \"\"\n    for x in traced { shown.push(\",%s\") }\n", result ~ /<bool>$/ ? "${if x { 1u64 } else { 0u64 }}" : "$x"
        printf "    let _ = dbg(\"kept 0 l$shown\")\n    let _ = took(0)\n"
      } else printf "    let _ = dbg(\"kept 0 %s\")\n    let _ = took(0)\n", result == "[u8]" || result == "str" ? "${shown(traced)}" : "$traced"
      printf "    traced\n}\n"
    }'
}
export -f trace_words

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
# follows the other numbers of that function. A program that reads no bytes of a text lacks it, so
# the caller then uses the certificate of a copy with one more function that reads such a byte.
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

# Prints where the text that the word `$1` describes is: the bytes of the context, of the host
# answers or of the strings of the program, the position in them and the length.
text_place() {
  local address=$((($1 >> 32) & 4294967295)) length=$(($1 & 4294967295))
  if ((address < 2147483648)); then
    echo "context $address $length"
  elif ((address < 4293918720)); then
    echo "answers $((address - 2147483648)) $length"
  else
    echo "strings $((address - 4293918720)) $length"
  fi
}
export -f text_place

# Prints the calls in the certificate `$1` without the requests for lists, which follow from the
# number `$2` + 3 on. It replays them with lists of its own and names each request that no list
# allows and each answer that is not the one of the replay. Lists can only be released down to a
# count that a request for the number of lists had as its answer. An assignment only takes a
# newer list, which nothing uses afterwards. An element needs a request for the length since the
# last change of its list. For every word that a function gives away with the request `$2` + 1
# the file `$1.lists` gets the elements of the list with this number, in case that the word is
# one that still has its elements. The replay takes the elements from the requests
# themselves, and no official trace shows them. So a missing request or a wrong element goes
# unnoticed in a run where no result, trap, host call or word between functions depends on it.
# `$1.requests` gets the names and arguments of all requests, and fixed cases with a file
# `requests.txt` compare them with expected ones, which cover each request and each operator.
certified_lists() {
  : >"$1.lists" && : >"$1.requests" || return 1
  awk -v first="$(($2 + 3))" -v shown="$1.lists" -v named="$1.requests" '
    function wrong(text) { print "the request for lists \"" request "\" " text }
    function exists(list) {
      if (list !~ /^[0-9]+$/ || list + 0 >= count) wrong("needs a list that does not exist")
      else if (list in taken) wrong("needs a list whose elements an assignment has taken")
      else return 1
      return 0
    }
    BEGIN { count = marks = 0; split("0 2 2 1 3 2 0 1 2", counts, " "); split("new push read length write shrink count release move", names, " ") }
    /^ask / && pending { wrong("has no answer") }
    /^ask / && $3 >= first {
      request = $0
      kind = $3 - first
      pending = 1
      answer = "0"
      line = names[kind + 1]
      for (i = 4; i <= NF; i++) line = line " " $i
      print line >named
      if (kind > 8) wrong("is unknown")
      else if (NF != 3 + counts[kind + 1]) wrong("has " NF " fields")
      else if (kind == 0) { answer = count ""; delete taken[count]; delete measured[count]; size[count++] = 0 }
      else if (kind == 6) { answer = count ""; saved[++marks] = count }
      else if (kind == 7) {
        while (marks && saved[marks] > $4 + 0) marks--
        if (marks && saved[marks] == $4 + 0) count = $4 + 0
        else wrong("releases lists from a number on that no loop has saved")
      }
      else if (!exists($4)) answer = "none"
      else if (kind == 1) { items[$4, size[$4]++] = $5; delete measured[$4] }
      else if (kind == 3) { answer = size[$4] ""; measured[$4] = 1 }
      else if (kind == 5) { if ($5 + 0 < size[$4]) size[$4] = $5 + 0; delete measured[$4] }
      else if (kind == 8) {
        if (exists($5) && $4 + 0 < $5 + 0) {
          for (i = 0; i < size[$5]; i++) items[$4, i] = items[$5, i]
          size[$4] = size[$5]
          delete measured[$4]
          taken[$5] = 1
        } else wrong("moves no newer list")
      } else if (!($4 in measured)) wrong("reads or changes an element without the length")
      else if ($5 + 0 >= size[$4]) wrong("is outside of the list")
      else if (kind == 2) answer = items[$4, $5] ""
      else { items[$4, $5] = $6; delete measured[$4] }
      next
    }
    /^answer / && pending {
      if (NF != 2 || $2 "" != answer) wrong("has the answer " $2 " instead of " answer)
      pending = 0
      next
    }
    /^ask / && $3 == first - 2 {
      list = "l"
      if ($5 ~ /^[0-9]+$/ && $5 + 0 < count && !($5 in taken)) for (i = 0; i < size[$5]; i++) list = list "," items[$5, i]
      else list = "none"
      print list >shown
    }
    /^ask / || /^answer / { print }
    END { if (pending) wrong("has no answer") }' "$1"
}
export -f certified_lists

# Prints the word for the last answer of the host. `$1` is `x` and its bytes as hexadecimal
# digits, and `$2` has those of all answers up to this one.
certified_answer() { printf '%u' $(((2147483648 + (${#2} - ${#1} + 1) / 2) << 32 | (${#1} - 1) / 2)); }
export -f certified_answer

# Prints the calls of host functions in the certificate `$1`, whose host has `$2` functions, in
# the form of the trace `$3`, which tells the texts from the numbers. The context `$4` and the
# strings `$5` are those of `certified_text`. Behind the functions of the host follow one that
# reads a byte of an answer, one that gives a word away and one that takes it. Their answers and
# their fuel are checked here, and `same_words` compares their registers. A call can only name
# bytes of earlier answers, and a text that the host answers follows them. A function gives its
# words away one after the other from register 0 on, and its caller takes some of them directly
# afterwards. Each step costs one unit of fuel. The file `$1.events` gets the words with their
# registers, the registers taken, the positions of the bytes read and the calls of host
# functions in their order. Line for line the file `$7` has the numbers of the errors of each
# host function. One that can fail answers with zero or the number of its error, and its result
# or the fields of the error, which the trace has, are in the registers. The same list `$6`
# without bytes comes from the official program and tells here which words are texts. No official trace shows which bytes a program reads. So the
# bytes in random programs are only checked for their positions and values, and a needless read
# in one goes unnoticed. Fixed cases with a file `reads.txt` compare them with expected ones.
# The file `$1.places` tells where each text is that a function gives away. The official trace only
# has its bytes. So a random program may take equal bytes from another place unnoticed, and fixed
# cases with a file `places.txt` compare the places with expected ones.
certified_calls() {
  local words traced hint word list answers='' read_at='' given='' taken='' last='' asked='' registers=() raised=() errors=() i
  mapfile -t raised <"$7" || return 1
  if [ -n "$(tail -c 1 "$1")" ]; then echo "the last line of the certificate is incomplete"; fi
  certified_lists "$1" "$2" >"$1.checked" || return 1
  grep '^the request for lists' "$1.checked"
  sed '/^the request for lists/d' "$1.checked" >"$1.calls" || return 1
  : >"$1.events" && : >"$1.places" || return 1
  while read -r -a words; do
    if [ "${words[0]}" = ask ] && [ -n "$read_at" ]; then echo "no answer for byte $read_at of the answers"; fi
    if [ "${words[0]}" = ask ] && [ -n "$given$taken" ]; then echo "no answer for the kept word $given$taken"; fi
    if [ "${words[0]}" = ask ] && ((words[2] >= $2)) && [ ${#words[@]} != $((words[2] == $2 + 1 ? 5 : 4)) ]; then echo "a kept word or a byte has ${#words[@]} fields: ${words[*]}"; fi
    if [ "${words[0]}" = answer ] && [ ${#words[@]} != 2 ]; then echo "an answer to a kept word or another call has ${#words[@]} fields"; fi
    if [ "${words[0]}" = ask ] && ((words[2] > $2)); then
      if [ -n "$last" ] && [ "${words[1]}" != "$((last - 1))" ] && [ "${words[2]} ${words[3]}" != "$(($2 + 1)) 0" ]; then echo "something runs before the kept word ${words[3]}"; fi
      if [ "${words[2]}" = "$(($2 + 1))" ]; then
        if [ "${words[3]}" = 0 ]; then registers=(); fi
        if [ "${words[3]}" != ${#registers[@]} ] || { [ "${words[3]}" != 0 ] && [ -z "$last" ]; }; then echo "the kept word ${words[3]} is out of order"; fi
        given=${words[3]}
        registers+=("${words[4]:-}")
        word=${words[4]:-}
        read -r -a hint <&4 || hint=()
        read -r list <&5 || list=none
        if [[ ${hint[2]:-} == l* ]]; then word=$list; fi
        if [[ ${hint[2]:-} == x* ]]; then
          text_place "$word" >>"$1.places"
          word=$(certified_text "$word" "$4" "$answers" "$5")
        fi
        echo "kept $given $word" >>"$1.events"
      else
        if [ -z "$last" ]; then echo "something runs before the kept word ${words[3]} is taken"; fi
        taken=${words[3]}
        read -r -a hint <&4 || hint=()
        echo "take $taken" >>"$1.events"
      fi
      last=${words[1]}
      continue
    fi
    if [ "${words[0]}" = answer ] && [ -n "$given" ]; then
      if [ "${words[1]}" != 0 ]; then echo "the answer to a kept word is ${words[1]}"; fi
      given=
      continue
    fi
    if [ "${words[0]}" = answer ] && [ -n "$taken" ]; then
      if [ "${words[1]}" != "${registers[taken]:-none}" ]; then echo "the kept word $taken is ${words[1]} instead of ${registers[taken]:-none}"; fi
      taken=
      continue
    fi
    last=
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
    if [ "${words[0]}" = ask ]; then
      echo call >>"$1.events"
      read -r -a hint <&4 || hint=()
      asked=${words[1]}
      read -r -a errors <<<"${raised[words[2]]:-}"
    fi
    read -r -a traced <&3 || traced=()
    if [ "${words[0]}" = answer ] && [ ${#errors[@]} != 0 ]; then
      if [ "${traced[1]:-}" = fails ]; then
        word=${errors[${traced[2]:-0}]:-none}
        registers=("${traced[@]:3}")
      else
        word=0
        registers=("${traced[1]:-none}")
        if [[ ${registers[0]} == x* ]]; then
          answers+=${registers[0]#x}
          registers=("$(certified_answer "${registers[0]}" "$answers")")
        fi
      fi
      if [ "${words[1]}" != "$word" ]; then echo "a function of the host that can fail answers ${words[1]} instead of $word"; fi
      last=$asked
      echo "${traced[*]}"
      continue
    fi
    if [ "${words[0]}" = answer ] && [[ ${traced[1]:-} == x* ]]; then
      answers+=${traced[1]#x}
      if [ "${words[1]}" != "$(certified_answer "${traced[1]}" "$answers")" ]; then echo "an answer does not follow the earlier ones"; fi
    fi
    for i in "${!words[@]}"; do
      if [[ ${traced[i]:-} == x* ]]; then words[i]=$(certified_text "${words[i]}" "$4" "$answers" "$5"); fi
    done
    echo "${words[*]}"
  done <"$1.calls" 3<"$3" 4<"$6" 5<"$1.lists"
  if [ -n "$read_at" ]; then echo "no answer for byte $read_at of the answers"; fi
  if [ -n "$given$taken" ]; then echo "no answer for the kept word $given$taken"; fi
}
export -f certified_calls

# Tells whether the official trace `$1` has the same calls, the same words in the same registers
# and the same registers taken as the events `$2` of a certificate.
same_words() { sed '/^byte /d' "$2" | cmp -s "$1" -; }
export -f same_words

# Tells whether the kept texts are at the places `$1`, separated by commas, in the list `$2`.
same_places() { [ "$1" = "$(paste -sd , "$2")" ]; }
export -f same_places

# Tells whether the requests for lists `$1`, separated by commas, are those in the list `$2`.
same_requests() { [ "$1" = "$(paste -sd , "$2" | sed 's/,/, /g')" ]; }
export -f same_requests

# Tells whether the file `$2` has `$1` lines and the list `$3` the run of each of them once.
requested_once() { [ "$(grep -c '' "$2")" = "$1" ] && [ "$(sort -u "$3" | wc -l)" = "$1" ] && sed 's/: .*//' "$2" | sort | cmp -s - <(sort "$3"); }
export -f requested_once

check_group() {
  set +e -uo pipefail
  local certified context names places lists wanted recorded ending argument functions plain fallible expected=40 listed=0 seed=$1 dir=$work/$1 run=0 requests=0 mismatches=0 traps=0 failures=0 certificates=()
  mkdir -p "$dir"
  if [ "$seed" = order ]; then
    cp "$root"/tests/order/* "$dir/" || return 1
    expected=219
  elif [ "$seed" = texts ]; then
    cp "$root"/tests/texts/* "$dir/" || return 1
    expected=140
  elif [ "$seed" = numbers ]; then
    cp "$root"/tests/numbers/* "$dir/" || return 1
    expected=273
  elif [ "$seed" = options ]; then
    cp "$root"/tests/options/* "$dir/" || return 1
    expected=239
  elif [ "$seed" = errors ]; then
    cp "$root"/tests/errors/* "$dir/" || return 1
    expected=357
  elif [ "$seed" = literals ]; then
    cp "$root"/tests/literals/* "$dir/" || return 1
    expected=12
  elif [ "$seed" = lists ]; then
    cp "$root"/tests/lists/* "$dir/" || return 1
    expected=295
    listed=28
  elif [ "$seed" = hosts ]; then
    cp "$root"/tests/hosts/* "$dir/" || return 1
    expected=190
  elif ! "$fuzz" "$seed" "$dir" || [ ! -s "$dir/runs.txt" ]; then
    echo "seed $seed: the generator failed"
    return 1
  fi
  rm -f "$dir/cases"
  names=$(sed -nE 's/^pub fn ([a-z0-9_]+)\(.*\) (-> .* )?fails \{.*/\1/p' "$dir/cases.blood" | paste -sd '|')
  mkdir -p "$dir/traced" && cp "$dir/package.blood" "$dir/traced/" && sed -E "s/\b(${names:-none})\(/ended_\1(/" "$dir/main.blood" >"$dir/traced/main.blood" || return 1
  { trace_words "$dir/cases.blood" "$dir/host.blood" && trace_ends "$dir/cases.blood" "$dir/host.blood"; } >"$dir/traced/cases.blood" && trace_host "$dir/host.blood" >"$dir/traced/host.blood" || return 1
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
  functions=$(grep -cE '^(pub )?fn ' "$dir/host.blood")
  error_names "$dir/host.blood" "$dir/cases.blood" >"$dir/errors.txt" && host_errors "$dir/host.blood" "$dir/errors.txt" >"$dir/host.errors" || return 1
  while read -r entry arguments || [ -n "$entry" ]; do
    local status observed certificate traced answers strings events kind=number
    if grep -Eq "^pub fn $entry\(.*\) -> \[u8\] (fails )?\{" "$dir/cases.blood"; then kind=text; fi
    if grep -Eq "^pub fn $entry\([^)]*\) (fails )?\{" "$dir/cases.blood"; then kind=nothing; fi
    fallible=
    if grep -Eq "^pub fn $entry\([^)]*\) (-> .* )?fails \{" "$dir/cases.blood"; then fallible=1; fi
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
    if [ "$status" = 1 ] && [ -n "$fallible" ]; then name_failure "$dir/official.err" && failures=$((failures + 1)); fi
    if ! { [ "$status" = 0 ] && case $kind in text) ;; nothing) [ ! -s "$dir/official.out" ] ;; *) grep -Eqx '[0-9]+|true|false' "$dir/official.out" ;; esac && [ ! -s "$dir/official.err" ]; } &&
      ! { [ "$status" = 101 ] && grep -Eqx "trap: ($traps_known)" "$dir/official.err" && [ ! -s "$dir/official.out" ]; } &&
      ! { [ "$status" = 1 ] && grep -Eqx 'failure: .*' "$dir/official.err" && grep -Fqx "$(sed 's/^failure: //' "$dir/official.err")" "$dir/errors.txt" && [ ! -s "$dir/official.out" ]; }; then
      echo "seed $seed run $run ($entry $arguments): the official program ended with $status and neither a result, a known trap nor an error"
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
    if [ -n "$fallible" ] && [ "$status" = 0 ]; then ending='0 0'; fi
    if [ -n "$fallible" ] && [ "$status" = 1 ]; then ending="0 $(grep -Fnx "$(sed 's/^failure: //' "$dir/official.err")" "$dir/errors.txt" | cut -d : -f 1)"; fi
    answers=$(sed -n 's/^answer x//p' "$dir/jit.err" | tr -d '\n')
    strings=$(certified_strings "$dir/$run.cert")
    if [ -z "$strings" ]; then
      { cat "$dir/cases.blood" && printf '\nfn reads_strings() -> u8 { let d: [u8] = b"."; d[0] }\n'; } >"$dir/reading.blood"
      # shellcheck disable=SC2086
      timeout -k 5 120 "$jit" certificate "$dir/reading.blood" --host "$dir/host.blood" $arguments --entry "$entry" --context "$dir/context.bin" >"$dir/reading.cert" 2>"$dir/reading.err"
      strings=$(certified_strings "$dir/reading.cert")
      if [ -z "$strings" ]; then
        echo "seed $seed run $run ($entry $arguments): the strings of the program are unknown, see $dir/reading.err"
        mismatches=$((mismatches + 1))
      fi
    fi
    if [ "$status" = 101 ] && [[ $(tail -n 1 "$dir/$run.cert") == 'ask '* ]]; then ending=; fi
    wanted="$ending $context"
    for argument in $arguments; do
      case $argument in true) wanted+=' 1' ;; false) wanted+=' 0' ;; *) wanted+=" $argument" ;; esac
    done
    recorded=$(sed -n 's/^end \([0-9]* [0-9]*\) [0-9]*$/\1/p' "$dir/$run.cert")
    if [ "$kind" = text ] && [ -z "$fallible" ] && [[ $recorded == '0 '* ]]; then recorded="0 $(certified_text "${recorded#* }" "$context" "$answers" "$strings")"; fi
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
    if ! sed -E '/^blood (blame|trap)/,$!{/^(host\.blood:[0-9]+: (ask|answer|take)|cases\.blood:[0-9]+: (kept|take|fields))( |$)/d}' "$dir/traced.err" >"$dir/traced.trap" ||
      ! sed -nE 's/^host\.blood:[0-9]+: ((ask|answer) .*)$/\1/p' "$dir/traced.err" | sed 's/ true\b/ 1/g; s/ false\b/ 0/g' >"$dir/$run.traced" ||
      ! sed -nE 's/^cases\.blood:[0-9]+: ((kept|take) .*)$/\1/p; s/^host\.blood:[0-9]+: ask .*$/call/p; s/^host\.blood:[0-9]+: (take .*)$/\1/p' "$dir/traced.err" | sed 's/ true$/ 1/; s/ false$/ 0/' >"$dir/$run.kept" ||
      ! sed -nE '/^(ask|answer) /p' "$dir/jit.err" >"$dir/jit.calls" ||
      ! sed -E 's/^ask [0-9]+ /ask /' "$dir/jit.calls" >"$dir/$run.asked" ||
      ! certified_calls "$dir/$run.cert" "$functions" "$dir/jit.calls" "$context" "$strings" "$dir/$run.kept" "$dir/host.errors" >"$dir/certificate.calls" ||
      ! sed -nE 's/^cases\.blood:[0-9]+: (fields.*)$/\1/p' "$dir/traced.err" | sed 's/ true\b/ 1/g; s/ false\b/ 0/g' >"$dir/official.fields" ||
      ! cat "$dir/certificate.calls" "$dir/official.fields" "$dir/official.err" >"$dir/wanted.err"; then
      echo "seed $seed run $run ($entry $arguments): the host calls are unreadable"
      return 1
    fi
    if [ "$traced" = 101 ]; then name_trap "$dir/traced.trap"; fi
    if [ "$traced" = 1 ] && [ -n "$fallible" ]; then name_failure "$dir/traced.trap"; fi
    if [ "$traced" = 0 ] && [ -n "$fallible" ] && [ "$kind" != nothing ]; then
      if [ "$(tail -n 1 "$dir/$run.kept")" != 'take 0' ]; then
        echo "seed $seed run $run ($entry $arguments): the traced program does not end with its result"
        mismatches=$((mismatches + 1))
      fi
      sed -i '$d' "$dir/$run.kept"
    fi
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
    if [ -e "$dir/places.txt" ]; then
      places=$(sed -n "s/^$entry${arguments:+ $arguments}: //p" "$dir/places.txt")
      if ! same_places "$places" "$dir/$run.cert.places"; then
        echo "seed $seed run $run ($entry $arguments): the kept texts '$(paste -sd , "$dir/$run.cert.places")' are not where places.txt expects them"
        mismatches=$((mismatches + 1))
      fi
    fi
    if [ "$listed" != 0 ] && lists=$(grep "^$entry${arguments:+ $arguments}: " "$dir/requests.txt"); then
      echo "$entry${arguments:+ $arguments}" >>"$dir/requested.txt"
      if ! same_requests "${lists#*: }" "$dir/$run.cert.requests"; then
        echo "seed $seed run $run ($entry $arguments): the requests for lists '$(paste -sd , "$dir/$run.cert.requests")' differ from requests.txt"
        mismatches=$((mismatches + 1))
      fi
    fi
    if ! same_words "$dir/$run.kept" "$dir/$run.cert.events"; then
      echo "seed $seed run $run ($entry $arguments): the words between functions differ, see $dir/$run.kept and $dir/$run.cert.events"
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
  if [ "$listed" != 0 ] && ! requested_once "$listed" "$dir/requests.txt" "$dir/requested.txt"; then
    echo "seed $seed: requests.txt has to have $listed lines, each for another one of the runs"
    return 1
  fi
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
  echo "seed $seed: $run runs, $traps traps, $failures failures, $requests requests, $certified certified, $mismatches mismatches"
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

# Checks that `certified_calls` accepts kept words and names each kind of mistake. The host has
# three functions here, so number 3 reads bytes, 4 gives a word away and 5 takes it.
check_kept_words() {
  local sample=$work/kept.txt none=$work/no_trace.txt give='ask 9 4 0 7\nanswer 0\n' take='ask 8 5 0\nanswer 7\n' case found word
  : >"$none"
  for case in "$give" "$give$take" "${give}ask 8 4 1 6\nanswer 0\nask 7 5 1\nanswer 6\nask 6 5 0\nanswer 7\n" "${give}ask 3 4 0 5\nanswer 0\n"; do
    printf '%b' "$case" >"$sample"
    [ -z "$(certified_calls "$sample" 3 "$none" - '' "$none" "$none")" ] || return 1
  done
  [ "$(paste -sd ' ' "$sample.events")" = 'kept 0 7 kept 0 5' ] || return 1
  for case in 'ask 9 4 0 7\n' 'ask 9 4 0\nanswer 0\n' 'ask 9 4 0 7 42\nanswer 0\n' 'ask 9 4 0 7\nanswer 7\n' 'ask 9 4 0 7\nanswer 0 1\n' 'ask 9 4 1 7\nanswer 0\n' "$take" "${give}ask 8 5 0 42\nanswer 7\n" \
    "${give}ask 8 6 0\nanswer 7\n" "${give}ask 7 5 0\nanswer 7\n" "${give}ask 8 5 1\nanswer 7\n" "${give}ask 8 5 0\nanswer 6\n" "${give}ask 8 5 0\n" "${give}ask 8 4 2 6\nanswer 0\n" "${give}ask 7 4 1 6\nanswer 0\n" "${give}ask 8 1 0\nanswer 5\n$take" "$give${take}ask 7 4 0 5\nanswer 0\nask 6 5 0\nanswer 7\n"; do
    printf '%b' "$case" >"$sample"
    found=$(certified_calls "$sample" 3 "$none" - '' "$none" "$none")
    [[ $found == *'kept word'* || $found == *'request for lists'* ]] || return 1
  done
  local two="${give}ask 8 4 1 6\nanswer 0\n" official=$work/official.txt
  local traced=$work/calls.txt place
  printf 'ask 9 0 1\nanswer x7861\n' >"$traced"
  printf 'call\nkept 0 x61\ntake 0\n' >"$official"
  for case in '1 context 0 1' '18442240474082181121 strings 0 1' '9223372041149743105 answers 1 1'; do
    read -r word case <<<"$case"
    printf 'ask 9 0 1\nanswer 9223372036854775810\nask 8 4 0 %s\nanswer 0\nask 7 5 0\nanswer %s\n' "$word" "$word" >"$sample"
    certified_calls "$sample" 3 "$traced" 61 61 "$official" "$none" | cmp -s "$traced" - && same_words "$official" "$sample.events" || return 1
    for place in 'context 0 1' 'strings 0 1' 'answers 1 1'; do
      if same_places "$place" "$sample.places"; then [ "$place" = "$case" ] || return 1; else [ "$place" != "$case" ] || return 1; fi
    done
  done
  printf 'kept 0 7\nkept 1 6\ntake 1\n' >"$official"
  printf '%b' "${two}ask 7 5 1\nanswer 6\n" >"$sample"
  [ -z "$(certified_calls "$sample" 3 "$none" - '' "$official" "$none")" ] && same_words "$official" "$sample.events" || return 1
  for case in "$two" "${two}ask 7 5 0\nanswer 7\n" "${two}ask 7 5 0\nanswer 7\nask 6 5 1\nanswer 6\n" "${two}ask 7 5 1\nanswer 6\nask 6 5 1\nanswer 6\n" "${give}ask 8 4 0 6\nanswer 0\nask 7 5 0\nanswer 6\n"; do
    printf '%b' "$case" >"$sample"
    found=$(certified_calls "$sample" 3 "$none" - '' "$official" "$none")
    if [ -z "$found" ] && same_words "$official" "$sample.events"; then return 1; fi
  done
  local errors=$work/errors.txt
  printf '\n5 2\n1\n' >"$errors"
  while IFS='|' read -r case found word; do
    printf '%b' "$case" >"$sample"
    printf 'ask 9 1 3\n%b\n' "$found" >"$traced"
    printf 'call\n%b' "$word" >"$official"
    [ "$(certified_calls "$sample" 3 "$traced" - '' "$official" "$errors")" = "$(cat "$traced")" ] && same_words "$official" "$sample.events" || return 1
  done <<'END'
ask 9 1 3\nanswer 0\nask 8 5 0\nanswer 7\n|answer 7|take 0\n
ask 9 1 3\nanswer 0\nask 8 5 0\nanswer 9223372036854775810\n|answer x6162|take 0\n
ask 9 1 3\nanswer 5\nask 8 5 1\nanswer 6\nask 7 5 0\nanswer 7\n|answer fails 0 7 6|take 1\ntake 0\n
ask 9 1 3\nanswer 2\n|answer fails 1|
END
  while IFS='|' read -r case found; do
    printf 'ask 9 1 3\n%b' "$case" >"$sample"
    printf 'ask 9 1 3\n%b\n' "$found" >"$traced"
    if [ "$(certified_calls "$sample" 3 "$traced" - '' "$none" "$errors")" = "$(cat "$traced")" ]; then return 1; fi
  done <<'END'
answer 7\n|answer 7
answer 1\n|answer 7
answer 0\nask 8 5 0\nanswer 6\n|answer 7
answer 0\nask 7 5 0\nanswer 7\n|answer 7
answer 0\nask 8 5 1\nanswer 7\n|answer 7
answer 0\nask 8 5 0\nanswer 9223372041149743106\n|answer x6162
answer 0\n|answer fails 0 7
answer 2\n|answer fails 0 7
answer 5\n|answer fails 1
answer 5\n|answer fails 2
answer 5\nask 8 5 1\nanswer 7\n|answer fails 0 7
answer 5\nask 8 5 0\nanswer 6\n|answer fails 0 7
END
}

# Checks the numbers of the errors, the trace of a function of the host that can fail and the
# messages of a failed program.
check_errors() {
  local sample=$work/host_errors.txt found
  printf 'struct Late { }\nstruct Odd { a: u64, b: bool }\npub fn f(a: u64, d: [u8]) -> [u8] fails { Odd, std.Malformed } { d }\nfn g() { }\nfn h() fails { Late, Odd, std.NotFound } { }\n' >"$sample.host"
  printf 'struct Own { }\npub fn main() -> u64 fails { std.NotFound, Own } { 1 }\n' >"$sample.cases"
  error_names "$sample.host" "$sample.cases" >"$sample" || return 1
  [ "$(paste -sd ' ' "$sample")" = 'std.NotFound std.Malformed std.Overflow Odd Late Own' ] || return 1
  [ "$(host_errors "$sample.host" "$sample" | paste -sd ,)" = '4 2,,5 4 1' ] || return 1
  trace_host "$sample.host" | grep -Fq 'let _ = dbg("answer fails 0 $a $b")' || return 1
  printf 'blood failure: cases.Odd\n' >"$sample"
  name_failure "$sample" && [ "$(cat "$sample")" = 'failure: Odd' ] || return 1
  printf 'blood failure: std.NotFound\n' >"$sample"
  name_failure "$sample" && [ "$(cat "$sample")" = 'failure: std.NotFound' ] || return 1
  for found in 'blood failure: std.NotFound\nmore\n' 'blood trap: x\n' ''; do
    printf '%b' "$found" >"$sample"
    if name_failure "$sample"; then return 1; fi
  done
}

# Checks that `certified_lists` accepts correct requests and names each kind of mistake. The host
# has no functions here, so that number 3 asks for a new list.
check_lists() {
  local sample=$work/lists.txt new='ask 9 3\nanswer 0\n' two case found
  two="${new}ask 8 3\nanswer 1\nask 7 4 0 7\nanswer 0\nask 6 4 0 18446744073709551615\nanswer 0\nask 5 6 0\nanswer 2\nask 5 6 1\nanswer 0\n"
  printf '%b' "${two}ask 5 5 0 1\nanswer 18446744073709551615\nask 5 7 0 0 3\nanswer 0\nask 5 1 0 0\nanswer 0\nask 5 1 0 1\nanswer 0\nask 5 1 0 5\nanswer 0\nask 5 8 0 9\nanswer 0\nask 5 6 0\nanswer 2\nask 5 4 1 5\nanswer 0\nask 5 11 0 1\nanswer 0\nask 5 1 0 1\nanswer 0\nask 5 6 0\nanswer 1\nask 5 5 0 0\nanswer 5\nask 5 7 0 0 6\nanswer 0\nask 5 6 0\nanswer 1\nask 5 5 0 0\nanswer 6\nask 5 8 0 1\nanswer 0\nask 5 6 0\nanswer 1\nask 5 9\nanswer 2\nask 5 3\nanswer 2\nask 5 9\nanswer 3\nask 5 3\nanswer 3\nask 5 10 3\nanswer 0\nask 5 10 2\nanswer 0\nask 5 3\nanswer 2\nask 5 6 2\nanswer 0\nask 5 10 2\nanswer 0\n" >"$sample"
  [ "$(certified_lists "$sample" 0 | paste -sd ' ')" = 'ask 5 1 0 0 answer 0 ask 5 1 0 1 answer 0 ask 5 1 0 5 answer 0 ask 5 1 0 1 answer 0' ] && [ "$(paste -sd ' ' "$sample.lists")" = 'l,3,18446744073709551615 l none none' ] || return 1
  printf '%b' "${new}ask 8 4 0 5\nanswer 0\nask 7 6 0\nanswer 1\nask 6 9\nanswer 1\n" >"$sample"
  [ -z "$(certified_lists "$sample" 0)" ] && same_requests 'new, push 0 5, length 0, count' "$sample.requests" || return 1
  for case in 'new, push 0 0, length 0, count' 'new, length 0, count' 'new, push 0 5, length 0' 'new, push 0 5, count, length 0' 'new, push 0 5, length 0, count, count' ''; do
    if same_requests "$case" "$sample.requests"; then return 1; fi
  done
  printf 'f 1: new\ng 2: new' >"$sample"
  printf 'g 2\nf 1\n' >"$sample.runs"
  requested_once 2 "$sample" "$sample.runs" || return 1
  for case in 'f 1\n' 'f 1\nf 1\n' 'f 1\ng 2\ng 2\n' 'f 1\ng 3\n' ''; do
    printf '%b' "$case" >"$sample.runs"
    if requested_once 2 "$sample" "$sample.runs"; then return 1; fi
  done
  printf 'g 2\nf 1\n' >"$sample.runs"
  for case in 'f 1: new\n' 'f 1: new\nf 1: new\n' 'f 1: new\ng 2: new\nh 3: new' ''; do
    printf '%b' "$case" >"$sample"
    if requested_once 2 "$sample" "$sample.runs"; then return 1; fi
  done
  for case in 'ask 5 3\nanswer 1' 'ask 5 3\nanswer 3' 'ask 5 3 1\nanswer 2' 'ask 5 4 2 1\nanswer 0' 'ask 5 4 0 1\nanswer 1' 'ask 5 4 0\nanswer 0' 'ask 5 5 0 0\nanswer 8' 'ask 5 5 0 1\nanswer 18446744073709551614' 'ask 5 5 0 2\nanswer 0' 'ask 5 5 1 0\nanswer 0' 'ask 5 6 0\nanswer 1' 'ask 5 6 2\nanswer 0' \
    'ask 5 7 0 2 1\nanswer 0' 'ask 5 7 0 1 1\nanswer 1' 'ask 5 8 2 0\nanswer 0' 'ask 5 8 0 0\nanswer 2' 'ask 5 9\nanswer 1' 'ask 5 9\nanswer 2\nask 5 10 3\nanswer 0' 'ask 5 10 0\nanswer 0' 'ask 5 10 2\nanswer 0' 'ask 5 9\nanswer 2\nask 5 10 1\nanswer 0' \
    'ask 5 9\nanswer 2\nask 5 3\nanswer 2\nask 5 10 2\nanswer 0\nask 5 6 2\nanswer 0' 'ask 5 9\nanswer 2\nask 5 3\nanswer 2\nask 5 9\nanswer 3\nask 5 10 2\nanswer 0\nask 5 3\nanswer 2\nask 5 3\nanswer 3\nask 5 10 3\nanswer 0' \
    'ask 5 11 0 0\nanswer 0' 'ask 5 11 0 2\nanswer 0' 'ask 5 11 1 0\nanswer 0' \
    'ask 5 7 0 0 8\nanswer 0\nask 5 7 0 1 8\nanswer 0' 'ask 5 7 0 0 8\nanswer 0\nask 5 5 0 0\nanswer 8' 'ask 5 4 1 8\nanswer 0\nask 5 5 1 0\nanswer 8' 'ask 5 8 0 1\nanswer 0\nask 5 7 0 0 8\nanswer 0' 'ask 5 4 1 8\nanswer 0\nask 5 11 0 1\nanswer 0\nask 5 5 0 0\nanswer 8' 'ask 5 3\nanswer 2\nask 5 5 2 0\nanswer 0' \
    'ask 5 3\nanswer 2\nask 5 11 0 2\nanswer 0\nask 5 11 1 2\nanswer 0' 'ask 5 11 0 1\nanswer 0\nask 5 6 1\nanswer 0' 'ask 5 11 0 1\nanswer 0\nask 5 4 1 2\nanswer 0' 'ask 5 12 0\nanswer 0' 'ask 5 6 0' 'ask 5 6 0\nask 5 6 0\nanswer 2' 'ask 5 6 0\nanswer 2 2'; do
    printf '%b\n' "$two$case" >"$sample"
    found=$(certified_lists "$sample" 0)
    [[ $found == *'the request for lists'* ]] || return 1
  done
}

if ! check_name_trap; then
  echo 'the check of official diagnostics is broken' >&2
  exit 1
fi
if ! check_lists; then
  echo 'the check of lists is broken' >&2
  exit 1
fi
if ! check_kept_words; then
  echo 'the check of kept words is broken' >&2
  exit 1
fi
if ! check_errors; then
  echo 'the check of errors is broken' >&2
  exit 1
fi

{ echo order && echo texts && echo numbers && echo options && echo errors && echo literals && echo lists && echo hosts && seq "$first" $((first + groups - 1)); } | xargs -P "${JOBS:-8}" -I{} bash -c 'check_group {}'
rm -r "$work"
