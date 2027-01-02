#!/usr/bin/env bash
# Runs random programs and the fixed cases in tests/order, tests/texts, tests/numbers,
# tests/options, tests/errors, tests/literals, tests/lists, tests/hosts, tests/builds,
# tests/structs, tests/enums, tests/matches, tests/textlists, tests/maps and tests/places through
# the JIT, the official compiler and the Lean interpreter. The official compiler sees the functions
# of the host as part of the program and writes a trace of every call to them, which has to match
# the requests and answers in the certificate, and of the fields if the entry function fails. Every
# invocation gets its own directory below the work directory and keeps it after a failure.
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

# Prints the file and line where an official trap with the diagnostics `$1` happened, `library` if
# that is a function of `std`, or nothing for any other place.
trap_line() {
  sed -nE 's/^blood trap: [^ ]+ in std[.:][^ ]+ at [^ ]+(: .*)?$/library/p; s/^blood trap: [^ ]+ in [^ ]+ at (\.\/)?((cases|host)\.blood:[0-9]+)(:.*)?$/\2/p' "$1"
}
export -f trap_line

# Prints the line of the place in the error output `$1` of the JIT and removes the place from it.
take_line() {
  sed -nE 's/^trap: [a-z_]+ at (.*\/)?((cases|host)\.blood:[0-9]+):[0-9]+$/\2/p' "$1"
  sed -i -E 's/^(trap: [a-z_]+) at .+:[0-9]+:[0-9]+$/\1/' "$1"
}
export -f take_line

# Whether the JIT stopped in the line `$3` if the official program ended with the status `$1` and a
# trap in `$2`. Inside of `std` the JIT names some line of the source, the one of the call.
same_line() {
  if [ "$1" != 101 ]; then
    [ -z "$2$3" ]
  elif [ "$2" = library ]; then
    [ -n "$3" ]
  else
    [ -n "$2" ] && [ "$2" = "$3" ]
  fi
}
export -f same_line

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
# that functions of the host file `$1` list and the structs of the program `$2`, whose enums
# have numbers as well.
error_names() {
  { printf 'std.NotFound\nstd.Malformed\nstd.Overflow\n' && sed -nE 's/^(pub )?fn .* fails \{ *([^}]*[^ }]) *\}.*/\2/p' "$1" | sed 's/, */\n/g' && sed -nE 's/^(struct|enum) ([A-Za-z0-9_]+) .*/\2/p' "$2"; } | awk '!seen[$0]++'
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
    if (/^struct [A-Za-z0-9_]+ \{ [A-Za-z0-9_].*\}$/) {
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
    printf "\n    let _ = dbg(\"answer %s\")\n", result == "" ? "0" : result == "[u8]" || result == "str" ? "${shown(traced)}" : "$traced"
    if (fallible && result != "") printf "    let _ = dbg(\"take 0\")\n"
    printf result == "" ? "}\n" : "    traced\n}\n"
  }' "$1" "$1"
}
export -f trace_host

# Prints for each entry function of the program `$1` that can fail one more, which writes the
# fields of its error into the trace. The host file `$2` declares structs as well.
trace_ends() {
  awk 'BEGIN { fields["std.Malformed"] = "at" }
  /^struct [A-Za-z0-9_]+ \{ [A-Za-z0-9_].*\}$/ {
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

# Reads the head of a function in the line `text` for awk, whose first file has the fields of the
# structs. `wraps` tells whether the function hands over a word besides its result. `flatten`
# lists the words of a value of the type `type` as the official program shows them. A `mut` list
# is always the same word, so no function gives it back.
read_heads='
  function read_struct() {
    name = $1
    sub(/^[^ ]+ ?/, "")
    if (sub(/^\| /, "")) variants[name] = $0
    else fields[name] = $0
  }
  function split_variants(list, parts,   i, c, depth, count) {
    count = 1
    parts[1] = ""
    for (i = 1; i <= length(list); i++) {
      c = substr(list, i, 1)
      if (c == "(" || c == "{") depth++
      if (c == ")" || c == "}") depth--
      if (c == "," && depth == 0) {
        parts[++count] = ""
        i++
      } else parts[count] = parts[count] c
    }
    return count
  }
  function variant_fields(text,   types, count, i, list) {
    if (text ~ /\{/) {
      sub(/^[^{]*\{ */, "", text)
      sub(/ *\}$/, "", text)
      return text
    }
    if (!sub(/^[^(]*\(/, "", text)) return ""
    sub(/\)$/, "", text)
    count = split(text, types, ", *")
    for (i = 1; i <= count; i++) list = list (i > 1 ? ", " : "") "part_" i - 1 ": " types[i]
    return list
  }
  function width(type,   names, parts, count, i, j, sum, most) {
    if (type ~ /^Option</) return 2
    if (type in widths) return widths[type]
    if (type in variants) {
      most = 1
      count = split_variants(variants[type], parts)
      for (i = 1; i <= count; i++) {
        sum = 1
        for (j = split(variant_fields(parts[i]), names, ", *"); j > 0; j--) sum += width(field_type(names[j]))
        if (sum > most) most = sum
      }
      return widths[type] = most
    }
    if (!(type in fields) || fields[type] == "") return 1
    for (j = split(fields[type], names, ", *"); j > 0; j--) sum += width(field_type(names[j]))
    return widths[type] = sum
  }
  function flatten(type, value, from,   names, count, i) {
    if (type in variants) {
      count = width(type)
      for (i = 0; i < count; i++) words[from + i] = "${word_" type "(" value ", " i ")}"
      return from + count
    }
    if (type ~ /^Option</) {
      words[from] = "${" value " is .Some(_)}"
      words[from + 1] = "${" value " ?? " (type ~ /<bool>$/ ? "false" : "0") "}"
      return from + 2
    }
    if (type == "str" || type == "[u8]") words[from] = "${shown(" value ")}"
    else if (type ~ /^Vec</) words[from] = "l$elements"
    else if (type == "MapWords") words[from] = "m$elements"
    else if (!(type in fields)) words[from] = "${" value "}"
    else if (fields[type] == "") words[from] = "0"
    else {
      count = split(fields[type], names, ", *")
      for (i = 1; i <= count; i++) from = flatten(field_type(names[i]), value "." field_name(names[i]), from)
      return from
    }
    return from + 1
  }
  function field_name(field) { sub(/:.*/, "", field); return field }
  function field_type(field) { sub(/^[^:]*: */, "", field); sub(/ *=.*/, "", field); return field }
  function wraps(text,   i, count) {
    if (text !~ /^(pub |priv )?fn [A-Za-z0-9_.]+\(/) return 0
    head = text
    sub(/^(pub |priv )?fn /, "", head)
    errors = ""
    if (match(head, / fails \{[^}]*\}/)) {
      errors = substr(head, RSTART + 8, RLENGTH - 9)
      gsub(/ /, "", errors)
      head = substr(head, 1, RSTART + RLENGTH - 1)
    } else sub(/ *\{.*/, "", head)
    name = list = result = head
    sub(/\(.*/, "", name)
    sub(/^[^(]*\(/, "", list)
    sub(/\).*/, "", list)
    sub(/ fails .*/, "", result)
    if (!sub(/^.*\) -> /, "", result)) result = ""
    changed = 0
    count = split(list, parameters, ", *")
    for (i = 1; i <= count; i++) if (parameters[i] ~ /^mut / && field_type(parameters[i]) !~ /^(Vec<|MapWords$)/) changes[++changed] = substr(parameters[i], 5)
    return changed || result ~ /^Option</ || result in fields || result in variants || errors != "" && result != ""
  }
  function untraced(full) { return full ~ /\./ ? substr(full, 1, index(full, ".")) "untraced_" substr(full, index(full, ".") + 1) : "untraced_" full }
'
export read_heads

# Prints the `texts` of all strings of a program without the code in their holes, or the `code`
# without these texts and without comments. The stack `ends` has the end of each open string and,
# for a hole, the number of open braces around it.
parts_of() {
  LC_ALL=C awk -v part="$2" '
    function write(kind, text) { if (kind == part) printf "%s", text }
    { source = source $0 "\n" }
    END {
      size = length(source)
      for (i = 1; i <= size; i++) {
        c = substr(source, i, 1)
        if (depth > 0 && ends[depth] != "") {
          if (substr(source, i, length(ends[depth])) == ends[depth]) {
            i += length(ends[depth]) - 1
            depth--
            write("texts", "\n")
            write("code", "\"")
          } else if (!raw && (c == "\\" || substr(source, i, 2) == "$$")) {
            write("texts", " ")
            i++
          } else if (!raw && substr(source, i, 2) == "${") {
            write("texts", " ")
            write("code", " ")
            i++
            ends[++depth] = ""
            braces[depth] = 0
          } else write("texts", c)
        } else if (substr(source, i, 2) == "//") {
          i += index(substr(source, i), "\n") - 1
          write("code", "//\n")
        } else if (c == "\47") {
          i += substr(source, i + 1, 1) == "\\" ? 3 : 2
          i += index(substr(source, i), "\47") - 1
          write("code", "0")
        } else if (c == "\"") {
          raw = 0
          hashes = i - 1
          while (substr(source, hashes, 1) == "#") hashes--
          if (substr(source, hashes, 1) == "r" && substr(source, hashes - 1, 1) !~ /[A-Za-z0-9_]/) raw = 1
          quotes = !raw && substr(source, i, 3) == "\"\"\"" ? "\"\"\"" : "\""
          ends[++depth] = quotes (raw ? substr(source, hashes + 1, i - 1 - hashes) : "")
          i += length(quotes) - 1
          write("code", "\"")
        } else if (c == "}" && depth > 0 && braces[depth] == 0) {
          depth--
          raw = 0
        } else {
          if (c == "{") braces[depth]++
          if (c == "}") braces[depth]--
          write("code", c)
        }
      }
    }' "$1"
}
export -f parts_of

# Prints a version of the program `$1`, whose host file is `$2`, for the official compiler that
# traces each word which a function hands over besides its result: the other words of an `Option`,
# whose content is 0 for `.None`, of a struct or of an enum, the result of a function that can fail, the
# fields of an error where it arises and the last values of the `mut` parameters. Those are in the
# last registers, and a function gives them away on every way out. `also` in the trace marks the
# first of them behind a result, which has to follow it at once, and `raised` stands between them
# and the fields of an error that arises in the same function. The searches of
# the library belong to these functions, but only with a named text in front of them, and so do
# `to_str` and, with a named list, `get` and `pop`. The trace shows a list with its elements. A
# `fail` with fields needs all of them in its line and no other braces, and a struct needs a line
# of its own. The trace has the register of each word and also tells which ones the caller takes:
# all words of a result and of the `mut` parameters, and those fields of an error that an arm
# names. Such an arm gets another one with the same pattern in front of it, whose condition
# writes the trace and is false. The traced functions use a few names that no parameter can have.
# All of this reads one form of the source, so any other spacing is refused.
trace_words() {
  local errors own= all left type='[][A-Za-z0-9_<>.]+' param field name='([A-Za-z0-9_]+(: [A-Za-z0-9_]+)?|\.\.)' variant
  param="(mut )?[A-Za-z0-9_]+: $type"
  field="[A-Za-z0-9_]+: $type( = [^, (){}]([^,(){}]*[^, (){}])?)?"
  variant="[A-Za-z0-9_]+(\\($type(, $type)*\\)| \\{ $field(, $field)* \\})?"
  if { parts_of "$1" code && parts_of "$2" code; } | LC_ALL=C grep '[[:cntrl:]]' >&2; then
    echo 'only spaces can separate words, no tabs' >&2
    return 1
  fi
  if cat "$1" "$2" | grep -E '^[^"/]*\b(struct|enum)\b' | grep -vE "^(struct [A-Za-z0-9_]+ \\{( $field(, $field)*)? \\}|enum [A-Za-z0-9_]+ \\{ $variant(, $variant)* \\})\$" >&2; then
    echo 'a struct or an enum needs a line of its own without other spaces' >&2
    return 1
  fi
  if parts_of "$1" code | grep -E '\bfn\b' | grep -vE "^(pub |priv )?fn [A-Za-z0-9_.]+\\(($param(, $param)*)?\\)( -> $type)?( fails \\{ [A-Za-z0-9_.]+(, [A-Za-z0-9_.]+)* \\})? \\{( .*[^ ])?\$" >&2; then
    echo 'the head of this function has another form than the others' >&2
    return 1
  fi
  if grep -E '\bfail( *$|  | ?[^A-Za-z0-9_ ])|\bfail [A-Za-z0-9_.]+([^A-Za-z0-9_. ]|  |$)' "$1" >&2; then
    echo 'the name of an error needs one space on each side' >&2
    return 1
  fi
  if grep -E '(^ *|[^ ])=>|  =>|=>([^ ]|  |$)|(^|\})[^{}]*\} =>|\} *if .*=>|\bif [^{}]*=>' "$1" >&2 || grep -oE '[^ ,{]* *\{[^{}]*\} =>' "$1" | grep -vE "^((std|[A-Z][A-Za-z0-9_]*)?\\.)?[A-Z][A-Za-z0-9_]* \\{( *| $name(, $name)* )\\} =>\$" >&2; then
    echo 'the pattern of this arm has another form than the others' >&2
    return 1
  fi
  if parts_of "$1" texts | grep -E '\bfail |^(struct|enum) |^(pub |priv )?fn |=>|\.(rfind|rfind_byte|get|lookup|get_cloned|remove|pop)\(|to_str\(|from_utf8_slice\(|parse_u64\(' >&2; then
    echo 'the text of this string looks like code that the trace would change' >&2
    return 1
  fi
  if grep -E '^(enum |(pub |priv )?fn [^(]*\()(.*[ (])?(traced|shown|elements|(error|part|word)_[A-Za-z0-9_]*)[:(]' "$1" >&2; then
    echo 'the names traced, shown, elements and those with error_, part_ or word_ in front are taken' >&2
    return 1
  fi
  if grep -E '(^|[^A-Za-z0-9_])\.(rfind|get\(|lookup\(|get_cloned\(|remove\(|pop\(|to_str\()|std\.bytes\.rfind' "$1" >&2 || parts_of "$1" code | sed 's/\bstd\.bytes\.to_str(//g' | grep -E '[^.]\. |(^| )\.(num|bytes|text|rfind|rfind_byte|get|lookup|get_cloned|remove|pop|to_str|from_utf8_slice|parse_u64)\b|\bstd( |$)|\.(rfind|rfind_byte|get|lookup|get_cloned|remove|pop|to_str|from_utf8_slice|parse_u64)( +\(|$)|\.to_str\(([^)]|$)' >&2; then
    echo 'a search from the end, get, lookup, get_cloned, remove, pop and to_str need a name in front of them and no spaces' >&2
    return 1
  fi
  if cat "$1" "$2" | sed -E 's/^(pub |priv )?fn [^(]*\([^)]*\)( -> [^ ]+)?( fails \{[^}]*\})?//' | grep 'fails *{' >&2; then
    echo 'only the head of a function can have fails with a brace, no text or comment' >&2
    return 1
  fi
  if grep 'fail traced_' "$1" >&2; then
    echo 'only the trace can write fail traced_' >&2
    return 1
  fi
  if parts_of "$1" code | grep -E '\bfn [A-Za-z0-9_]+\.(rfind|rfind_byte|get|lookup|get_cloned|remove|pop|to_str)\(' >&2; then
    echo 'the trace would take this method for one of the library' >&2
    return 1
  fi
  sed -nE 's/^struct ([A-Za-z0-9_]+) \{ *(.*[^ ])? *\}$/\1 \2/p; s/^enum ([A-Za-z0-9_]+) \{ (.*) \}$/\1 | \2/p' "$1" "$2" >"$1.structs" || return 1
  errors=$(awk "$read_heads"'{ read_struct() } END { for (name in fields) if (fields[name] != "" && (fields[name] ", ") ~ /^([A-Za-z0-9_]+: (u64|u8|bool)( = [^,]+)?, *)+$/) print name }' "$1.structs" | sort | paste -sd '|')
  if [ -n "$errors" ]; then own="; s/\bfail ($errors) (\{[^{}]*\})/fail traced_\1(\1 \2)/g"; fi
  sed -E "s/\b([A-Za-z0-9_]+)\.(rfind(_byte)?)\(/traced_\2(\1, /g; s/\bstd\.num\.parse_u64\(/traced_parse_u64(/g
    s/\bstd\.(text\.from_utf8_slice|bytes\.to_str)\(/traced_to_str(/g; s/\b([A-Za-z0-9_]+)\.to_str\(\)/traced_to_str(\1)/g
    s/\b(map[A-Za-z0-9_]*)\.get\(/traced_find(\1, /g; s/\b([A-Za-z0-9_]+)\.(lookup|get_cloned)\(/traced_lookup(\1, /g
    s/\b([A-Za-z0-9_]+)\.remove\(/traced_remove(mut \1, /g; s/\b([A-Za-z0-9_]+)\.get\(/traced_get(\1, /g; s/\b([A-Za-z0-9_]+)\.pop\(/traced_pop(mut \1/g
    s/\bfail std\.Malformed (\{[^{}]*\})/fail traced_std_Malformed(std.Malformed \1)/g$own" "$1" >"$1.traced" || return 1
  all=$(sed -nE 's/^([^ ]+) *$/\1/p' "$1.structs" | paste -sd '|')
  left=$(parts_of "$1.traced" code | grep -oE '\bfail\b.*' | sed 's/\bfail /\n&/g' | grep -E '\bfail\b' | grep -vE "^fail (traced_[A-Za-z0-9_]+\(|(${all:+$all|}std\.(NotFound|Overflow)) \{ *\})" || true)
  if [ -n "$left" ]; then
    echo "these errors cannot be traced: $left" >&2
    return 1
  fi
  awk "$read_heads"'FILENAME == ARGV[1] {
      read_struct()
      if (name == "Malformed") delete register[name, "at"]
      if (name in variants) next
      count = split($0, names, ", *")
      for (i = 1; i <= count; i++) register[name, field_name(names[i])] = i - 1
      next
    }
    BEGIN { register["std.Malformed", "at"] = register["Malformed", "at"] = 0 }
    {
      rest = $0
      if (rest ~ /^(pub |priv )?fn /) raises = 0
      if (wraps(rest)) {
        raises = changed && errors != ""
        match(rest, /fn [A-Za-z0-9_.]+/)
        rest = substr(rest, 1, RSTART + 2) untraced(name) substr(rest, RSTART + RLENGTH)
      }
      if (raises) gsub(/fail traced_/, "fail raised_", rest)
      line = ""
      while (match(rest, /[A-Z][A-Za-z0-9_]* \{ [^{}]* \} =>/)) {
        pattern = substr(rest, RSTART, RLENGTH - 3)
        before = substr(rest, 1, RSTART - 1)
        prefix = before ~ /std\.$/ ? "std." : ""
        name = list = pattern
        sub(/ .*/, "", name)
        name = prefix name
        sub(/^[^{]*\{ /, "", list)
        sub(/ \}$/, "", list)
        condition = ""
        is_error = prefix != "" || before !~ /\.$/
        count = split(list, names, ", *")
        for (i = 1; i <= count; i++) {
          bound = names[i]
          sub(/:.*/, "", names[i])
          if (is_error && bound !~ /: _$/ && (name, names[i]) in register) condition = condition (condition == "" ? "" : " || ") "took(" register[name, names[i]] ")"
        }
        line = line before pattern (condition == "" ? " =>" : " if " condition " => return untaken(), " prefix pattern " =>")
        rest = substr(rest, RSTART + RLENGTH)
      }
      print line rest
    }' "$1.structs" "$1.traced"
  cat <<'END'

fn traced_find(m: MapWords, key: str) -> u64 fails { std.NotFound } {
    let traced = m.get_cloned(key) ?? fail std.NotFound {}
    let _ = dbg("kept 0 $traced")
    let _ = took(0)
    traced
}
fn traced_lookup(m: MapWords, key: str) -> Option<u64> {
    let traced = m.get_cloned(key)
    let _ = dbg("kept 0 ${traced ?? 0}")
    let _ = took(0)
    traced
}
fn traced_remove(mut m: MapWords, key: str) -> Option<u64> {
    let traced = m.remove(key)
    let _ = dbg("kept 0 ${traced ?? 0}")
    let _ = took(0)
    traced
}

fn untaken<T>() -> T { untaken<T>() }

fn took(register: u64) -> bool {
    let _ = dbg("take $register")
    false
}

trait Traced { fn traced_word(traced: Self) -> str }
impl Traced for u64 { fn traced_word(traced: u64) -> str { "$traced" } }
impl Traced for u8 { fn traced_word(traced: u8) -> str { "$traced" } }
impl Traced for bool { fn traced_word(traced: bool) -> str { "$traced" } }
impl Traced for str { fn traced_word(traced: str) -> str { shown(traced) } }

fn traced_get<T: Clone + Traced>(v: Vec<T>, i: u64) -> T fails { std.NotFound } {
    let traced = v.get_cloned(i) ?? fail std.NotFound {}
    let _ = dbg("kept 0 ${traced.traced_word()}")
    let _ = took(0)
    traced
}
fn traced_pop<T: Traced>(mut v: Vec<T>) -> T fails { std.NotFound } {
    let traced = v.pop()?
    let _ = dbg("kept 0 ${traced.traced_word()}")
    let _ = took(0)
    traced
}
fn untraced_traced_rfind(d: [u8], needle: [u8]) -> Option<u64> { d.rfind(needle) }
fn untraced_traced_rfind_byte(d: [u8], c: u8) -> Option<u64> { d.rfind_byte(c) }
fn untraced_traced_parse_u64(s: str) -> u64 fails { std.Malformed, std.Overflow } {
    std.num.parse_u64(s) catch { std.Malformed { at } => fail traced_std_Malformed(std.Malformed { at }), _ => ? }
}
fn untraced_traced_to_str(d: [u8]) -> str fails { std.Malformed } {
    std.bytes.to_str(d) catch { std.Malformed { at } => fail traced_std_Malformed(std.Malformed { at }) }
}
fn traced_std_Malformed(move e: std.Malformed) -> std.Malformed {
    let _ = dbg("kept 0 ${e.at}")
    e
}
fn raised_std_Malformed(move e: std.Malformed) -> std.Malformed {
    let traced = traced_std_Malformed(move e)
    let _ = dbg("raised")
    traced
}
END
  if [ -n "$errors" ]; then grep -E "^($errors) " "$1.structs"; fi | awk '{
      name = $1
      sub(/^[^ ]+ /, "")
      printf "\nfn traced_%s(move e: %s) -> %s {\n", name, name, name
      count = split($0, fields, ", *")
      for (i = 1; i <= count; i++) {
        sub(/:.*/, "", fields[i])
        printf "    let _ = dbg(\"%s %d ${e.%s}\")\n", i == 16 ? "also" : "kept", i - 1, fields[i]
      }
      printf "    e\n}\n"
      printf "fn raised_%s(move e: %s) -> %s {\n    let traced = traced_%s(move e)\n    let _ = dbg(\"raised\")\n    traced\n}\n", name, name, name, name
    }'
  { cat "$1" && printf 'fn traced_rfind(d: [u8], needle: [u8]) -> Option<u64> {\nfn traced_rfind_byte(d: [u8], c: u8) -> Option<u64> {\nfn traced_parse_u64(s: str) -> u64 fails { std.Malformed, std.Overflow } {\nfn traced_to_str(d: [u8]) -> str fails { std.Malformed } {\n'; } |
    awk "$read_heads"'
      function kept(register, word, start) { printf "    let _ = dbg(\"%s %d %s\")\n", start == "" ? "kept" : start, register, word }
      function give_changes(start,   i, j, count, last) {
        last = 16
        for (i = 1; i <= changed; i++) {
          count = flatten(field_type(changes[i]), field_name(changes[i]), 0)
          for (j = 0; j < count; j++) {
            last--
            kept(last, words[j], last == 15 ? start : "")
          }
        }
        for (i = 15; i >= last; i--) printf "    let _ = took(%d)\n", i
      }
      function write_words(type,   names, parts, count, i, j, from, pattern, list) {
        printf "\nfn word_%s(traced: %s, shown_word: u64) -> str {\n    let elements: Vec<str> = match traced {\n", type, type
        count = split_variants(variants[type], parts)
        for (i = 1; i <= count; i++) {
          pattern = ""
          list = "\"" i - 1 "\""
          from = 0
          total = split(variant_fields(parts[i]), names, ", *")
          for (j = 1; j <= total; j++) {
            pattern = pattern (j > 1 ? ", " : "") field_name(names[j])
            from = flatten(field_type(names[j]), field_name(names[j]), from)
          }
          for (j = 0; j < from; j++) list = list ", \"" words[j] "\""
          if (total > 0) pattern = parts[i] ~ /\{/ ? " { " pattern " }" : "(" pattern ")"
          sub(/[ ({].*/, "", parts[i])
          printf "        .%s%s => [%s]\n", parts[i], pattern, list
        }
        printf "    }\n    if shown_word < elements.len() { elements[shown_word].clone() } else { \"0\" }\n}\n"
      }
      FILENAME == ARGV[1] {
        read_struct()
        if (name in variants) listed_enums[++enums] = name
        next
      }
      FNR == 1 { for (at = 1; at <= enums; at++) write_words(listed_enums[at]) }
      wraps($0) {
        arguments = list
        gsub(/: [^,]*/, "", arguments)
        printf "\nfn %s {\n    %s%s(%s)", head, result == "" ? "" : "let traced = ", untraced(name), arguments
        if (errors != "" && changed) {
          printf " catch {\n"
          count = split(errors, listed, ",")
          for (i = 1; i <= count; i++) {
            pattern = listed[i] == "std.Malformed" ? "at" : fields[listed[i]]
            gsub(/:[^,]*/, "", pattern)
            gsub(/[A-Za-z0-9_]+/, "&: error_&", pattern)
            arms[i] = listed[i] " { " pattern " }"
          }
          arm_count = count
          for (arm = 1; arm <= arm_count; arm++) {
            printf "        %s => {\n", arms[arm]
            give_changes("")
            printf "        fail %s\n        }\n", arms[arm]
          }
          printf "    }\n"
        } else print errors != "" ? "?" : ""
        first = errors != "" ? 0 : 1
        count = result == "" ? 0 : flatten(result, "traced", 0)
        if (result ~ /^Vec</ && errors != "") printf "    let elements = \"\"\n    for x in traced { elements.push(\",%s\") }\n", result ~ /<bool>$/ ? "${if x { 1u64 } else { 0u64 }}" : result ~ /<str>$/ ? "${shown(x)}" : "$x"
        if (result == "MapWords" && errors != "") printf "    let elements = \"\"\n    for (key, value) in traced.entries() { elements.push(\",${shown(key)}:$value\") }\n"
        shown_count = count
        for (word = first; word < shown_count; word++) kept(word - first, words[word], word - first == 15 ? "also" : "")
        give_changes(shown_count > first ? "also" : "")
        for (word = first; word < shown_count; word++) printf "    let _ = took(%d)\n", word - first
        if (result != "") print "    traced"
        print "}"
      }' "$1.structs" -
}
export -f trace_words

# Reads a trace and replaces `raised` by an `also` in the next line, where the same function gives
# away its first `mut` parameter behind the fields of an error.
join_raised() {
  awk '$0 == "raised" && !raised { raised = 1; next }
    raised { if (!sub(/^kept 15 /, "also 15 ")) exit 1 }
    { raised = 0; print }
    END { if (raised) exit 1 }'
}
export -f join_raised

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
# message if they do not exist. The context `$2`, the answers of the host with the texts that the
# program built `$3` and the strings of the program `$4` have the same form without the `x`. Behind
# `$3` follow a slash and the first and the last position of each answer and each built text,
# because a text cannot go beyond the one that it starts in.
certified_text() {
  local address=$((($1 >> 32) & 4294967295)) length=$(($1 & 4294967295)) bytes places span fits=
  if ((address < 2147483648)); then
    bytes=${2#-}
  elif ((address < 4293918720)); then
    address=$((address - 2147483648))
    IFS=/ read -r bytes places <<<"$3"
    for span in $places; do
      if ((address >= ${span%:*} && address + length <= ${span#*:})); then fits=1; fi
    done
    if [ "$length" != 0 ] && [ -z "$fits" ]; then length=$((${#bytes} + 1)); fi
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

# Replays the request of the kind `$1` for a text that starts with the one of the word `$2`. Behind
# it follow the text of the word `$3` for the kind 0, the digits of the number `$3` for 1 and the
# byte `$3` for 2. The context `$4` and the strings `$5` are those of `certified_text`. Sets the
# variable `built` of its caller to the expected answer and `request` to the request with its
# texts. The lists `starts`, `sizes` and `rooms` there describe the places with texts that a
# program built or the host answered, which have no room, `spans` has what `certified_text` needs
# of them, and `answers` has a dot for each digit of a byte in them that is still free. A text at the end of such a place grows there if
# there is enough room. Every other one gets a new place behind all earlier texts.
build_text() {
  local address=$((($2 >> 32) & 4294967295)) length=$(($2 & 4294967295)) first more added total room gap at=-1 i from
  first=$(certified_text "$2" "$4" "$answers/${spans[*]}" "$5")
  case $1 in
  0)
    more=$(certified_text "$3" "$4" "$answers/${spans[*]}" "$5")
    request="join $first $more"
    ;;
  1)
    more=x$(sed 's/./3&/g' <<<"$3")
    request="number $first $3"
    ;;
  *)
    more=x$(printf '%02x' "$3")
    request="byte $first $3"
    if [[ ! $3 =~ ^[0-9]{1,3}$ ]] || [ "$3" -gt 127 ]; then echo "a built text gets the byte $3, which is not ASCII"; fi
    ;;
  esac
  built=none
  if [[ ! $first$more =~ ^x[0-9a-f]*x[0-9a-f]*$ ]]; then
    echo "a text is built from bytes that do not exist"
    return
  fi
  added=$(((${#more} - 1) / 2))
  total=$((length + added))
  if [ "$1" = 0 ] && [ "$length" = 0 ]; then built=$3 && return; fi
  if [ "$added" = 0 ]; then built=$2 && return; fi
  for ((i = 0; length > 0 && i < ${#starts[@]}; i++)); do
    if ((address >= starts[i] && address < starts[i] + rooms[i])); then at=$i; fi
  done
  if ((at >= 0 && address + length == starts[at] + sizes[at] && sizes[at] + added <= rooms[at])); then
    from=$((2 * (address + length - 2147483648)))
    answers=${answers:0:from}${more#x}${answers:from+2*added}
    sizes[at]=$((sizes[at] + added))
    spans[at]=$((starts[at] - 2147483648)):$((starts[at] - 2147483648 + sizes[at]))
  else
    room=$((at < 0 ? total + 32 : 2 * total + 32))
    address=$((2147483648 + ${#answers} / 2))
    starts+=("$address")
    sizes+=("$total")
    rooms+=("$room")
    spans+=("$((${#answers} / 2)):$((${#answers} / 2 + total))")
    gap=$(printf '%*s' $((2 * (room - total))) '' | tr ' ' .)
    answers+=${first#x}${more#x}$gap
  fi
  built=$(printf '%u' $((address << 32 | total)))
}
export -f build_text

# Adds the bytes `$1` of a host answer, `x` and hexadecimal digits, to the lists of its caller.
keep_answer() {
  starts+=($((2147483648 + ${#answers} / 2)))
  sizes+=($(((${#1} - 1) / 2)))
  rooms+=(0)
  spans+=("$((${#answers} / 2)):$(((${#answers} + ${#1} - 1) / 2))")
  answers+=${1#x}
}
export -f keep_answer

# Prints the calls in the certificate `$1` without the requests for lists, which follow from the
# number `$2` + 3 on. It replays them with lists of its own and names each request that no list
# allows and each answer that is not the one of the replay. Lists can only be released down to a
# count that a request for the number of lists had as its answer. An assignment only takes a newer
# list, which nothing uses afterwards. An element needs a request for the length since the last
# change of its list. For every word that a function gives away with the request `$2` + 1 the file
# `$1.lists` gets the elements of the list with this number, in case that the word is one that
# still has its elements. The replay takes the elements from the requests themselves, and no
# official trace shows them. So a missing request or a wrong element goes unnoticed in a run where
# no result, trap, host call or word between functions depends on it. Behind it follow those of the
# next list, which has the values if the word is the number of a map. The request for the index of
# a text stays in the output. It gets the elements of the list instead of the number, because
# `certified_calls` knows their bytes. `$1.requests` gets the names and arguments of all requests,
# and fixed cases with a file `requests.txt` compare them with expected ones, which cover each
# request and each operator. For maps, whose `requests.txt` has the steps for texts, these are in
# `operations.txt`, where a text is its position and length in one word, and `totals.txt` has the
# numbers of all requests and steps and a digest of all requests for every run.
certified_lists() {
  : >"$1.lists" && : >"$1.requests" || return 1
  awk -v first="$(($2 + 3))" -v shown="$1.lists" -v named="$1.requests" '
    function wrong(text) { print "the request for lists \"" request "\" " text }
    function elements(list,   i, text) {
      text = "l"
      for (i = 0; i < size[list]; i++) text = text "," items[list, i]
      return text
    }
    function exists(list) {
      if (list !~ /^[0-9]+$/ || list + 0 >= count) wrong("needs a list that does not exist")
      else if (list in taken) wrong("needs a list whose elements an assignment has taken")
      else return 1
      return 0
    }
    BEGIN { count = marks = 0; split("0 2 2 1 3 2 0 1 2", counts, " "); split("new push read length write shrink count release move", names, " ") }
    /^ask / && pending { wrong("has no answer") }
    /^ask / && $3 == first + 12 {
      request = $0
      pending = 0
      if (NF != 5) wrong("has " NF " fields")
      else if (exists($4)) {
        print "ask", $2, $3, $5, elements($4)
        print "find " $4 " " $5 >named
      }
      next
    }
    /^ask / && $3 >= first && ($3 < first + 9 || $3 > first + 11) {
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
      list = values = "none"
      if ($5 ~ /^[0-9]+$/ && $5 + 0 < count && !($5 in taken)) {
        list = elements($5)
        if ($5 + 1 < count && !(($5 + 1) in taken) && size[$5 + 1] == size[$5]) values = elements($5 + 1)
      }
      print list, values >shown
    }
    /^ask / || /^answer / { print }
    END { if (pending) wrong("has no answer") }' "$1"
}
export -f certified_lists

# Sets `known[$1]` of its caller to what `certified_text` prints for the word `$1`. The bytes of a
# text never change.
know_text() { if [ -z "${known[$1]:-}" ]; then known[$1]=$(certified_text "$1" "$2" "$answers/${spans[*]}" "$3"); fi; }
export -f know_text

# Replays the request for the index of the text with the word `$1` among the elements `$2`. Sets
# `built` and `request` of its caller like `build_text`.
find_text() {
  local text i=0
  know_text "$1" "$3" "$4"
  request="find ${known[$1]} in"
  built=18446744073709551615
  for text in ${2//,/ }; do
    if [ "$text" = l ]; then continue; fi
    know_text "$text" "$3" "$4"
    request+=" ${known[$text]}"
    if [ "${known[$text]}" = "${known[$1]}" ] && [ "$built" = 18446744073709551615 ]; then built=$i; fi
    i=$((i + 1))
  done
  if [[ $request == *outside* ]]; then
    echo 'a search looks at a text that does not exist'
    built=none
  fi
}
export -f find_text

# Prints the word for the last answer of the host. `$1` is `x` and its bytes as hexadecimal
# digits, and `$2` has those of all answers up to this one.
certified_answer() { printf '%u' $(((2147483648 + (${#2} - ${#1} + 1) / 2) << 32 | (${#1} - 1) / 2)); }
export -f certified_answer

# Prints the calls of host functions in the certificate `$1`, whose host has `$2` functions, in the
# form of the trace `$3`, which tells the texts from the numbers. The context `$4` and the strings
# `$5` are those of `certified_text`. Behind the functions of the host follow one that reads a byte
# of an answer or of a text that the program built, one that gives a word away and one that takes
# it, those for lists, three that build a text and one that finds one. Their answers and their fuel
# are checked here, and `same_words` compares their registers. A call can only name bytes of
# earlier answers and texts, and a text that the host answers follows them. A function gives its
# words away one after the other from register 0 on, and its caller takes some of them directly
# afterwards. Each step costs one unit of fuel. The file `$1.events` gets the words with their
# registers, the registers taken, the positions of the bytes read and the calls of host functions
# in their order. Line for line the file `$7` has the numbers of the errors of each host function.
# One that can fail answers with zero or the number of its error, and its result or the fields of
# the error, which the trace has, are in the registers. The same list `$6` without bytes comes from
# the official program and tells here which words are texts. No official trace shows which bytes a
# program reads. So the bytes in random programs are only checked for their positions and values,
# and a needless read in one goes unnoticed. Fixed cases with a file `reads.txt` compare them with
# expected ones.
# The variable `written` of the caller gets the bytes of all answers and built texts in the form
# for `certified_text`. The file `$1.steps` gets the requests for texts, the calls of host
# functions and the words that pass between functions in one order. No official trace shows the
# texts that a program builds. So a wrong or misplaced one goes unnoticed in a random program if
# no result, host call or later text depends on more than its length. The words of a result or an
# error are in the registers from 0 up and those of the `mut` parameters from 15 down. They stay
# there until another function gives a word to register 0. The trace has `also` in front of a word
# in register 15 that another word of the same function precedes. The fixed cases in tests/builds
# and tests/maps compare the steps of some runs with expected ones.
# The file `$1.places` tells where each text is that a function gives away. The official trace only
# has its bytes. So a random program may take equal bytes from another place unnoticed, and fixed
# cases with a file `places.txt` compare the places with expected ones.
certified_calls() {
  local -A known=()
  local words traced hint word list values text answers='' read_at='' given='' taken='' last='' previous='' upwards=1 asked='' built='' request='' registers=() raised=() errors=() starts=() sizes=() rooms=() spans=() numbers=() i
  mapfile -t raised <"$7" || return 1
  if [ -n "$(tail -c 1 "$1")" ]; then echo "the last line of the certificate is incomplete"; fi
  certified_lists "$1" "$2" >"$1.checked" || return 1
  grep '^the request for lists' "$1.checked"
  sed '/^the request for lists/d' "$1.checked" >"$1.calls" || return 1
  : >"$1.events" && : >"$1.places" && : >"$1.steps" || return 1
  while read -r -a words; do
    if [ "${words[0]}" = ask ] && [ -n "$read_at" ]; then echo "no answer for byte $read_at of the answers"; fi
    if [ "${words[0]}" = ask ] && [ -n "$given$taken" ]; then echo "no answer for the kept word $given$taken"; fi
    if [ "${words[0]}" = ask ] && [ -n "$built" ]; then echo "no answer for a built text"; fi
    if [ "${words[0]}" = ask ] && ((words[2] >= $2)) && [ ${#words[@]} != $((words[2] == $2 + 1 || words[2] > $2 + 2 ? 5 : 4)) ]; then echo "a kept word or a byte has ${#words[@]} fields: ${words[*]}"; fi
    if [ "${words[0]}" = answer ] && [ ${#words[@]} != 2 ]; then echo "an answer to a kept word or another call has ${#words[@]} fields"; fi
    if [ "${words[0]}" = ask ] && ((words[2] > $2 && words[2] < $2 + 3)); then
      if [ -n "$last" ] && [ "${words[1]}" != "$((last - 1))" ] && [ "${words[2]} ${words[3]}" != "$(($2 + 1)) 0" ] && [ "${words[2]} ${words[3]}" != "$(($2 + 1)) 15" ]; then echo "something runs before the kept word ${words[3]}"; fi
      if [ "${words[2]}" = "$(($2 + 1))" ]; then
        if [ -z "$last" ] || [ "${words[1]}" != "$((last - 1))" ]; then previous=; fi
        given=${words[3]}
        if [ "$given" = 0 ] && [ "$previous $upwards" != '1 -1' ]; then
          registers=()
          upwards=1
        elif [ "$given" = 15 ] && [ "$previous $upwards" != '14 1' ]; then
          upwards=-1
        elif [ -z "$previous" ] || [ "$given" != $((previous + upwards)) ]; then
          echo "the kept word $given is out of order"
        fi
        previous=$given
        registers[given]=${words[4]:-}
        word=${words[4]:-}
        read -r -a hint <&4 || hint=()
        if [ "${hint[0]:-}" != also ]; then hint[0]=kept; elif [ -z "$last" ] || [ "${words[1]}" != "$((last - 1))" ]; then echo "something runs before the kept word $given of the same function"; fi
        read -r list values <&5 || list=none
        if [[ ${hint[2]:-} == l,x* && $list == l,* ]]; then
          word=l
          for text in ${list//,/ }; do
            if [ "$text" != l ]; then word+=,$(certified_text "$text" "$4" "$answers/${spans[*]}" "$5"); fi
          done
        elif [[ ${hint[2]:-} == m* && $list == l* && $values == l* ]]; then
          word=m
          IFS=, read -r -a numbers <<<"$values"
          i=0
          for text in ${list//,/ }; do
            if [ "$text" != l ]; then
              i=$((i + 1))
              know_text "$text" "$4" "$5"
              word+=,${known[$text]}:${numbers[i]}
            fi
          done
        elif [[ ${hint[2]:-} == l* ]]; then
          word=$list
        fi
        if [[ ${hint[2]:-} == x* ]]; then
          text_place "$word" >>"$1.places"
          word=$(certified_text "$word" "$4" "$answers/${spans[*]}" "$5")
        fi
        echo "${hint[0]} $given $word" >>"$1.events"
        echo "kept $given" >>"$1.steps"
      else
        if [ -z "$last" ]; then echo "something runs before the kept word ${words[3]} is taken"; fi
        taken=${words[3]}
        previous=
        read -r -a hint <&4 || hint=()
        echo "take $taken" | tee -a "$1.steps" >>"$1.events"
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
    if [ "${words[0]}" = ask ] && ((words[2] > $2 + 2)); then
      read_at=
      if ((words[2] == $2 + 15)); then
        find_text "${words[3]}" "${words[4]}" "$4" "$5"
      else
        build_text $((words[2] - $2 - 12)) "${words[3]}" "${words[4]:-0}" "$4" "$5"
      fi
      echo "$request" >>"$1.steps"
      continue
    fi
    if [ "${words[0]}" = answer ] && [ -n "$built" ]; then
      if [ "${words[1]}" != "$built" ]; then echo "a built text is ${words[1]} instead of $built"; fi
      built=
      continue
    fi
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
      echo call >>"$1.steps"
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
          keep_answer "${registers[0]}"
          registers=("$(certified_answer "${registers[0]}" "$answers")")
        fi
      fi
      if [ "${words[1]}" != "$word" ]; then echo "a function of the host that can fail answers ${words[1]} instead of $word"; fi
      last=$asked
      echo "${traced[*]}"
      continue
    fi
    if [ "${words[0]}" = answer ] && [[ ${traced[1]:-} == x* ]]; then
      keep_answer "${traced[1]}"
      if [ "${words[1]}" != "$(certified_answer "${traced[1]}" "$answers")" ]; then echo "an answer does not follow the earlier ones"; fi
    fi
    for i in "${!words[@]}"; do
      if [[ ${traced[i]:-} == x* ]]; then words[i]=$(certified_text "${words[i]}" "$4" "$answers/${spans[*]}" "$5"); fi
    done
    echo "${words[*]}"
  done <"$1.calls" 3<"$3" 4<"$6" 5<"$1.lists"
  if [ -n "$read_at" ]; then echo "no answer for byte $read_at of the answers"; fi
  if [ -n "$given$taken" ]; then echo "no answer for the kept word $given$taken"; fi
  if [ -n "$built" ]; then echo "no answer for a built text"; fi
  written=$answers/${spans[*]}
}
export -f certified_calls

# Tells whether the official trace `$1` has the same calls, the same words in the same registers
# and the same registers taken as the events `$2` of a certificate.
same_words() { sed '/^byte /d' "$2" | cmp -s "$1" -; }
export -f same_words

# The trace of the JIT shows at most 65,536 bytes of a text and the number of the others.
cut_text='function cut(text) { return text ~ /^x/ && length(text) > 131073 ? substr(text, 1, 131073) "+" (length(text) - 131073) / 2 : text }'
export cut_text

# Prints the calls in the trace `$2` of the JIT with the whole texts of the official ones `$1`. A
# text stays cut if the official one starts with other bytes or has another length. The JIT does
# not show the bytes that it cut off, so only programs that read them prove that they are right.
# In the fixed cases `passes_long_texts` does.
whole_calls() {
  awk "$cut_text"'
    FILENAME == ARGV[1] { official[FNR] = $0; next }
    /^(ask|answer) / {
      split(official[++count], whole, " ")
      skipped = $1 == "ask" ? 1 : 0
      for (i = 2; i <= NF; i++) if ($i ~ /^x.*\+/ && cut(whole[i - skipped]) == $i) $i = whole[i - skipped]
      print
    }' "$1" "$2"
}
export -f whole_calls

# Prints the calls `$1` as the trace of the JIT shows them.
shown_calls() { awk "$cut_text"'{ for (i = 2; i <= NF; i++) if (cut($i) != $i) $i = cut($i); print }' "$1"; }
export -f shown_calls

# Tells whether the kept texts are at the places `$1`, separated by commas, in the list `$2`.
same_places() { [ "$1" = "$(paste -sd , "$2")" ]; }
export -f same_places

# Tells whether the requests for lists or the steps `$1`, separated by commas, are those in the list `$2`.
same_requests() { [ "$1" = "$(paste -sd , "$2" | sed 's/,/, /g')" ]; }
export -f same_requests

# Prints how many lines of each kind a list of requests or steps has.
kinds() { cut -d ' ' -f 1 "$1" | sort | uniq -c | awk '{ printf "%s%s %s", (NR == 1 ? "" : ", "), $1, $2 }'; }
# Prints the numbers of the requests for lists and of the steps of the certificate `$1` and a digest of
# all its requests and answers in their order, without the fuel, and of the bytes in the steps.
totals() { printf '%s; %s; %s\n' "$(kinds "$1.requests")" "$(kinds "$1.steps")" "$({ sed -nE 's/^ask [0-9]+ /ask /; /^(ask|answer)( |$)/p' "$1"; cat "$1.steps"; } | sha256sum | cut -c 1-16)"; }
# Tells whether the file `$1` has one line for each run in the list `$2`.
totals_complete() { [ -e "$1" ] && sed 's/: .*//' "$1" | sort | cmp -s - <(sort "$2"); }
export -f kinds totals totals_complete

# Tells whether the file `$2` has `$1` lines and the list `$3` the run of each of them once.
requested_once() { [ "$(grep -c '' "$2")" = "$1" ] && [ "$(sort -u "$3" | wc -l)" = "$1" ] && sed 's/: .*//' "$2" | sort | cmp -s - <(sort "$3"); }
export -f requested_once

check_group() {
  set +e -uo pipefail
  local certified context names places lists wanted recorded ending argument functions plain fallible expected=40 listed=0 changing=0 kept=requests seed=$1 dir=$work/$1 run=0 requests=0 mismatches=0 traps=0 failures=0 certificates=()
  mkdir -p "$dir"
  if [ "$seed" = order ]; then
    cp "$root"/tests/order/* "$dir/" || return 1
    expected=231
  elif [ "$seed" = texts ]; then
    cp "$root"/tests/texts/* "$dir/" || return 1
    expected=140
  elif [ "$seed" = numbers ]; then
    cp "$root"/tests/numbers/* "$dir/" || return 1
    expected=273
  elif [ "$seed" = options ]; then
    cp "$root"/tests/options/* "$dir/" || return 1
    expected=242
  elif [ "$seed" = errors ]; then
    cp "$root"/tests/errors/* "$dir/" || return 1
    expected=360
  elif [ "$seed" = literals ]; then
    cp "$root"/tests/literals/* "$dir/" || return 1
    expected=12
  elif [ "$seed" = lists ]; then
    cp "$root"/tests/lists/* "$dir/" || return 1
    expected=296
    listed=29
  elif [ "$seed" = textlists ]; then
    cp "$root"/tests/textlists/* "$dir/" || return 1
    expected=94
  elif [ "$seed" = maps ]; then
    cp "$root"/tests/maps/* "$dir/" || return 1
    expected=88
    listed=13
    changing=10
    kept=steps
  elif [ "$seed" = hosts ]; then
    cp "$root"/tests/hosts/* "$dir/" || return 1
    expected=193
  elif [ "$seed" = builds ]; then
    cp "$root"/tests/builds/* "$dir/" || return 1
    expected=146
    listed=13
    kept=steps
  elif [ "$seed" = structs ]; then
    cp "$root"/tests/structs/* "$dir/" || return 1
    expected=113
  elif [ "$seed" = enums ]; then
    cp "$root"/tests/enums/* "$dir/" || return 1
    expected=100
  elif [ "$seed" = places ]; then
    cp "$root"/tests/places/* "$dir/" || return 1
    expected=293
  elif [ "$seed" = matches ]; then
    cp "$root"/tests/matches/* "$dir/" || return 1
    expected=118
  elif ! "$fuzz" "$seed" "$dir" || [ ! -s "$dir/runs.txt" ]; then
    echo "seed $seed: the generator failed"
    return 1
  fi
  rm -f "$dir/cases"
  names=$(sed -nE 's/^pub fn ([a-z0-9_]+)\(.*\) (-> .* )?fails \{.*/\1/p' "$dir/cases.blood" | paste -sd '|')
  mkdir -p "$dir/traced" && cp "$dir/package.blood" "$dir/traced/" && sed -E "s/\b(${names:-none})\(/ended_\1(/" "$dir/main.blood" >"$dir/traced/main.blood" || return 1
  if grep -n MapWords "$dir/cases.blood" "$dir/host.blood" >&2; then
    echo 'the name MapWords stands for the type of maps while the trace is added' >&2
    return 1
  fi
  sed 's/Map<str, u64>/MapWords/g' "$dir/cases.blood" >"$dir/named.txt" || return 1
  { trace_words "$dir/named.txt" "$dir/host.blood" && trace_ends "$dir/named.txt" "$dir/host.blood"; } | sed 's/MapWords/Map<str, u64>/g' >"$dir/traced/cases.blood" && trace_host "$dir/host.blood" >"$dir/traced/host.blood" || return 1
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
    local status observed certificate traced written strings events line traced_line plain_line kind=number
    if grep -Eq "^pub fn $entry\(.*\) -> (\[u8\]|str) (fails )?\{" "$dir/cases.blood"; then kind=text; fi
    if grep -Eq "^pub fn $entry\([^)]*\) (fails )?\{" "$dir/cases.blood"; then kind=nothing; fi
    fallible=
    if grep -Eq "^pub fn $entry\([^)]*\) (-> .* )?fails \{" "$dir/cases.blood"; then fallible=1; fi
    rm -f "$dir"/{official,jit,traced}.{out,err} "$dir/$run.cert"
    (cd "$dir" && timeout -k 5 120 ./cases "$run" context.bin >official.out 2>official.err)
    status=$?
    line=
    if [ "$status" = 101 ]; then
      line=$(trap_line "$dir/official.err")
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
    traced_line=$(take_line "$dir/jit.err")
    plain_line=$(take_line "$dir/plain.err")
    if [ "$plain_line" != "$traced_line" ] || ! same_line "$status" "$line" "$plain_line"; then
      echo "seed $seed run $run ($entry $arguments): the jit stops at '$plain_line' and with a trace at '$traced_line' instead of '$line'"
      mismatches=$((mismatches + 1))
    fi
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
    if [ "$(sed -n '2s/^entry //p' "$dir/$run.cert")" != "$(position "$entry" "$dir/cases.blood")" ]; then
      echo "seed $seed run $run ($entry $arguments): the certificate is for another function"
      mismatches=$((mismatches + 1))
    fi
    (cd "$dir/traced" && timeout -k 5 120 ./cases "$run" ../context.bin >../traced.out 2>../traced.err)
    traced=$?
    if ! sed -E '/^blood (blame|trap)/,$!{/^(host\.blood:[0-9]+: (ask|answer|take)|cases\.blood:[0-9]+: (kept|also|raised|take|fields))( |$)/d}' "$dir/traced.err" >"$dir/traced.trap" ||
      ! sed -nE 's/^host\.blood:[0-9]+: ((ask|answer) .*)$/\1/p' "$dir/traced.err" | sed 's/ true\b/ 1/g; s/ false\b/ 0/g' >"$dir/$run.traced" ||
      ! sed -nE 's/^cases\.blood:[0-9]+: ((kept|also|take) .*|raised)$/\1/p; s/^host\.blood:[0-9]+: ask .*$/call/p; s/^host\.blood:[0-9]+: (take .*)$/\1/p' "$dir/traced.err" | sed 's/ true$/ 1/; s/ false$/ 0/' | join_raised >"$dir/$run.kept" ||
      ! whole_calls "$dir/$run.traced" "$dir/jit.err" >"$dir/jit.calls" ||
      ! sed -E 's/^ask [0-9]+ /ask /' "$dir/jit.calls" >"$dir/$run.asked" ||
      ! certified_calls "$dir/$run.cert" "$functions" "$dir/jit.calls" "$context" "$strings" "$dir/$run.kept" "$dir/host.errors" >"$dir/certificate.calls" ||
      ! sed -nE 's/^cases\.blood:[0-9]+: (fields.*)$/\1/p' "$dir/traced.err" | sed 's/ true\b/ 1/g; s/ false\b/ 0/g' >"$dir/official.fields" ||
      ! shown_calls "$dir/certificate.calls" >"$dir/wanted.err" ||
      ! cat "$dir/official.fields" "$dir/official.err" >>"$dir/wanted.err"; then
      echo "seed $seed run $run ($entry $arguments): the host calls are unreadable"
      return 1
    fi
    if [ "$kind" = text ] && [ -z "$fallible" ] && [[ $recorded == '0 '* ]]; then recorded="0 $(certified_text "${recorded#* }" "$context" "$written" "$strings")"; fi
    recorded="$recorded $(sed -n 's/^run [0-9]* [0-9]* //p' "$dir/$run.cert")"
    if [ "$certificate" != 0 ] || [ -s "$dir/certificate.err" ] || [ "$recorded" != "$wanted" ]; then
      echo "seed $seed run $run ($entry $arguments): the certificate records '$recorded' instead of '$wanted' ($certificate) $(head -n 1 "$dir/certificate.err")"
      mismatches=$((mismatches + 1))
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
      if ! same_requests "${lists#*: }" "$dir/$run.cert.$kept"; then
        echo "seed $seed run $run ($entry $arguments): the requests '$(paste -sd , "$dir/$run.cert.$kept")' differ from requests.txt"
        mismatches=$((mismatches + 1))
      fi
    fi
    if [ "$changing" != 0 ] && lists=$(grep "^$entry${arguments:+ $arguments}: " "$dir/operations.txt"); then
      echo "$entry${arguments:+ $arguments}" >>"$dir/changed.txt"
      if ! same_requests "${lists#*: }" "$dir/$run.cert.requests"; then
        echo "seed $seed run $run ($entry $arguments): the requests '$(paste -sd , "$dir/$run.cert.requests")' differ from operations.txt"
        mismatches=$((mismatches + 1))
      fi
    fi
    if [ "$seed" = maps ] && [ "$(totals "$dir/$run.cert")" != "$(sed -n "s/^$entry${arguments:+ $arguments}: //p" "$dir/totals.txt")" ]; then
      echo "seed $seed run $run ($entry $arguments): '$(totals "$dir/$run.cert")' differs from totals.txt, see $dir/$run.cert.requests and $dir/$run.cert.steps"
      mismatches=$((mismatches + 1))
    fi
    if ! same_words "$dir/$run.kept" "$dir/$run.cert.events"; then
      echo "seed $seed run $run ($entry $arguments): the words between functions differ, see $dir/$run.kept and $dir/$run.cert.events"
      mismatches=$((mismatches + 1))
    fi
    if ! cmp -s "$dir/certificate.calls" "$dir/jit.calls"; then
      echo "seed $seed run $run ($entry $arguments): the calls in the certificate differ from the whole ones of the trace"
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
  if [ "$changing" != 0 ] && ! requested_once "$changing" "$dir/operations.txt" "$dir/changed.txt"; then
    echo "seed $seed: operations.txt has to have $changing lines, each for another one of the runs"
    return 1
  fi
  if [ "$seed" = maps ] && ! totals_complete "$dir/totals.txt" "$dir/runs.txt"; then
    echo "seed $seed: totals.txt has to have one line for each run"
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
  [ "$(trap_line "$sample")" = cases.blood:9 ] || return 1
  name_trap "$sample" && echo 'trap: shift_out_of_bounds' | cmp - "$sample" || return 1
  printf 'blood blame: caller cases.f at cases.blood:9:2\nblood trap: requires_violation in std.bytes.find at bytes.blood:1:2\n' >"$sample"
  [ "$(trap_line "$sample")" = library ] || return 1
  name_trap "$sample" && echo 'trap: requires_violation' | cmp - "$sample" || return 1
  printf 'blood trap: bounds_check in cases:cases.f at /tmp/cases.blood:9: index 9\n' >"$sample"
  [ -z "$(trap_line "$sample")" ] || return 1
  same_line 101 library cases.blood:3 && same_line 101 cases.blood:3 cases.blood:3 && same_line 0 '' '' || return 1
  if same_line 101 library '' || same_line 101 cases.blood:3 cases.blood:4 || same_line 101 cases.blood:3 ''; then return 1; fi
  if same_line 101 '' '' || same_line 101 '' cases.blood:3 || same_line 0 '' cases.blood:3; then return 1; fi
  echo 'trap: bounds_check at /a b/cases.blood:12:5' >"$sample"
  [ "$(take_line "$sample")" = cases.blood:12 ] && echo 'trap: bounds_check' | cmp - "$sample" || return 1
  [ -z "$(take_line "$sample")" ] && echo 'trap: bounds_check' | cmp - "$sample" || return 1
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

# Checks that long texts are only cut behind 64 KiB and that a wrong one is not replaced.
check_long_calls() {
  local official=$work/long_official.txt calls=$work/long_calls.txt bytes text
  text=$(printf '61%.0s' $(seq 65536))
  for bytes in '' 62 6263; do
    printf 'ask 2 x%s%s 7\nanswer x%s\n' "$text" "$bytes" "$bytes" >"$official"
    printf 'ask 99 2 x%s%s 7\nanswer x%s\n' "$text" "$bytes" "$bytes" >"$calls"
    shown_calls "$calls" >"$calls.shown" && whole_calls "$official" "$calls.shown" | cmp -s "$calls" - || return 1
    [ "$(head -n 1 "$calls.shown")" = "ask 99 2 x$text$([ -z "$bytes" ] || echo "+$((${#bytes} / 2))") 7" ] || return 1
  done
  for bytes in "62${text:2}6263" "${text}62" "${text}626364"; do
    printf 'ask 2 x%s 7\nanswer x6263\n' "$bytes" >"$official"
    whole_calls "$official" "$calls.shown" | cmp -s "$calls.shown" - || return 1
  done
  printf 'ask 2 x%s6162 7\nanswer x6263\n' "$text" >"$official"
  sed 's/^ask /ask 99 /' "$official" >"$calls"
  whole_calls "$official" "$calls.shown" | cmp -s "$calls" -
}

# Checks that `trace_words` writes down each word of an error and refuses what it cannot trace.
check_traced_words() {
  local cases=$work/words.blood hosts=$work/no_hosts.blood found line
  cat >"$cases" <<'END'
fn f() { g("a", '"', '\'', '\\') } // "none"
fn g() { h("b\"b", r"c\", r#"d"d"#, "$$${if x { "e${1}" } else { m.get(0) }}f", "") }
fn h() { """
    k "k" ${"l"}
    """ }
END
  [ "$(parts_of "$cases" texts | tr -s ' \n' '  ')" = 'a b b c\ d"d e f k "k" l ' ] || return 1
  [ "$(parts_of "$cases" code)" = 'fn f() { g("", 0, 0, 0) } //
fn g() { h("", r"", r#"", " if x { " 1" } else { m.get(0) }", "") }
fn h() { " """ }' ] || return 1
  : >"$hosts"
  cat >"$cases" <<'END'
struct E { code: u8 = 'x', at: u64, Late: bool = NO }
fn f(mut n: u64) -> u64 fails { E } {
    fail E { code: 1, at: n, Late: true }
}
fn h(n: u64) fails { E } { fail E { code: 2, at: n, Late: true } }
fn g(mut n: u64) -> u64 { f(mut n) catch { E { at, code: _, .. } => at } }
END
  trace_words "$cases" "$hosts" >"$work/words.out" || return 1
  cat >"$work/words.expected" <<'END'
fn traced_E(move e: E) -> E {
    let _ = dbg("kept 0 ${e.code}")
    let _ = dbg("kept 1 ${e.at}")
    let _ = dbg("kept 2 ${e.Late}")
    e
}
fn raised_E(move e: E) -> E {
    let traced = traced_E(move e)
    let _ = dbg("raised")
    traced
}
fn f(mut n: u64) -> u64 fails { E } {
    let traced = untraced_f(mut n) catch {
        E { code: error_code, at: error_at, Late: error_Late } => {
    let _ = dbg("kept 15 ${n}")
    let _ = took(15)
        fail E { code: error_code, at: error_at, Late: error_Late }
        }
    }
    let _ = dbg("kept 0 ${traced}")
    let _ = dbg("also 15 ${n}")
    let _ = took(15)
    let _ = took(0)
    traced
}
fn g(mut n: u64) -> u64 {
    let traced = untraced_g(mut n)
    let _ = dbg("kept 15 ${n}")
    let _ = took(15)
    traced
}
END
  awk '/^fn / { shown = /^fn (f|g|traced_E|raised_E)\(/ } shown && NF' "$work/words.out" | cmp - "$work/words.expected" || return 1
  found=$(<"$work/words.out")
  for line in '    fail raised_E(E { code: 1, at: n, Late: true })' '{ fail traced_E(E { code: 2, at: n, Late: true }) }' 'catch { E { at, code: _, .. } if took(1) => return untaken(), E { at, code: _, .. } => at }'; do
    [[ $found == *"$line"* ]] || return 1
  done
  printf 'struct Malformed { text: u64, at: u64 }\nfn f() -> u64 fails { std.Malformed, Malformed } { fail Malformed { text: 1, at: 2 } }\nfn g() -> u64 { f() catch { std.Malformed { at } => at, Malformed { at, .. } => at } }\nfn h() fails { std.Malformed } { fail std.Malformed { at: 3 } }\n' >"$cases"
  found=$(trace_words "$cases" "$hosts") || return 1
  for line in 'fail traced_Malformed(Malformed { text: 1, at: 2 })' 'fail traced_std_Malformed(std.Malformed { at: 3 })' 'std.Malformed { at } if took(0) => return untaken(), std.Malformed { at } => at, Malformed { at, .. } if took(1) => return untaken(), Malformed { at, .. } => at'; do
    [[ $found == *"$line"* ]] || return 1
  done
  printf 'fn g() -> u64 { f() catch { Malformed { at } => at } }\n' >"$cases"
  found=$(trace_words "$cases" "$hosts") || return 1
  [[ $found == *'Malformed { at } if took(0) => return untaken(), Malformed { at } => at'* ]] || return 1
  printf 'fn f(mut s: str) { s = "traced_std.Malformed" }\nfn g(d: [u8]) -> str { std.bytes.to_str(d) ?? d.to_str() ?? "" }\n' >"$cases"
  found=$(trace_words "$cases" "$hosts") || return 1
  [[ $found == *'{ s = "traced_std.Malformed" }'* && $found == *'{ traced_to_str(d) ?? traced_to_str(d) ?? "" }'* ]] || return 1
  [ "$(printf 'kept 0 7\nraised\nkept 15 5\nkept 15 5\n' | join_raised)" = $'kept 0 7\nalso 15 5\nkept 15 5' ] || return 1
  if printf 'raised\nkept 0 5\n' | join_raised >/dev/null || printf 'raised\n' | join_raised >/dev/null; then return 1; fi
  printf 'struct W { %s }\nfn f(w: W) -> W fails { W } { w }\n' "$(printf 'x%d: u64, ' {0..14})x15: u64" >"$cases"
  found=$(trace_words "$cases" "$hosts") || return 1
  for line in 'kept 14 ${traced.x14}' 'also 15 ${traced.x15}' 'kept 14 ${e.x14}' 'also 15 ${e.x15}'; do
    [[ $found == *"$line"* ]] || return 1
  done
  cat >"$cases" <<'END'
struct P { a: u64, b: bool }
enum T { A, B(u8), C { x: u64, b: bool = true } }
enum S { E, W(str), Q(P, Option<u64>), N(T) }
fn f(t: T) -> T { t }
fn g(mut s: S) -> u64 { match s { S.N(_) | .E => 1, .W(w) => 2, .Q(P, _) => 3 } }
struct F { n: u64 }
fn h(mut t: T) -> T fails { F } { t = .A; fail F { n: 3 } }
END
  trace_words "$cases" "$hosts" >"$work/words.out" || return 1
  cat >"$work/words.expected" <<'END'
fn word_T(traced: T, shown_word: u64) -> str {
    let elements: Vec<str> = match traced {
        .A => ["0"]
        .B(part_0) => ["1", "${part_0}"]
        .C { x, b } => ["2", "${x}", "${b}"]
    }
    if shown_word < elements.len() { elements[shown_word].clone() } else { "0" }
}
fn word_S(traced: S, shown_word: u64) -> str {
    let elements: Vec<str> = match traced {
        .E => ["0"]
        .W(part_0) => ["1", "${shown(part_0)}"]
        .Q(part_0, part_1) => ["2", "${part_0.a}", "${part_0.b}", "${part_1 is .Some(_)}", "${part_1 ?? 0}"]
        .N(part_0) => ["3", "${word_T(part_0, 0)}", "${word_T(part_0, 1)}", "${word_T(part_0, 2)}"]
    }
    if shown_word < elements.len() { elements[shown_word].clone() } else { "0" }
}
fn f(t: T) -> T {
    let traced = untraced_f(t)
    let _ = dbg("kept 0 ${word_T(traced, 1)}")
    let _ = dbg("kept 1 ${word_T(traced, 2)}")
    let _ = took(0)
    let _ = took(1)
    traced
}
fn g(mut s: S) -> u64 {
    let traced = untraced_g(mut s)
    let _ = dbg("kept 15 ${word_S(s, 0)}")
    let _ = dbg("kept 14 ${word_S(s, 1)}")
    let _ = dbg("kept 13 ${word_S(s, 2)}")
    let _ = dbg("kept 12 ${word_S(s, 3)}")
    let _ = dbg("kept 11 ${word_S(s, 4)}")
    let _ = took(15)
    let _ = took(14)
    let _ = took(13)
    let _ = took(12)
    let _ = took(11)
    traced
}
fn h(mut t: T) -> T fails { F } {
    let traced = untraced_h(mut t) catch {
        F { n: error_n } => {
    let _ = dbg("kept 15 ${word_T(t, 0)}")
    let _ = dbg("kept 14 ${word_T(t, 1)}")
    let _ = dbg("kept 13 ${word_T(t, 2)}")
    let _ = took(15)
    let _ = took(14)
    let _ = took(13)
        fail F { n: error_n }
        }
    }
    let _ = dbg("kept 0 ${word_T(traced, 0)}")
    let _ = dbg("kept 1 ${word_T(traced, 1)}")
    let _ = dbg("kept 2 ${word_T(traced, 2)}")
    let _ = dbg("also 15 ${word_T(t, 0)}")
    let _ = dbg("kept 14 ${word_T(t, 1)}")
    let _ = dbg("kept 13 ${word_T(t, 2)}")
    let _ = took(15)
    let _ = took(14)
    let _ = took(13)
    let _ = took(0)
    let _ = took(1)
    let _ = took(2)
    traced
}
END
  awk '/^fn / { shown = /^fn (f|g|h|word_T|word_S)\(/ } shown && NF' "$work/words.out" | cmp - "$work/words.expected" || return 1
  awk 'BEGIN {
    for (e = 0; e < 14; e++) {
      printf "enum T%d { ", e
      for (v = 0; v < 6; v++) printf "V%d(%s)%s", v, e == 13 ? "u64" : "T" e + 1, v < 5 ? ", " : " }\n"
    }
    print "fn f(t: T0) -> T0 { t }"
  }' >"$cases"
  trace_words "$cases" "$hosts" >"$work/words.out" && [ "$(grep -c 'dbg("kept [0-9]* ${word_T0(' "$work/words.out")" = 14 ] || return 1
  for line in "struct E { code: u8 = ',' }\nfn f() fails { E } { fail E { code: 1 } }" 'struct E { s: str }\nfn f() fails { E } { fail E { s: "a" } }' 'struct E {\n    n: u64\n}' \
    'fn f(mut error_n: u64) { }' 'fn f(n: u64, mut traced: u64) { }' 'fn P.f(shown: [u8]) { }' 'fn f(elements: u64) { }' 'struct E { n: u64 }\nfn f() fails { E } { fail E { n: (E { n: 1 }).n } }' \
    'struct P { a: u64, b: u64 } ' 'struct  P { a: u64 }' 'struct P {a: u64 }' ' struct P { a: u64 }' '@derive(Eq) struct P { a: u64 }' 'enum T { A, B } ' 'enum  T { A }' 'enum T {A }' ' enum T { A }' '@derive(Eq) enum T { A }' 'enum T {\n    A\n}' 'enum T { A,B }' 'enum T { A , B }' 'enum T { A, }' 'enum T { A( u8) }' 'enum T { A (u8) }' 'enum T { A(u8,u8) }' 'enum T { A{ x: u64 } }' 'enum T { A { x: u64 , y: u64 } }' 'enum T { A { x: u64, } }' \
    "enum T { A { c: u8 = '(' }, B(u64) }" "enum T { A { c: u8 = '}' } }" 'struct P { s: str = "{" }' 'enum T { A { part_0: u64 } }' 'fn f(word_T: u64) { }' '    f("\n""enum T { A }")' 'enum E { A }\nfn f() { fail E { n: 1 } }' '    match e { .A { n }  => 1 }' '    match e { .A { n , .. } => 1 }' '    f() catch { std .Malformed { at } => 1 }' '    f() catch { std\n    .Malformed { at } => 1 }' 'fn f( mut x: u64) { }' 'fn f(mut  x: u64) { }' 'fn f(x: u64, mut y : u64) { }' 'fn f(x: u64 ) { }' 'fn  f(mut x: u64) { }' ' fn f(mut x: u64) { }' \
    'fn f()  -> u64 { 1 }' 'fn f() fails {E} { }' 'fn f() -> u64 fails { E }  { fail E { n: 1 } }' 'fn f(' 'fn f() fails { E } { fail  E { n: 7 } }' 'fn f() fails { E } { fail E  { n: 7 } }' 'fn f() fails { E } { fail E{ n: 7 } }' 'fn f() fails { E } { fail\n    E { n: 7 } }' \
    'struct P { p: Q , n: u64 }' 'struct P { p: Q,n: u64 }' 'struct P { p:Q, n: u64 }' 'struct P { p : Q }' 'struct P { p: Q  }' 'struct P { p: Q, }' 'struct P { p: u64 =1 }' \
    '    f() catch { E { n }  => 1 }' '    f() catch { E { n }=> 1 }' '    f() catch { E {n } => 1 }' '    f() catch { E { n} => 1 }' '    f() catch { E  { n } => 1 }' '    f() catch { E{ n } => 1 }' '    f() catch { E { n , m } => 1 }' '    f() catch { E { n,m } => 1 }' '    f() catch { E { n :m } => 1 }' '    f() catch { E { n: m , .. } => 1 }' '    f() catch { E { n, } => 1 }' '    f() catch { E { n } if flag => 1, _ => 0 }' '    f() catch { E { n }  if flag => 1, _ => 0 }' '    f() catch { E { n }\n        if flag => 1, _ => 0 }' '    f() catch { E { n } =>\n        1 }' '    f() catch { E { n\n    } => 1 }' '    f() catch { E { n } if n > 0 => n, _ => 0 }' '    f() catch { E { n } if (if n > 0 { true } else { false }) => n, _ => 0 }' '    fail (E { n: 7 })' '    fail(E { n: 7 })' '    f() catch { E { n }\n => 1 }' '    f() catch { E { n }\n    => 1 }' \
    ' fn f(mut x: u64) { } // "##' ' fn f(mut x: u64) { g("##") }' '"a" fn f(mut x: u64) { }' '    f("\n""struct P { a: u64 }")' \
    '    let s = "fail E { }"' '    f("fn f(")' '    let c = '"'\"'"'; f("a\\\\"", "E { } => 1")' '    f("a", "v.get(0)")' '    f("std.num.parse_u64(")' \
    '    f("x\"fail E { n: 1 }")' '    f("x${n}fail E { n: 1 }")' '    fail std .Malformed { at: 1 }' '    fail std. Malformed { at: 1 }' '    fail e' '    fail e }' '    fail (e)' '    fail E.new(1)' '    fail Missing { n: 1 }' '    fail std.Malformed { }; fail e }' '    f("xfail traced_E(1)")' 'struct Pair { a: u64, b: u64 }\nfn pair() -> Pair { Pair { a: 1, b: 2 } } // fails { }' 'fn f() -> u64 { g(" fails {") }' 'fn f() fails { E } { } // fails { }' '    f("${n}${n}fail E { n: 1 }")' 'fn P.get(p: P, i: u64) -> u64 { 1 }' 'pub fn P.to_str(p: P) -> u64 { 1 }' '    v.get (0) ?? 0' '    v.get\t(0) ?? 0' '    v .get(0) ?? 0' '    std .num.parse_u64("1") ?? 0' '    std\n    .num.parse_u64("1") ?? 0' '    d.to_str( ) ?? "x"' '    d.to_str(\n) ?? "x"' '    fail\tE { n: 1 }' '    v. get(0) ?? 0' '    std.num.parse_u64 ("1") ?? 0'; do
    printf '%b\n' "$line" >"$cases"
    if trace_words "$cases" "$hosts" >"$work/words.out" 2>&1; then
      echo "traced without its words: $line" >&2
      return 1
    fi
  done
}

# Whether `certified_calls` finds no mistake.
no_mistakes() {
  local found
  found=$(certified_calls "$@") && [ -z "$found" ]
}

# Checks that `certified_calls` accepts kept words and names each kind of mistake. The host has
# three functions here, so number 3 reads bytes, 4 gives a word away and 5 takes it.
check_kept_words() {
  local sample=$work/kept.txt none=$work/no_trace.txt give='ask 9 4 0 7\nanswer 0\n' take='ask 8 5 0\nanswer 7\n' case events found word
  local change='ask 9 4 15 7\nanswer 0\n' changes
  changes="${change}ask 8 4 14 6\nanswer 0\n"
  local whole='' passed="${give}ask 8 4 15 5\nanswer 0\nask 7 5 15\nanswer 5\nask 5 4 15 4\nanswer 0\nask 4 5 15\nanswer 4\nask 3 5 0\nanswer 7\n" i
  for ((i = 15; i >= 0; i--)); do whole+="ask $((i + 40)) 4 $i $((i + 60))\nanswer 0\n"; done
  for ((i = 15; i >= 0; i--)); do whole+="ask $((i + 24)) 5 $i\nanswer $((i + 60))\n"; done
  : >"$none"
  while IFS='|' read -r case events; do
    printf '%b' "$case" >"$sample"
    no_mistakes "$sample" 3 "$none" - '' "$none" "$none" || return 1
    [ "$(paste -sd ' ' "$sample.events")" = "$events" ] || return 1
  done <<END
$give|kept 0 7
$give$take|kept 0 7 take 0
${give}ask 8 4 1 6\nanswer 0\nask 7 5 1\nanswer 6\nask 6 5 0\nanswer 7\n|kept 0 7 kept 1 6 take 1 take 0
$change|kept 15 7
$whole|$(for ((i = 15; i >= 0; i--)); do printf 'kept %d %d ' $i $((i + 60)); done)$(for ((i = 15; i >= 0; i--)); do echo "take $i"; done | paste -sd ' ')
$passed|kept 0 7 kept 15 5 take 15 kept 15 4 take 15 take 0
${changes}ask 7 5 15\nanswer 7\nask 6 5 14\nanswer 6\n|kept 15 7 kept 14 6 take 15 take 14
${give}ask 8 4 1 6\nanswer 0\nask 7 4 15 5\nanswer 0\nask 6 5 1\nanswer 6\nask 5 5 15\nanswer 5\n|kept 0 7 kept 1 6 kept 15 5 take 1 take 15
${change}ask 8 5 15\nanswer 7\n${change//9/7}|kept 15 7 take 15 kept 15 7
${give}ask 3 4 0 5\nanswer 0\n|kept 0 7 kept 0 5
END
  for case in 'ask 9 4 0 7\n' 'ask 9 4 0\nanswer 0\n' 'ask 9 4 0 7 42\nanswer 0\n' 'ask 9 4 0 7\nanswer 7\n' 'ask 9 4 0 7\nanswer 0 1\n' 'ask 9 4 1 7\nanswer 0\n' "$take" "${give}ask 8 5 0 42\nanswer 7\n" \
    "${give}ask 8 6 0\nanswer 7\n" "${give}ask 7 5 0\nanswer 7\n" "${give}ask 8 5 1\nanswer 7\n" "${give}ask 8 5 0\nanswer 6\n" "${give}ask 8 5 0\n" "${give}ask 8 4 2 6\nanswer 0\n" "${give}ask 7 4 1 6\nanswer 0\n" "${give}ask 8 1 0\nanswer 5\n$take" "$give${take}ask 7 4 0 5\nanswer 0\nask 6 5 0\nanswer 7\n" \
    'ask 9 4 14 7\nanswer 0\n' "${change}ask 8 4 13 6\nanswer 0\n" "${change}ask 8 4 1 6\nanswer 0\n" "${change}ask 7 4 14 6\nanswer 0\n" "${give}ask 8 4 14 6\nanswer 0\n" "${changes}ask 7 5 15\nanswer 6\n" "${changes}ask 7 5 13\nanswer 6\n" \
    "${changes}ask 7 5 15\nanswer 7\nask 6 4 13 5\nanswer 0\n" "${change}ask 8 4 15 6\nanswer 0\nask 7 5 15\nanswer 7\n" \
    "${whole/answer 75/answer 74}" "${whole/answer 60/answer 61}" "${passed/answer 7/answer 5}" "${passed/answer 4/answer 5}"; do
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
  printf 'ask 9 6\nanswer 0\nask 8 7 0 1\nanswer 0\nask 7 4 0 0\nanswer 0\nask 6 5 0\nanswer 0\n' >"$sample"
  for case in l,x61 l,x62 l,x61,x61 l; do
    printf 'kept 0 %s\ntake 0\n' "$case" >"$official"
    found=$(certified_calls "$sample" 3 "$none" 61 '' "$official" "$none")
    if [ -z "$found" ] && same_words "$official" "$sample.events"; then [ "$case" = l,x61 ] || return 1; else [ "$case" != l,x61 ] || return 1; fi
  done
  for ((i = 15; i >= 0; i--)); do echo "kept $i $((i + 60))"; done >"$official"
  for ((i = 15; i >= 0; i--)); do echo "take $i"; done >>"$official"
  printf '%b' "$whole" >"$sample"
  no_mistakes "$sample" 3 "$none" - '' "$official" "$none" && same_words "$official" "$sample.events" || return 1
  for case in 1d 16d 17d 32d '1{h;d};2G' '17{h;d};18G' '1{p}' 's/^kept 15 75$/kept 15 76/' 's/^kept 0 60$/kept 0 61/'; do
    sed "$case" "$official" >"$work/wrong.txt"
    if same_words "$work/wrong.txt" "$sample.events"; then return 1; fi
  done
  printf 'kept 0 7\nkept 1 6\ntake 1\n' >"$official"
  printf '%b' "${two}ask 7 5 1\nanswer 6\n" >"$sample"
  no_mistakes "$sample" 3 "$none" - '' "$official" "$none" && same_words "$official" "$sample.events" || return 1
  for case in "$two" "${two}ask 7 5 0\nanswer 7\n" "${two}ask 7 5 0\nanswer 7\nask 6 5 1\nanswer 6\n" "${two}ask 7 5 1\nanswer 6\nask 6 5 1\nanswer 6\n" "${give}ask 8 4 0 6\nanswer 0\nask 7 5 0\nanswer 6\n"; do
    printf '%b' "$case" >"$sample"
    found=$(certified_calls "$sample" 3 "$none" - '' "$official" "$none")
    if [ -z "$found" ] && same_words "$official" "$sample.events"; then return 1; fi
  done
  printf 'kept 0 7\nalso 15 5\n' >"$official"
  printf '%b' "${give}ask 8 4 15 5\nanswer 0\n" >"$sample"
  no_mistakes "$sample" 3 "$none" - '' "$official" "$none" && same_words "$official" "$sample.events" || return 1
  printf '%b' "${give}ask 7 4 15 5\nanswer 0\n" >"$sample"
  if no_mistakes "$sample" 3 "$none" - '' "$official" "$none"; then return 1; fi
  printf 'kept 0 7\nkept 15 5\n' >"$official"
  no_mistakes "$sample" 3 "$none" - '' "$official" "$none" && same_words "$official" "$sample.events" || return 1
  case=
  for i in {0..15}; do case+="ask $((40 - i)) 4 $i $((i + 60))\nanswer 0\n"; done
  { for i in {0..14}; do echo "kept $i $((i + 60))"; done && echo 'also 15 75'; } >"$official"
  printf '%b' "$case" >"$sample"
  no_mistakes "$sample" 3 "$none" - '' "$official" "$none" && same_words "$official" "$sample.events" || return 1
  printf '%b' "${case/ask 25 /ask 24 }" >"$sample"
  if no_mistakes "$sample" 3 "$none" - '' "$official" "$none"; then return 1; fi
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

# Checks that `certified_calls` replays built texts and names each kind of mistake. The host has
# one function here, so that the numbers 13 to 15 build a text. The context is `ab`, and the
# strings are `cd`. The words are 0 `ab`, 1 `c`, 2 `d` and 3 without bytes, 4 to 7 the first 3, 4,
# 24 and 25 bytes of the first place and 8 `b` in it, 9 to 11 texts behind that place, which has
# room for 35 bytes, 12 outside of all bytes, 13 and 14 answers, 15 a text between them and 16
# and 17 the first five and two bytes.
check_built_texts() {
  local sample=$work/built.txt none=$work/no_calls.txt traced=$work/asked.txt big=18446744073709551615 case found written w=() i
  local digits=3138343436373434303733373039353531363135
  : >"$none"
  for i in '0 2' '4293918720 1' '4293918721 1' '2 0' '2147483648 3' '2147483648 4' '2147483648 24' '2147483648 25' '2147483649 1' \
    '2147483683 4' '2147483683 45' '2147483683 2' '2147483652 1' '2147483648 1' '2147483684 1' '2147483649 3' '2147483648 5' '2147483648 2'; do
    w+=("$(printf '%u' $((${i% *} << 32 | ${i#* })))")
  done
  local join="ask 9 13 ${w[0]} ${w[1]}\nanswer ${w[4]}\n"
  local four="${join}ask 8 13 ${w[4]} ${w[2]}\nanswer ${w[5]}\n"
  local long="${four}ask 7 14 ${w[5]} $big\nanswer ${w[6]}\nask 6 15 ${w[6]} 10\nanswer ${w[7]}\n"
  while IFS='|' read -r case found; do
    printf '%b' "$case" >"$sample"
    certified_calls "$sample" 1 "$none" 6162 6364 "$none" "$none" >"$sample.found"
    [ ! -s "$sample.found" ] && [ "$(tr -s . <<<"${written%%/*}")" = "$found" ] || return 1
  done <<END
$join|616263.
$four|61626364.
$long|61626364${digits}0a.
${long}ask 5 14 ${w[7]} $big\nanswer ${w[10]}\n|61626364${digits}0a.61626364${digits}0a$digits.
${four}ask 5 13 ${w[4]} ${w[8]}\nanswer ${w[9]}\n|61626364.61626362.
${four}ask 5 13 ${w[5]} ${w[8]}\nanswer ${w[16]}\nask 4 1 2147483652\nanswer 98\n|6162636462.
ask 9 14 ${w[3]} 10\nanswer ${w[17]}\n|3130.
ask 9 15 ${w[3]} 127\nanswer ${w[13]}\n|7f.
ask 9 13 ${w[3]} ${w[1]}\nanswer ${w[1]}\nask 9 13 ${w[0]} ${w[3]}\nanswer ${w[0]}\nask 9 13 ${w[3]} ${w[3]}\nanswer ${w[3]}\n|
END
  for case in "ask 9 13 ${w[0]} ${w[1]}\n" "ask 9 13 ${w[0]}\nanswer ${w[4]}\n" "ask 9 13 ${w[0]} ${w[1]} 7\nanswer ${w[4]}\n" "ask 9 13 ${w[0]} ${w[1]}\nanswer ${w[5]}\n" "ask 9 13 ${w[0]} ${w[1]}\nanswer ${w[9]}\n" "ask 9 13 ${w[0]} ${w[1]}\nask 9 13 ${w[0]} ${w[1]}\nanswer ${w[4]}\n" \
    "${join}ask 8 13 ${w[4]} ${w[12]}\nanswer ${w[5]}\n" "${join}ask 8 13 ${w[5]} ${w[2]}\nanswer ${w[7]}\n" "${four}ask 8 13 ${w[4]} ${w[2]}\nanswer ${w[5]}\n" "${join}ask 8 1 2147483648\nanswer 98\n" "${join}ask 8 1 2147483651\nanswer 0\n" "${join}ask 8 16 ${w[4]} 1\nanswer ${w[5]}\n" "${join}answer ${w[4]}\n" \
    "ask 9 15 ${w[3]} 128\nanswer ${w[13]}\n" "ask 9 15 ${w[3]} 256\nanswer ${w[13]}\n" "ask 9 15 ${w[3]} 0x41\nanswer ${w[13]}\n"; do
    printf '%b' "$case" >"$sample"
    [ -n "$(certified_calls "$sample" 1 "$none" 6162 6364 "$none" "$none")" ] || return 1
  done
  printf 'ask 5 0\nanswer x7a\nask 5 0\nanswer x79\n' >"$traced"
  for case in ${w[14]} $((w[14] - (1 << 32))) $((w[13] + (1 << 32))); do
    printf '%b' "ask 5 0\nanswer ${w[13]}\nask 8 13 ${w[13]} ${w[0]}\nanswer ${w[15]}\nask 5 0\nanswer $(printf '%u' "$case")\n" >"$sample"
    found=0
    certified_calls "$sample" 1 "$traced" 6162 6364 "$none" "$none" | cmp -s "$traced" - || found=1
    [ "$found" = "$([ "$case" = "${w[14]}" ] && echo 0 || echo 1)" ] || return 1
  done
  for case in "${w[13]}" "${w[8]}" "${w[17]}"; do
    printf '%b' "ask 5 0\nanswer ${w[13]}\nask 5 0\nanswer ${w[8]}\nask 4 13 $case ${w[3]}\nanswer $case\n" >"$sample"
    found=0
    certified_calls "$sample" 1 "$traced" 6162 6364 "$none" "$none" | cmp -s "$traced" - || found=1
    [ "$found" = "$([ "$case" = "${w[17]}" ] && echo 1 || echo 0)" ] || return 1
  done
  printf '%b' "$join" >"$sample"
  certified_calls "$sample" 1 "$none" 6162 6364 "$none" "$none" >"$sample.found"
  same_requests 'join x6162 x63' "$sample.steps" && ! same_requests 'join x6162 x64' "$sample.steps" || return 1
  printf 'ask 9 0\nanswer 5\n' >"$traced"
  printf '%b' "${join}ask 8 0\nanswer 5\n" >"$sample"
  certified_calls "$sample" 1 "$traced" 6162 6364 "$none" "$none" >"$sample.found"
  same_requests 'join x6162 x63, call' "$sample.steps" || return 1
  printf '%b' "ask 9 0\nanswer 5\nask 8 ${join#ask 9 }" >"$sample"
  certified_calls "$sample" 1 "$traced" 6162 6364 "$none" "$none" >"$sample.found"
  same_requests 'call, join x6162 x63' "$sample.steps"
}

# Checks that `certified_calls` replays searches for a key and shows maps that functions give
# away. The host has one function here. The context is `ab`, and the strings are `cd`. The words
# are 0 `ab`, 1 `c`, 2 `d`, 3 without bytes, 4 `c` in the built text `cab` and 5 outside of all
# bytes. The map has the keys `ab` and `c` with the values 5 and 9.
check_maps() {
  local sample=$work/maps.txt none=$work/no_calls.txt official=$work/official.txt big=18446744073709551615 case found w=() i
  : >"$none"
  for i in '0 2' '4293918720 1' '4293918721 1' '2 0' '2147483648 1' '2147483700 1' '2147483648 3'; do
    w+=("$(printf '%u' $((${i% *} << 32 | ${i#* })))")
  done
  local empty="ask 30 4\nanswer 0\nask 29 4\nanswer 1\n"
  local one="${empty}ask 28 5 0 ${w[0]}\nanswer 0\nask 27 5 1 5\nanswer 0\n"
  local map="${one}ask 26 5 0 ${w[1]}\nanswer 0\nask 25 5 1 9\nanswer 0\n"
  local joined="${map}ask 24 13 ${w[1]} ${w[0]}\nanswer ${w[6]}\n"
  while IFS='|' read -r case found; do
    printf '%b' "$case" >"$sample"
    [ -z "$(certified_calls "$sample" 1 "$none" 6162 6364 "$none" "$none")" ] && same_requests "$found" "$sample.steps" || return 1
  done <<END
${empty}ask 9 16 0 ${w[0]}\nanswer $big\n|find x6162 in
${map}ask 9 16 0 ${w[0]}\nanswer 0\n|find x6162 in x6162 x63
${map}ask 9 16 0 ${w[1]}\nanswer 1\n|find x63 in x6162 x63
${map}ask 9 16 0 ${w[2]}\nanswer $big\n|find x64 in x6162 x63
${map}ask 9 16 0 ${w[3]}\nanswer $big\n|find x in x6162 x63
${joined}ask 9 16 0 ${w[4]}\nanswer 1\n|join x63 x6162, find x63 in x6162 x63
${map}ask 24 5 0 ${w[0]}\nanswer 0\nask 9 16 0 ${w[0]}\nanswer 0\n|find x6162 in x6162 x63 x6162
END
  printf '%b' "$map" >"$sample"
  [ -z "$(certified_calls "$sample" 1 "$none" 6162 6364 "$none" "$none")" ] && ! same_requests 'find x6162 in x6162 x63' "$sample.steps" || return 1
  local pushes="new, new, push 0 ${w[0]}, push 1 5, push 0 ${w[1]}, push 1 9"
  printf '%b' "${map}ask 24 7 1\nanswer 2\nask 23 8 1 0 8\nanswer 0\n" >"$sample"
  [ -z "$(certified_calls "$sample" 1 "$none" 6162 6364 "$none" "$none")" ] && same_requests "$pushes, length 1, write 1 0 8" "$sample.requests" || return 1
  for case in "$pushes, length 1, write 1 0 9" "$pushes, length 1, write 1 1 8" "$pushes, length 0, length 1, write 1 0 8" "$pushes, length 1" "${pushes/5/6}, length 1, write 1 0 8"; do
    if same_requests "$case" "$sample.requests"; then return 1; fi
  done
  local search="ask 28 16 0 ${w[0]}\nanswer $big\n" length="ask 27 7 0\nanswer 0\n" wanted=
  local join="ask 28 13 ${w[1]} ${w[0]}\nanswer ${w[6]}\n"
  local blank="ask 28 13 ${w[1]} ${w[3]}\nanswer ${w[1]}\n"
  local filled="${empty}ask 28 5 0 ${w[0]}\nanswer 0\nask 27 5 1 5\nanswer 0\n"
  for case in "$empty$join$search$length$search$length" "$empty$join$search$length$length" "$empty$join$search$length" "$empty$search$length$search$length" "$empty$search$join$length$search$length" "$filled" "${filled/1 5/1 6}" "${filled/0 ${w[0]}/0 ${w[1]}}" "$empty" \
    "$empty$join" "ask 30 4\nanswer 0\n${join}ask 29 4\nanswer 1\n" "$empty$blank" "${empty}${blank/ ${w[3]}/ 4294967296}"; do
    printf '%b' "$case" >"$sample"
    [ -z "$(certified_calls "$sample" 1 "$none" 6162 6364 "$none" "$none")" ] || return 1
    found=$(totals "$sample")
    case $wanted in *"$found"*) return 1 ;; esac
    wanted+="$found|"
  done
  case $wanted in '2 find, 2 length, 2 new; 2 find, 1 join; '*) ;; *) return 1 ;; esac
  printf 'f 1\ng 2\n' >"$sample.runs"
  rm -f "$sample.totals"
  if totals_complete "$sample.totals" "$sample.runs"; then return 1; fi
  for case in 'g 2: x\nf 1: y\n' 'f 1: y\n' '' 'f 1: y\nf 1: y\n' 'f 1: y\ng 2: x\nh 3: x\n'; do
    printf '%b' "$case" >"$sample.totals"
    if totals_complete "$sample.totals" "$sample.runs"; then [ "$case" = 'g 2: x\nf 1: y\n' ] || return 1; else [ "$case" != 'g 2: x\nf 1: y\n' ] || return 1; fi
  done
  for case in "ask 9 16 0 ${w[0]}\nanswer 1\n" "ask 9 16 0 ${w[0]}\nanswer $big\n" "ask 9 16 0 ${w[1]}\nanswer 0\n" "ask 9 16 0 ${w[2]}\nanswer 2\n" "ask 9 16 0 ${w[2]}\nanswer 0\n" \
    "ask 24 5 0 ${w[0]}\nanswer 0\nask 9 16 0 ${w[0]}\nanswer 2\n" "ask 9 16 0 ${w[0]}\n" "ask 9 16 0\nanswer 0\n" "ask 9 16 2 ${w[0]}\nanswer 0\n" "ask 9 16 0 ${w[5]}\nanswer $big\n" \
    "ask 24 5 0 ${w[5]}\nanswer 0\nask 9 16 0 ${w[0]}\nanswer 0\n"; do
    printf '%b' "$map$case" >"$sample"
    [ -n "$(certified_calls "$sample" 1 "$none" 6162 6364 "$none" "$none")" ] || return 1
  done
  printf '%b' "${map}ask 9 2 0 0\nanswer 0\nask 8 3 0\nanswer 0\n" >"$sample"
  for case in m,x6162:5,x63:9 m,x6162:5,x63:8 m,x6162:5 m,x63:9,x6162:5 m,x6162:5,x64:9 m,x6162:5,x63:9,x63:9 m l,x6162,x63; do
    printf 'kept 0 %s\ntake 0\n' "$case" >"$official"
    found=$(certified_calls "$sample" 1 "$none" 6162 6364 "$official" "$none")
    if [ -z "$found" ] && same_words "$official" "$sample.events"; then i=same; else i=other; fi
    case $case in
      m,x6162:5,x63:9 | l,x6162,x63) [ "$i" = same ] || return 1 ;;
      *) [ "$i" = other ] || return 1 ;;
    esac
  done
  printf 'kept 0 m\ntake 0\n' >"$official"
  for case in "$empty" "$one" "${empty}ask 28 5 0 ${w[0]}\nanswer 0\n" "${empty}ask 28 5 1 5\nanswer 0\n"; do
    printf '%b' "${case}ask 9 2 0 0\nanswer 0\nask 8 3 0\nanswer 0\n" >"$sample"
    found=$(certified_calls "$sample" 1 "$none" 6162 6364 "$official" "$none")
    if [ -z "$found" ] && same_words "$official" "$sample.events"; then [ "$case" = "$empty" ] || return 1; else [ "$case" != "$empty" ] || return 1; fi
  done
}

# Checks the numbers of the errors, the trace of a function of the host that can fail and the
# messages of a failed program.
check_errors() {
  local sample=$work/host_errors.txt found
  printf 'struct Late { }\nstruct Odd { A: u64, b: bool }\npub fn f(a: u64, d: [u8]) -> [u8] fails { Odd, std.Malformed } { d }\nfn g() { }\nfn h() fails { Late, Odd, std.NotFound } { }\n' >"$sample.host"
  printf 'struct Own { }\npub fn main() -> u64 fails { std.NotFound, Own } { 1 }\n' >"$sample.cases"
  error_names "$sample.host" "$sample.cases" >"$sample" || return 1
  [ "$(paste -sd ' ' "$sample")" = 'std.NotFound std.Malformed std.Overflow Odd Late Own' ] || return 1
  [ "$(host_errors "$sample.host" "$sample" | paste -sd ,)" = '4 2,,5 4 1' ] || return 1
  trace_host "$sample.host" | grep -Fq 'let _ = dbg("answer fails 0 $A $b")' || return 1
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
  [ "$(certified_lists "$sample" 0 | paste -sd ' ')" = 'ask 5 1 0 0 answer 0 ask 5 1 0 1 answer 0 ask 5 1 0 5 answer 0 ask 5 1 0 1 answer 0' ] && [ "$(paste -sd ' ' "$sample.lists")" = 'l,3,18446744073709551615 none l none none none none none' ] || return 1
  printf '%b' "${new}ask 8 4 0 5\nanswer 0\nask 7 6 0\nanswer 1\nask 6 9\nanswer 1\n" >"$sample"
  [ -z "$(certified_lists "$sample" 0)" ] && same_requests 'new, push 0 5, length 0, count' "$sample.requests" || return 1
  printf '%b' "${two}ask 5 15 0 9\nanswer 1\nask 5 1 1 1\nanswer 0\nask 5 1 1 0\nanswer 0\nask 5 4 1 8\nanswer 0\nask 5 4 1 9\nanswer 0\nask 5 1 0 0\nanswer 0\n" >"$sample"
  [ "$(certified_lists "$sample" 0 | paste -sd ' ')" = 'ask 5 15 9 l,7,18446744073709551615 answer 1 ask 5 1 1 1 answer 0 ask 5 1 1 0 answer 0 ask 5 1 0 0 answer 0' ] && [ "$(paste -sd ' ' "$sample.lists")" = 'l none l,7,18446744073709551615 none l,7,18446744073709551615 l,8,9' ] || return 1
  printf '%b' "${new}ask 8 4 0 5\nanswer 0\nask 7 6 0\nanswer 1\nask 6 9\nanswer 1\n" >"$sample"
  certified_lists "$sample" 0 >/dev/null
  for case in 'new, push 0 0, length 0, count' 'new, length 0, count' 'new, push 0 5, count' 'new, push 0 5, length 0' 'new, push 0 5, count, length 0' 'new, push 0 5, length 0, count, count' ''; do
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
    'ask 5 3\nanswer 2\nask 5 11 0 2\nanswer 0\nask 5 11 1 2\nanswer 0' 'ask 5 11 0 1\nanswer 0\nask 5 6 1\nanswer 0' 'ask 5 11 0 1\nanswer 0\nask 5 4 1 2\nanswer 0' 'ask 5 15 0\nanswer 0' 'ask 5 15 0 7 7\nanswer 0' 'ask 5 15 2 7\nanswer 0' 'ask 5 11 0 1\nanswer 0\nask 5 15 1 7\nanswer 0' 'ask 5 16 0\nanswer 0' 'ask 5 6 0' 'ask 5 6 0\nask 5 6 0\nanswer 2' 'ask 5 6 0\nanswer 2 2'; do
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
if ! check_long_calls; then
  echo 'the check of long texts is broken' >&2
  exit 1
fi
if ! check_traced_words || ! check_kept_words; then
  echo 'the check of kept words is broken' >&2
  exit 1
fi
if ! check_built_texts; then
  echo 'the check of built texts is broken' >&2
  exit 1
fi
if ! check_maps; then
  echo 'the check of maps is broken' >&2
  exit 1
fi
if ! check_errors; then
  echo 'the check of errors is broken' >&2
  exit 1
fi

{ echo order && echo texts && echo numbers && echo options && echo errors && echo literals && echo lists && echo textlists && echo maps && echo hosts && echo builds && echo structs && echo enums && echo matches && echo places && seq "$first" $((first + groups - 1)); } | xargs -P "${JOBS:-8}" -I{} bash -c 'check_group {}'
rm -r "$work"
