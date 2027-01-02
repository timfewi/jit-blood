# jit-blood

A JIT compiler for [Blood](https://github.com/anomalyco/blood), written in Blood.
It turns `.blood` source into x86-64 machine code in memory and calls it, without a
C shim, an assembler or LLVM. The code generator is specified in Lean 4 and proven
correct down to the bytes. The planned use is running code that a language model
writes at run time, so the proof also covers termination and memory containment. Such a
program can call functions of its host, for example to ask a model about a part of its
context.

The project is experimental. Until further notice every version can refuse programs that an
earlier one accepted and change the library, the certificates and the command line.

## Use

`nix develop` provides Blood 0.0.30, Clang and Lean 4.37.1. The machine code needs
Linux on x86-64.

```sh
mkdir -p build
blood build jit_blood_cli.main -o build/jit-blood
build/jit-blood run examples/primes.blood 30000 --time
build/jit-blood run examples/count_lines.blood 7 --context README.md
printf 'start\nerror disk: full\n' > build/log.txt
build/jit-blood run examples/best_part.blood 500 --context README.md --host examples/best_part_host.blood
build/jit-blood run examples/ask_lines.blood --context build/log.txt --host examples/ask_lines_host.blood --trace
```

Check the proof, certify a program and compare random programs with the official
compiler:

```sh
just verify-lean
build/jit-blood certificate examples/primes.blood 100 --observe > build/primes.cert
proof/.lake/build/bin/certify build/primes.cert
blood build jit_blood_cli.fuzz.main -o build/fuzz
python3 scripts/certificates.py
scripts/differential.sh
scripts/limits.sh
scripts/acceptance.sh
```

`just verify` runs both stages of CI. `just verify-lean` builds the proof and checker,
audits the axioms and uses `leanchecker` to replay the checker and its imports in a fresh
Lean kernel environment, even when GitHub restores the build from the cache.
`just verify-tests` runs the Blood checks and tests, the comparisons above and the flake
check. `just certificates` runs the certificate tests alone. They flip each bit in turn
in one image with two host calls and check that the checker reports the exact byte.
They also change the recorded inputs, requests, answers, outcome and remaining fuel.

`run` takes the arguments of the entry function. `--entry NAME` selects another function
than `main`, `--context FILE` fills its `[u8]` or `str` parameter with up to 1 GiB, and
`--fuel`, `--depth` and `--stack` set the limits. The functions of a host file share fuel of
their own, which follows from the size of their code. Each call costs some of it for
compiling and loading that code, for its strings, for checking a `str` argument and for each
byte of a text that `--trace` shows. `--host FILE` names a second source file whose
functions the program can call, each with at most one text, and `--trace` reports each call
with its answer, up to 64 KiB of each text, and the fields of the last error. A call whose
function stops has no answer there, and one that the host has no fuel to start or to show is
missing. The exit code is 0 for a result, 1 for an error of the entry function, whose name
goes to the error output, and 101 for a trap, all like in compiled Blood programs. It is 2
for a refused program, which never runs. It is also 1 if the run breaks off because a
function of the host cannot run, its answers are too large or the program needs too much
memory for its lists or texts, or if the output cannot be written. A signal of the system,
for example at a limit on file sizes, ends it like any other program.

The message of a trap names the place where the expression starts, for example
`trap: bounds_check at notes.blood:7:16`, with the line and then the column in bytes. The
line is the one that compiled Blood programs report. For a trap inside of a function of
`std` it is the line of the call, where Blood names a file of `std`.

The [library](jit) is a package of its own. From Blood, compile once and run many times:

```blood
let module = jit_blood.lower(source)?
let loaded = jit_blood.load(module.image("main")?, depth, stack_bytes)?
defer jit_blood.release(move loaded)?
let report = loaded.run([7], context, fuel)?
```

`report.outcome` is `.Returned(value)` with the result as a number, `.Trapped(trap)`,
`.OutOfMemory` if the lists or the built texts of the run need more than 64 MiB or one of
these texts or an answer of the host finds no free addresses, or `.Failed(error)` with the
position of the error in `Image.error_types`. `report.text()` has the bytes of a `[u8]` or
`str` result and `report.fields()` the fields of the error. After a trap or
`.OutOfMemory`, `report.position()` is `.Some` with the line and column where the expression
starts, both counted from 1. It is `.None` if only the end of the program showed that there
is not enough fuel for the text that it returns or for what the runtime did with texts before,
or that the text is longer than `loaded.limit_result(bytes)` allows.

A program can also call functions that only its host has. `lower_with` gets their names and
types, and `run_with` a closure that answers each call:

```blood
let ask = jit_blood.HostFunction { name: "ask", parameters: [.Text, .Bytes], result: .Bytes }
let module = jit_blood.lower_with(source, [ask])?
let loaded = jit_blood.load(module.image("main")?, depth, stack_bytes)?
defer jit_blood.release(move loaded)?
let report = loaded.run_with([7], context, fuel) { request =>
    .Text(ask_model(request.text(0), request.text(1))?)
}?
```

`request.function` is the position of the called function in the list. `request.text(i)`
lends the bytes of a text argument and `request.arguments[i]` holds any other one. The
closure returns `.Text(bytes)`, `.Number(value)` or `.Done`, as the declared result
demands.

A function of the host can also fail. It lists its errors, and the closure returns
`.Failed(error, fields)` with a position in this list and the fields as numbers. The
program then has to handle them, for example with `ask(question, part) ?? b"unknown"` or
`catch { Busy { seconds } => ..., std.NotFound { } => ... }`:

```blood
let busy = jit_blood.ErrorType { name: "Busy", fields: ["seconds"], types: [.U64] }
let missing = jit_blood.ErrorType { name: "std.NotFound" }
let ask = jit_blood.HostFunction { name: "ask", parameters: [.Text, .Bytes], result: .Bytes, errors: [busy, missing] }
```

The program uses such an error like a struct of its own but does not declare it. A host
file declares the struct next to its functions.

The closure is ordinary Blood. It can use services, take its time, or end the run with a
failure of its own. The program is suspended meanwhile, and no generated code is active.
Passing a text copies nothing. The runtime keeps the texts that the host answers as long as
the program can reach them. Together with those that the program builds they share 2047 MiB
of addresses, and each needs a free range of its own there. An answer that finds none ends
the run with `.OutOfMemory`, and one of another type or with an error that the function does
not list with `BadAnswer`. `request.affordable()` is the length of the longest text that the
program can pay for. If another program computes the answer, `loaded.limit_result(bytes)`
keeps that one from copying a longer text.

Blood never lets a package from outside the workspace use raw memory, so the library cannot
be a `.Git` dependency. Add this repository to your own, for example with
`git submodule add https://github.com/timfewi/jit-blood`, and make its library a member:

```blood
Workspace {
    members: ["app", "jit-blood/jit"]
    toolchain: "0.0.30"
}
```

The caller holds `needs { jit_blood.Memory, jit_blood.Code, std.Unsafe }`. Its package
declares `ffi: Ffi {}` and `Dep { name: "jit_blood", allow_ffi: true }`, as in
[cli/package.blood](cli/package.blood). See [the command line](cli/src/main.blood).

## Supported language

The JIT accepts a subset of Blood and refuses everything else with line, column and reason.
A refused program never runs. Limits keep hostile sources from exhausting the host: 1 MiB of
source, 128 levels of nesting, where a parenthesis counts twice, a depth of 1000 for lowered
expressions, where one `u8` operator can add three, 64 parameters, 1024 variables in scope,
where a `for` loop takes up to three more than its own, 16 parts in a name, 16 fields of a
struct or variant, 256 variants, 256 values in the patterns of a `match`, 16 words of a
struct or enum, 16 of them inside of each other, 128 words of all parameters, 16 words that
a function hands over in one way out as described below, 128 bytes of a name, 16 errors of a
function, 16 MiB for the errors of all host functions and about two million nodes of the
lowered program. A function counts again for each parameter that takes the whole context
instead of another text. In functions that return a `[u8]`, the JIT follows where the texts
come from. The places where a variable can change and the ways between them have a limit of
the same size each. Every loop takes up to one place and two ways for each `[u8]` variable
in scope that can change, and a `break`, `continue` or branch after a change takes more. A
call that returns a text, also one of the host, takes up to one place and two ways for each
of its text arguments. The largest sources measured so far needed about one second and less
than 300 MB to compile. A host with less memory should accept shorter sources. The thread
that compiles needs 1 MiB of native stack.

Running needs memory of its own. Every nested call takes a frame, so a small recursive
program can fill `8 * (arity + frame * (depth + 1))` bytes of stack, where `frame` is the
largest one of all functions in the file, also of unused ones. `load` refuses a depth that
needs more than the host allows. `run` allows 256 MiB unless `--stack` says otherwise.

- Types `u64`, `u8`, `bool`, `[u8]`, `str`, `Option` or `Vec` of `u64`, `u8` or `bool`,
  `Vec<str>`, `Map<str, u64>` and structs and enums of the program. The context fills the one
  text parameter of the entry function. All other functions of a program can take several
- Calls of host functions that take `u64`, `u8`, `bool`, `[u8]` and `str` and return a
  `u64`, `u8`, `bool`, `[u8]`, `str` or nothing, or fail
- Functions with recursion, literal constants, `let`, assignments, `if` as statement and
  value, `while`, `loop`, `for` over `a..b`, `a..=b`, the bytes of a `[u8]` and the elements
  of a `Vec`, `break`, `continue`, `return`
- All integer, comparison and logic operators with Blood's traps, `.to_u64()`,
  `.to_u8()`, `std.u64.MAX`
- Strings `"..."` and `b"..."` with their escapes, raw ones like `r"..."` and `r#"..."#`, and
  `"""` with a text of whole lines, which lose the indentation of the closing `"""`. In
  `"..."` and `"""` holes like `$name` and `${n + 1}` show a `str`, `u64`, `u8` or `bool`
- `match` for a `u64`, `u8`, `bool` or `str`. A pattern is a literal, a constant that is no
  text and starts with an uppercase letter or has a dot in its name, several of these as in
  `1 | LIMIT`, or a name or `_` for all other values. The arms have to handle every value, and
  each has to handle one that those above it do not
- For an `Option` `.Some(x)` and `.None`, `x ?? y`, also with `return`, `break` or
  `continue` as `y`, `x is .Some(name)` between the `&&` of an `if` or `while`,
  `let .Some(name) = x else { ... }`, `match` with one arm for each case, `==`, `!=`,
  `is_some`, `is_none` and `unwrap_or`. Blood treats a `[u8]` that a function returns as a
  part of its `Option<u8>` arguments. So a loop cannot call such a function, and no
  `Option<u8>` can be assigned behind such a call. Entry functions and functions of the host
  cannot take or return one
- Functions that fail with `fails { E, ... }`, `fail E { field: x }`, and behind their calls
  `?`, `?? y` and `catch { E { field, .. } => a, _ => b }`, also with `_ => ?`. An error is
  a `struct` of the program or the host with fields of the types `u64`, `u8` and `bool`, or
  `std.NotFound`, `std.Malformed` or `std.Overflow`. Entry functions and functions of the
  host can fail too. `std.num.parse_u64` reads a number from a `str`
- For a `Vec` `[a, b]` and `[]` where a type is declared, `Vec.new<u64>()`, `v[i]`,
  `v[i] = x` and `v[i] += x` with all operators, `==`, `!=`, `len`, `is_empty`, `push`, `pop`,
  `get`, `contains`, `truncate`, `clear` and `clone`. Functions take one as `v: Vec<u64>` to
  read it or as `mut v: Vec<u64>` to change the one of the caller, and can return a new one.
  A function that takes a `Vec<u8>` cannot return a `[u8]`, which Blood would treat as a part
  of that list. Entry functions and functions of the host cannot take or return one
- A `Vec<str>` has all of this besides operators in front of `=`. `v[i]` shows a text of the
  list, also where a `[u8]` is expected, and `v[i].clone()`, `v.get(i)` and `v.pop()` give one
  of its own. `std.text.join(v, ", ")` puts all of them into one
- For a `Map<str, u64>` `Map.new()`, `Map.new<str, u64>()` and `[]`, `insert`, `get`, `lookup`,
  `get_cloned`, `contains`, `remove`, `len`, `is_empty`, `clear`, `clone`, `==` and `!=`. `keys`
  and `values` give new lists. Loops run over `m.keys_view()`, `m.values_view()` and, as
  `for (k, v) in m.entries()`, over both, where `_` can stand for one of the names. The entries
  have the same order as in Blood, where `remove` puts the last one into the gap. Functions take
  and return maps like lists, but entry functions and functions of the host do not
- Structs with fields of the types `u64`, `u8`, `bool`, `str`, `Option` and other structs,
  also with defaults like `b: u64 = 1` or `.None`. `P { a: 1, b }`, `P { a: 1, ..p }`,
  `p.a`, `p.a = x`, `p.a += 1`, `let P { a, b: c, .. } = p`, `p.clone()`, `@derive(Copy)`
  and `@derive(Eq)` for `==` and `!=`. A literal needs parentheses in the head of an `if`,
  `while`, `for` or `match`. Methods like `fn P.area(p: P)` are called as `p.area()`. A
  function that returns a `[u8]` cannot take a struct with a `u8` or an `Option<u8>` but no
  text, which Blood would treat like such a list. Entry functions and functions of the host
  cannot take or return a struct, and no program can call the methods of a host file
- Enums like `enum E { Empty, Count(u64), Rect { w: u64, h: u64 = 1 } }`, whose fields have
  the same types as those of structs, also other enums. `E.Count(1)`, or `.Count(1)` where
  the type is known, `match` with an arm for each variant, for several as in `.Empty |
  .Count(_)` or `_` for the rest, `e is .Rect { w, .. }` between the `&&` of an `if` or
  `while`, `let .Count(n) = e else { ... }`, `e.clone()`, `@derive(Copy)`, `@derive(Eq)`,
  methods and assignments. The default of a field can be a variant without fields. The rules
  for functions that return a `[u8]`, for entry functions and for hosts are those of structs
- `mut` parameters of all types but `[u8]`. `fn f(mut n: u64)` changes the variable or field
  of the caller in `f(mut n)` or `f(mut p.a)`, and a method in front of the dot needs no
  `mut`. Those of the types `u8` and `Option<u8>` are refused if the function returns a
  `[u8]`, for the same reason. Entry functions cannot have any `mut` parameters
- On a `[u8]` slices like `s[a..b]`, `s[i]`, `len`, `is_empty`, `==`, `!=` and from
  `std.bytes`, as functions or methods, `eq`, `starts_with`, `ends_with`, `find_byte`,
  `find`, `rfind_byte`, `rfind`, `count_byte`, `next_line`, `trim_ascii`,
  `trim_ascii_start`, `trim_ascii_end`.
  `std.bytes.is_space` tests one `u8`
- `std.text.from_utf8_slice(s)`, `std.bytes.to_str(s)` and `s.to_str()` give the bytes of a
  `[u8]` as a `str` or fail with `std.Malformed`. Blood makes a new text for it, which ends
  with the function, so no function can return a part of it. The JIT copies nothing
- On a `str` `len`, `is_empty`, `==`, `!=`, `eq`, `starts_with`, `ends_with`, `contains` and
  `clone`, and on a variable with a text of its own also `s = t.clone()` or another new
  text, `push`, `push_byte` with an ASCII byte, `push_u64` and `clear`. It passes as a
  `[u8]` where Blood allows that. A function can return a new text as a `str`

There are no arrays, signed or floating-point numbers, effects or imports yet, no `Option` of
anything but `u64`, `u8` and `bool`, no `Vec` of anything but these and `str`, no `Map` of
anything but `str` to `u64`, no fields of the types `[u8]`, `Vec` and `Map`, no enums as
errors or with values of themselves inside, no conditions behind a pattern, no values or
further patterns inside of one and no errors with other fields than `u64`, `u8` and `bool`. A
file with `test` blocks is refused, because the JIT could not check them. A carriage return is
accepted only in front of a line feed, because Blood ends a line, and with it a comment, at
any other one as well.

The JIT refuses some programs with texts that Blood accepts. It asks for a declared type in
`let s: [u8] = b"ab"`. Blood moves the text of a variable in `let t = s` or `t = s`, which
the JIT refuses, so write `s.clone()`, which copies nothing here, or `let t: [u8] = s` to
only look at it. While a `[u8]` variable or a loop shows the text of a `str` variable, that
one cannot change, even if nothing uses the other one afterwards. One operand or argument of
an expression cannot change a `str` variable whose text another one still uses. An argument
such as `view(s)[0]` has read its byte before the next argument starts, but the left operand
of an operator reads it only behind the right one. The statements in a block of the
expression can change it and then read it. A variable that is the value of an `if`, `match`,
`catch` or `??` counts as moved if the whole goes to a `str`. So
`g("a", c.to_str() ?? t) + v.len()` is refused while `v` shows the text of `t`, and
`t.clone()` avoids that. The text of a `str` variable cannot leave its block or function as
a `[u8]`, which Blood allows in a few cases. After an argument that is a `[u8]`, `Option` or
struct variable, the later arguments of the call cannot assign any variable of these types or
a field of one, or pass one as `mut`, and neither can the index behind a `[u8]` variable or
the right side of a comparison behind an `Option` or struct variable. So
`f(p, change(mut q))` needs a statement of its own for the change, while a method like
`q.s.clear()` for a text of another struct works there. The right side of `??` can do all of
this, because it only runs after the variable was read. An `Option` in a branch needs a
declared type, as in
`let x: Option<u64> = if c { .Some(1) } else { y }`, even if the other branch has one.

Blood moves the texts of a struct as well, so `let q = p` needs `p.clone()` if `p` holds
one, and so do `P { name: s }` with a variable `s` and `let t = p.name`. Only a parameter
`p` without `mut` lets `let t = p.name` show its text, which can then not change or leave
the function. Without a text the struct is copied. But Blood moves even that one, unless it
has `@derive(Copy)`, if the program passes `q` or a field of it as `mut` anywhere, which the
JIT refuses. An `if`, `match`, `catch` or `??` cannot give the texts of a struct variable,
and none of them can give a struct variable without `@derive(Copy)` behind `==` if the value
in front of it is another one without it, also one inside of a third struct. While a call
takes `mut p.a`, no argument without `mut` can be a text of `p`, no struct or `Option` that
overlaps with `p.a` can be another argument, and no call in an argument behind it can change
`p`. A number or `bool` of `p` is copied, so `f(mut p, p.a)` works, and so does a change in
an argument in front of it. A variable of a `for` loop cannot be passed as `mut`.

All of this holds for enums as well. A name in a pattern gets a copy of its field, so an arm
can change the enum. Only a text is not copied: behind `.Word(w)` or `.One(p)` with a text
in `p`, that name still shows the text of the enum. It cannot change, move into another
variable or be used once the enum may have changed, so write `let k = w.clone()` in front of
the change. The same holds for `w` in `match s { "a" => 1, w => w.len() }` with a `str`.

Blood moves a variable with a text into the last `match`, `is` or `let ... else` that looks
at it, unless it is a parameter, and lets nothing else that shows this text live on behind
it. The JIT does not search for the last one. So after `let v: [u8] = s` and
`match s { ... }` it refuses `v`, and after two patterns for one variable the names of the
first, which `match s.clone()` avoids. The text of such a name cannot leave its arm or block
either, so write `w => w.clone()`. Only a `[u8]` that shows the text of a parameter can.

A name that starts with a capital letter is a constant in a pattern. The JIT compares a whole
value with it, as in `match n { LIMIT => 1, _ => 2 }`, but refuses it inside of a pattern, as
in `.Some(LIMIT)` or `P { a: LIMIT, .. }`. A field without a colon, as in `P { LIMIT, .. }`,
still binds its own name.

A constant, function, struct, enum or error cannot have the name `Option`, `Vec` or `Map`,
which hides the type in Blood. No namespace can start with `Map`, although Blood allows it. A
program with a variable or field named `Map` cannot call `Map.new`, and with one named `std` it
cannot call `std.text.join`.

A list belongs to one variable. Blood moves it in `let w = v` or `w = v`, which the JIT
refuses, so write `v.clone()`. A function returns the list of a variable only with
`return v` or in its last line. A list has no slices and does not pass as a `[u8]` or a
`[u64]`, and `[1, 2]` without a declared type is refused. While a loop runs over a list,
nothing can change it.

A list owns its texts. A text that belongs to a variable needs `.clone()` to get into one,
which copies nothing here. Blood would move some of them, as in `v.push(t)`, `[t]` and `v[0] =
t`, which the JIT refuses. While a `[u8]` variable shows a text of a list, the list cannot
change, even if nothing uses the variable afterwards. A text of the list cannot grow in its
place, as in `v[0].push("x")`. Blood takes no `v.get(i) ?? "a"` or `v.pop() ?? "a"` as a
`[u8]`, so give that text to a variable first. Only a list that belongs to a variable has
elements with a text, so `f()[0]` is refused if `f` returns a `Vec<str>`. Write `let x: [u8] =
v[0]` to only look at the text. Without the type `let x = v[0]` is refused, unless `v` is a
parameter without `mut`.

The same rules hold for a map and its keys, so `m.insert(t, 1)` needs `t.clone()` if `t` is a
variable. The views and `entries` only work behind the name of a map in the head of a `for`,
and `get_view`, `for_each`, `shift_remove` and `with_capacity` are missing. `m.remove("a")`
needs a use for its result, for example `let _ = m.remove("a")`.

Blood reads `v[i]` in front of an arithmetic operator or a comparison first but checks its
bounds after computing the other operand. If that is an element as well, Blood computes its
index and then checks the left element before the right one. In `v[a] + v[w[b]]` the check of
`w[b]` waits with them if `w` holds `u64`, but belongs to the index if `w` holds `u8`. In
`v[w[a]] = x` it belongs to the index in both cases. In front of `&&` and `||` Blood checks the
bounds at once.
The JIT does the same, but refuses the few cases where it would have to keep more: an operand
that changes a list behind `v[i]`, as in `v[0] + grow(mut v)`, an operand that has to be
computed behind an element whose index is itself an element of a `Vec<u64>`, as in
`v[w[0]] + f(x)` but not in `v[w[0]] + x`, and a value with effects behind a plain `v[i]` or
`text[i]` in a list or an error, as in `[v[0], f(x)]`. A statement of its own for the element
helps.

An element `d[i]` of a `[u8]` waits for the other operand as well. But if `d` is a variable,
Blood checks its bounds first if this operand cuts `d`, gives or stores its whole text, loops
over it or puts one of its bytes straight into a list, as in `d[i] == f(d[1..])`. The JIT
refuses these few cases, while `d[i] == f(d)` works. A constant always waits.

The runtime keeps the elements of the lists, eight bytes for each, and releases the lists that
a pass of a loop created when the next pass starts. The lists that exist at one time can take
64 MiB, where each counts with 64 bytes and the most elements that it had, even if some were
removed again. A map has one list for its keys and one for its values. The first search in a
map that is not empty makes an index, whose slots count with eight bytes each. Their number is
a power of two, at least eight and at least twice that of the keys in the index, which an
emptied map gives back. Removing single keys leaves it as large as it is. An assignment `v =
x` frees the elements of `v` and moves those of `x` to it with what they count, while the 64
bytes for `x` itself stay until its release. The process can need a few times as much while a
list grows. A run that needs more ends with the outcome `.OutOfMemory`. `Loaded.list_bytes`
tells how much the last run needed.

The errors of a call have to be handled directly behind it, so `(f(x)) ?? y` and `try f(x)`
are refused. Blood lets a `catch` also handle the errors of the arguments and of the value
in front of a method, which the JIT refuses. An arm names one error without conditions on
its fields.

A function whose results can only be empty literals is refused altogether, because Blood
lets no caller return a part of such a result. Blood also looks into the functions of the
host for this, and so does the command line with a host file. A program that embeds the
library names parameters in `HostFunction.lends` if every text that the host function can
return is a part of one of them. A function that can also return another text, for example
a fixed one for an empty argument, leaves `lends` empty. That is the default, and every
answer then counts as a text of its own.

The runtime also keeps the texts that a program builds. A text never changes: `s.push(t)`
puts a new one into `s`. The bytes lie in regions, mostly with free room at the end, about
as much as the text has once it grew. A `push` with an empty side copies nothing and makes
no new text. If the program built the text of `s`, nothing follows it in its region yet and
the room is enough, the new bytes go there. Otherwise both parts are copied to a new region,
which has less room or none near the limit of 64 MiB or of the addresses. So building a text
step by step takes time in proportion to its length if only one variable grows it. After
`let t = s.clone()` a `t.push(x)` takes the room, and the next `s.push(x)` copies the whole
text. From time to time the runtime looks for the texts that the program can still reach
from its variables and drops the regions without one. A number that looks like the position
of a text keeps a region as well. A text made of two parts can have 64 MiB. The regions that
such a search keeps can have as much together, where each counts with all its bytes, even if
only the start of them is still in use, and with 64 more for itself. A run that needs more
ends with `.OutOfMemory`. The process can need about three times as much while a text grows.

A text is one machine word with the position and the length of its bytes, so slices and
arguments copy nothing. The library takes a context of up to 2 GiB. If a program reads
single bytes of a text and the compiler cannot tell that they belong to the context, the
strings of the program become part of the machine code. Otherwise it only passes on their
positions, and the library keeps the bytes. The functions of `std.bytes` are written in
the supported language themselves, in [text.blood](jit/src/frontend/text.blood), and are
compiled into the programs that use them.

Fuel bounds work, not time. Each call costs one unit, also that of a host function, and so does
each start of a loop pass, before its condition is checked. A `while` or `for` therefore pays
once more for the check that ends it, and `while false { }` needs one unit. The host's call of
the entry function is free. The functions of `std.bytes` and `==` between texts cost one to
three units for each byte that they look at. But for one unit `count_byte` looks at three bytes
and `find_byte`, `find` and `next_line` at four, apart from up to three in front of a hit or
the end and a place where `find` compares the whole text. All this is the price for bytes of
the context. Reading a byte of a string costs one more unit, also if a search reads up to four
bytes at a hit twice, and so does a byte of an answer, which the runtime delivers like a host
function. A function returns one machine word. The content of an `Option` result, each word of
a struct behind the first one, the result of a function that can fail, each field of an error
and each word of a `mut` parameter that is no list go through the runtime instead. A struct has
two words for an `Option`, one for any other plain field and at least one. An enum has one for
its variant and those of its largest one. One way out of a function has at most 16 such words:
those of the `mut` parameters together with either the fields of the error or the words of the
result, whose first one only counts if the function can fail. Handing one over takes a request,
and so does fetching it, which cost one unit each. The caller of an error fetches only the
fields that an arm names, and `?` passes an error on without requests. The words of a `mut`
parameter cost the same whether the function changes them or not, also behind an error. The
host hands over a result or an error with its answer, so only the fetching costs fuel.

The runtime also answers everything about a list. Creating one, `push`, `len`, `clear` and
`truncate` cost one unit, `v[i]` and `v[i] = x` two, one of them for the length, and `v[i] +=
x` three. An assignment of a list costs one unit more than its value. A loop pays one unit in
front of it and one for each pass if it creates a list or, in a program that uses lists, calls
any function of the program. A `while` pays the second one with each check of its condition,
also the last one. A loop over a list pays for its length and each element. One over the
entries of a map does so for both lists. `clone`, `contains`, `==`, `get` and `pop` are
functions of the library and pay for the requests that they need.

`len` and `is_empty` of a map make one request and `clear` makes one for each of its two lists.
Its other methods are functions of the library as well. Each of them that takes a key makes one
request to find it. In an empty map it counts nothing more. Otherwise the runtime counts the
bytes of the key for its hash and once more for each comparison with an equally long key of the
same hash, and eight bytes for each slot that it looks at. This hardly grows with the map if
the index has its keys. A search first enters those that no search has entered yet and counts
the same for them, so the first one in a clone pays for all keys. A growing index counts each
old and new slot and those that it looks at for each key. Removing a key counts its hash and
the slots up to the next free one. If it was not the last key, that one moves to its place,
which takes it out of the index and enters it again, so its bytes count twice. Removing the
only key drops the index and counts nothing more than the search. The hash has no secret seed,
so a hostile program can choose keys whose searches take long. It pays for them with fuel.

Building a text costs one unit for each part that is appended, and `clone` of a `str` nothing.
The runtime also counts bytes, 256 of them as one unit: those that it copies for built texts
and for a text that the entry function returns, those of each answer of the host, whether it
has to copy them or not, those of a `str` answer once more because it checks them, and those
that it searches for unused texts. A search counts 64 bytes for each region and the stack of
the program with 128 bytes of registers once, and once more for each binary digit of the
number of regions, because it looks up each word there. In a program with a `Vec<str>` or a
`Map` it looks up each word of the lists as well, which costs the same. Every list counts
there with the most elements that it has had, even if it lost them, the slots of its index and
8 words more.
`Report.fuel_left` and `Request.fuel_left` have both taken off. The generated code does not
know the second part. So the runtime itself ends a run with the trap `fuel_exhausted` when
both together exceed the fuel, at the next request or behind the last instruction. A
certificate does not tell this trap, and like `--trace` it shows the fuel without the work of
the runtime.

`Image.fuel_for(code_bytes)` returns fuel that keeps every run within a budget of executed
code bytes, without the work of the host. It is a conservative estimate and returns
nothing if the budget may not cover the start of a run. One unit has to pay for the longest way
through a function or one pass of a loop, so a single long one lowers the fuel of the whole
program. If there are functions of the host, even unused ones, or requests to the runtime, each
unit also pays for the code on the way there and back. `run` derives its default from a budget
of 10^11 bytes.

## What is proven

`BloodJit.jit_correct` in [proof/BloodJit/Main.lean](proof/BloodJit/Main.lean) covers the
bytes returned by the verified compiler `assemble`. It assumes a well-formed program that
`assemble` accepts and a host that keeps the contract `HostCall`: matching argument count,
a filled control block, and code, stack, context and the host's return address in separate
memory below address 2^47. The control block of 15 words lies at the top of the stack
region, which is aligned to 8 bytes, and the entry gets its address. Below it follow the
arguments, the first one right under the block, in at least `arity + frame * (depth + 1)`
words. The model has no page permissions, shadow stacks or indirect branch tracking, so it
also relies on the host for accessible memory, for a thread without these two protections
and for the final `ret` itself. Then, for all arguments, contexts, fuel values and depths,
execution from the first byte

1. reaches the one `ret` that leaves the generated code, so every program terminates
   within its fuel and depth,
2. leaves the one outcome of the reference interpreter in the control block: the value,
   the trap or a request to the host, and the remaining fuel,
3. restores all callee-saved registers, including the stack pointer, and
4. never reads or writes outside its stack region and the bounds-checked context.

A host call is no call out of the generated code. The program stores its state and leaves
through the same `ret`. The host reads the function and the arguments, writes its answer
into the control block and enters the code again. A program starts at the first byte, but
every answer enters at byte 419, `resumePos` in
[Compile.lean](proof/BloodJit/Compile.lean). Both entries take the address of the control
block in `rdi`. The theorem holds for every list of answers: after any number of them the
code reports the next request or the end that the interpreter reports for the same
answers. A host that decides on each answer while the program runs is therefore covered as
well. `jit_resumes` adds that the program continues from the state in which it waited.
`requests_bounded` shows that every request costs at least one unit of fuel, whatever the
host answers, so fuel also limits the number of requests. A request holds no argument
count, because the host knows its own functions. `jit_reports_exactly` shows that the
control block and the arguments it points to then fit one outcome only, provided that the
program calls each function of the host with the expected number of arguments. The front
end checks this against the signatures, and the certificate checker demands one number per
function.

For every answer, the host has to pass the control block again and enter from a stack apart
from the region, the context and the code. Until the program has ended, nothing may change
the code, the context or the region, except for the answer itself. In Blood, `run_with`
borrows the context, so the compiler refuses a closure that changes it. It cannot see other
ways to the same memory, such as a write to a mapped file. Copy such a context first.

`host_call_exists` shows that the modelled contract can be met. The runtime refuses a
depth that needs more stack than the host allows, at most 1 GiB.

The proof uses Lean's three standard axioms, no `sorry` and no native evaluation.
[Audit.lean](proof/Audit.lean) checks every declaration of the model, the proof and the
checker, and fails the build if that changes.

The theorem is about `assemble` in Lean. The Blood code generator is a second implementation
of the same function, and it is not verified itself. The link is a certificate per program:
`jit-blood certificate` writes the lowered program and the emitted bytes, and
[Certify.lean](proof/Certify.lean) accepts them only if they equal the verified compiler's
output. `Certificate.check_sound` proves that a successful check of a parsed certificate
implies this equality, a well-formed program and consistent argument counts for host
functions. By `Certificate.code_unique`, any two accepted certificates with the same
lowered functions and entry have identical machine code.

`--observe` adds a recorded run with all requests and answers, which the checker
replays in the reference interpreter, once for each request. If a function of the host traps
or needs too much memory, the record ends with its call, and the certificate does not tell
why. It also ends with a request if the runtime ends the run for lack of memory or fuel. If
that happens behind the last instruction, the record leaves out the last answer, and a run
without a request has none. So a record without an end says that the program made these
requests, not how the run ended. A text appears there as the machine word. So the certificate
vouches for the position and the length of a returned string, not for its bytes. Every byte of
an answer that the program reads is a request to a further function, behind those of the host.
Two more functions keep the words that pass from a function to its caller besides its result
and return them, nine serve lists, three build texts and one finds a key. An `Option` or a
struct as an argument needs none. The checker takes the answers to these requests as recorded.
The command line records at most 4096 requests of all kinds. The replay takes far longer than
the run itself, so choose a small `--fuel` for unknown programs. A replay whose calls nest too
deeply is rejected. `run` does not call the checker.

## What is not proven

- **Front end.** Lexer, parser, type checks and lowering are tested against the official
  compiler with random programs, not proven. [Programs](tests/refused/programs.txt) that
  official Blood refuses check that the JIT refuses them as well. The certificate starts at
  the lowered program. This includes texts: the proof covers the machine code for slices,
  strings and the functions of `std.bytes`, not that they do the same as in Blood. Lists and
  built texts live in the runtime, so the proof covers the requests for them and not the
  answers. The comparison replays these requests with lists and texts of its own. For built
  texts it checks the position and the length of each answer and computes the bytes itself.
  So wrong bytes only show where the program or the host reads them or in the result. Which
  texts a random program requests is not compared with official Blood either, and some runs
  of the fixed cases have a list of all their requests instead.
- **Processor model.** [X86.lean](proof/BloodJit/X86.lean) models the instructions used
  here. It is trusted, as are Lean, the CPU, the kernel and the Blood compiler.
  [CrossCheck.lean](proof/BloodJit/CrossCheck.lean) compares a part of it with
  definitions copied from the x86-64 model in Anthropic's
  [Rattle](https://github.com/anthropics/rattle) repository. It proves that the results of
  `add`, `sub`, `and`, `or`, `xor`, `mul`, `div`, `shl` and `shr` and the divide errors agree.
  The carry and zero flags of these instructions, `cmp` and `test` and the conditions agree
  wherever our model defines them. All other instructions, decoding, memory accesses and
  jumps are not compared.
- **Places of traps.** Every branch to a trap leaves its number and the frame pointer in the
  control block. The theorem says nothing about these two words, and the table from the
  numbers to the source comes from the front end. The comparison checks the line of every
  trap against official Blood. For one inside of `std` it only checks that the JIT names some
  line. Unit tests check columns.
- **Host side.** Mapping memory, filling the control block, the indirect call and the loop
  that answers requests are tested. Fresh mappings keep code, stack and context apart. The
  model has no signals: a handler that interrupts the code writes below the stack pointer,
  where the generated code keeps no live data. Below the proven stack region lie 64 KiB
  for such handlers and a guard page.
- **Time.** The work per fuel unit is bounded by the longest way through a function or one pass
  of a loop, without the passes of inner loops, and by the way to the host and back if there
  is one. `fuel_for` relies on this argument, which has no machine-checked proof. Random programs
  test it for each unit. Side channels are not covered.
- **Shadow stacks.** The runtime refuses threads with user-mode shadow stacks, because a
  trap or a request leaves nested calls without returning from them. Indirect branch
  tracking needs no refusal: the runtime enters through small stubs that start with
  `endbr64` and jump to the proven code, which has no indirect branches.

The order of evaluation is tested as well. Random programs contain operands that trap, assign
variables, return or leave a loop, and [fixed cases](tests/order/cases.blood) let two operands
compete. Others cover [texts](tests/texts/cases.blood), [numbers](tests/numbers/cases.blood),
[options](tests/options/cases.blood), [errors](tests/errors/cases.blood),
[literals](tests/literals/cases.blood), [lists](tests/lists/cases.blood), [lists of
texts](tests/textlists/cases.blood), [maps](tests/maps/cases.blood), [failing
hosts](tests/hosts/cases.blood), [built texts](tests/builds/cases.blood),
[structs](tests/structs/cases.blood), [enums](tests/enums/cases.blood), [values in
patterns](tests/matches/cases.blood) and the [lines of traps](tests/places/cases.blood). All
of them also call functions of a host file, which the official compiler compiles as a part of
the program. A second official build traces these calls, and their order and arguments have to
match the requests of the JIT. The JIT has matched the official compiler in all of them. For
example, Blood reads a left operand `ctx[i]` after the right operand, which the lowering
reproduces.

## Layout

| Path                                               | Content                                             |
| -------------------------------------------------- | --------------------------------------------------- |
| [jit/src/frontend](jit/src/frontend)               | Lexer, parser, type checks and lowering             |
| [jit/src/compiler](jit/src/compiler)               | Core language, code generator, certificates         |
| [jit/src/runtime](jit/src/runtime)                 | Executable memory and the call into the code        |
| [cli/src](cli/src)                                 | Command line and generator for random programs      |
| [proof](proof)                                     | Lean model, compiler, proof and certificate checker |
| [scripts/certificates.py](scripts/certificates.py) | Checks of changed machine code and recorded runs    |
| [scripts/differential.sh](scripts/differential.sh) | Comparison with the official compiler               |
| [scripts/limits.sh](scripts/limits.sh)             | Certificates at the limits of the JIT               |
| [scripts/acceptance.sh](scripts/acceptance.sh)     | Programs that both compilers have to refuse         |
| [verify.yml](.github/workflows/verify.yml)         | All checks on GitHub for changes of the code        |

A change to the generated code belongs in
[Compile.lean](proof/BloodJit/Compile.lean) and
[codegen.blood](jit/src/compiler/codegen.blood) together.

## License

jit-blood is released under the [MIT License](LICENSE). The adapted Rattle definitions in
[CrossCheck.lean](proof/BloodJit/CrossCheck.lean) are licensed under the
[Apache License 2.0](licenses/rattle-LICENSE.txt). See the
[third-party notices](THIRD-PARTY-NOTICES.md) for Blood and Rattle.
