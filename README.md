# jit-blood

A JIT compiler for [Blood](https://github.com/anomalyco/blood), written in Blood.
It turns `.blood` source into x86-64 machine code in memory and calls it, without a
C shim, an assembler or LLVM. The code generator is specified in Lean 4 and proven
correct down to the bytes. The planned use is running code that a language model
writes at run time, so the proof also covers termination and memory containment. Such a
program can call functions of its host, for example to ask a model about a part of its
context.

## Use

`nix develop` provides Blood 0.0.26, Clang and Lean 4.37.1. The machine code needs
Linux on x86-64.

```sh
mkdir -p build
blood build jit_blood_cli.main -o build/jit-blood
build/jit-blood run examples/primes.blood 30000 --time
build/jit-blood run examples/count_lines.blood 7 --context README.md
build/jit-blood run examples/best_part.blood 500 --context README.md --host examples/best_part_host.blood
```

Check the proof, certify a program and compare random programs with the official
compiler:

```sh
(cd proof && lake build)
build/jit-blood certificate examples/primes.blood 100 --observe > build/primes.cert
proof/.lake/build/bin/certify build/primes.cert
blood build jit_blood_cli.fuzz.main -o build/fuzz
scripts/differential.sh
scripts/limits.sh
```

`run` takes the arguments of the entry function. `--entry NAME` selects another
function than `main`, `--context FILE` fills the `[u8]` parameter, and `--fuel`, `--depth`
and `--stack` set the limits. `--host FILE` names a second source file whose functions the
program can call, and `--trace` reports each call with its answer. The exit code is 0 for a
result, 101 for a trap like in compiled Blood programs, and 2 for a refused program, which
never runs. It is 1 if the run breaks off because a function of the host cannot run, or if
the output cannot be written.

The [library](jit) is a package of its own. From Blood, compile once and run many times:

```blood
let module = jit_blood.lower(source)?
let loaded = jit_blood.load(module.image("main")?, depth, stack_bytes)?
defer jit_blood.release(move loaded)?
let report = loaded.run([7], context, fuel)?
```

A program can also call functions that only its host has. `lower_with` gets their names and
types, and `run_with` a closure that answers each call:

```blood
let ask = jit_blood.HostFunction { name: "ask", parameters: [.U64, .U64], result: .U64 }
let module = jit_blood.lower_with(source, [ask])?
let loaded = jit_blood.load(module.image("main")?, depth, stack_bytes)?
defer jit_blood.release(move loaded)?
let report = loaded.run_with([7], context, fuel) { request =>
    rate(context, request.arguments[0], request.arguments[1])?
}?
```

The closure is ordinary Blood. It can use services, take its time, or end the run with a
failure of its own. The program is suspended meanwhile, and no generated code is active.
Host functions take and return numbers and booleans. Text stays on the side of the host,
which can hand out numbers for it.

Blood never lets a package from outside the workspace use raw memory, so the library cannot
be a `.Git` dependency. Add this repository to your own, for example with
`git submodule add https://github.com/timfewi/jit-blood`, and make its library a member:

```blood
Workspace {
    members: ["app", "jit-blood/jit"]
    toolchain: "0.0.26"
}
```

The caller holds `needs { jit_blood.Memory, jit_blood.Code, std.Unsafe }`. Its package
declares `ffi: Ffi {}` and `Dep { name: "jit_blood", allow_ffi: true }`, as in
[cli/package.blood](cli/package.blood). See [the command line](cli/src/main.blood).

## Supported language

The JIT accepts a subset of Blood and refuses everything else with line, column and
reason. A refused program never runs. Limits on source size (1 MiB), nesting, operators
per expression, parameters and variables in scope keep hostile sources from exhausting
the host. The largest sources measured so far needed less than 0.5 seconds and 280 MB to
compile. A host with less memory should accept shorter sources. The thread that compiles
needs 1 MiB of native stack.

Running needs memory of its own. Every nested call takes a frame, so a small recursive
program can fill `8 * (arity + frame * (depth + 1))` bytes of stack. `load` refuses a depth
that needs more than the host allows. `run` allows 256 MiB unless `--stack` says otherwise.

- Types `u64`, `u8`, `bool` and one read-only context passed as `[u8]`, used as
  `ctx[i]` and `ctx.len()`
- Calls of host functions with `u64`, `u8` and `bool` values, or without a result
- Functions with recursion, literal constants, `let`, assignments, `if` as statement
  and value, `while`, `loop`, `for` over `a..b` and `a..=b`, `break`, `continue`,
  `return`
- All integer, comparison and logic operators with Blood's traps, `.to_u64()`,
  `.to_u8()`, `std.u64.MAX`

There are no strings, structs, enums, signed or floating-point numbers, heap values,
effects or imports yet. A file with `test` blocks is refused as well, because the JIT could
not check them.

Fuel bounds work, not time. Each call costs one unit, also that of a host function, and so
does each start of a loop pass, before its condition is checked. A `while` or `for`
therefore pays once more for the check that ends it, and `while false { }` needs one unit.
The host's call of the entry function is free. `Image.fuel_for(code_bytes)` returns fuel
that keeps every run within a budget of executed code bytes, without the work of the host.
It is a conservative estimate and returns nothing if the budget may not cover the start of
a run. `run` derives its default from a budget of 10^11 bytes.

## What is proven

`BloodJit.jit_correct` in [proof/BloodJit/Main.lean](proof/BloodJit/Main.lean) covers the
bytes returned by the verified compiler `assemble`. It assumes a well-formed program that
`assemble` accepts and a host that keeps the contract `HostCall`: matching argument count,
a filled control block, a stack of at least `arity + frame * (depth + 1)` words, an
aligned stack, and code, stack, context and the host's return address in separate memory
below address 2^47. The model has no page permissions, shadow stacks or indirect branch
tracking, so it also relies on the host for accessible memory, for a thread without these
two protections and for the final `ret` itself. Then, for all arguments, contexts, fuel
values and depths, execution from the first byte

1. reaches the one `ret` that leaves the generated code, so every program terminates
   within its fuel and depth,
2. leaves the one outcome of the reference interpreter in the control block: the value,
   the trap or a request to the host, and the remaining fuel,
3. restores all callee-saved registers, including the stack pointer, and
4. never reads or writes outside its stack region and the bounds-checked context.

A host call is no call out of the generated code. The program stores its state and leaves
through the same `ret`. The host reads the function and the arguments, writes its answer
into the control block and enters the code again. A program starts at the first byte, but
every answer enters at byte 306, `resumePos` in [Compile.lean](proof/BloodJit/Compile.lean).
Both entries take the address of the control block in `rdi`. The theorem holds for every list
of answers: after any number of them the code reports the next request or the end that the
interpreter reports for the same answers. A host that decides on each answer while the
program runs is therefore covered as well. `jit_resumes` adds that the program continues
from the state in which it waited. `requests_bounded` shows that every request costs at
least one unit of fuel, whatever the host answers, so fuel also limits the number of
requests. A request holds no argument count, because the host knows its own functions.
`jit_reports_exactly` shows that the control block and the arguments it points to then fit
one outcome only, provided that the program calls each function of the host with the
expected number of arguments. The
front end checks this against the signatures, and the certificate checker demands one number
per function.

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

The theorem is about `assemble` in Lean. The Blood code generator is a second
implementation of the same function, and it is not verified itself. The link is a
certificate per program: `jit-blood certificate` writes the lowered program and the
emitted bytes, and [Certify.lean](proof/Certify.lean) accepts them only if they equal the
verified compiler's output. `--observe` adds a recorded run with all requests and answers,
which the checker replays in the reference interpreter, once for each request. That takes
far longer than the run itself, so choose a small `--fuel` for unknown programs. A replay
whose calls nest too deeply is rejected. `run` does not call the checker.

## What is not proven

- **Front end.** Lexer, parser, type checks and lowering are tested against the
  official compiler with random programs, not proven. The certificate starts at the
  lowered program.
- **Processor model.** [X86.lean](proof/BloodJit/X86.lean) models the instructions used
  here. It is trusted, as are Lean, the CPU, the kernel and the Blood compiler.
- **Host side.** Mapping memory, filling the control block, the indirect call and the loop
  that answers requests are tested. Fresh mappings keep code, stack and context apart. The
  model has no signals: a handler that interrupts the code writes below the stack pointer,
  where the generated code keeps no live data. Below the proven stack region lie 64 KiB
  for such handlers and a guard page.
- **Time.** The work per fuel unit is bounded by the largest function. `fuel_for` relies on
  this argument, which has no machine-checked proof. Side channels are not covered.
- **Shadow stacks.** The runtime refuses threads with user-mode shadow stacks, because a
  trap or a request leaves nested calls without returning from them. Indirect branch
  tracking needs no refusal: the runtime enters through small stubs that start with
  `endbr64` and jump to the proven code, which has no indirect branches.

The order of evaluation is tested as well. Random programs contain operands that trap,
assign variables, return or leave a loop, and [fixed cases](tests/order/cases.blood) let
two operands compete. Both also call functions of a host file, which the official compiler
compiles as a part of the program. A second official build traces these calls, and their
order and arguments have to match the requests of the JIT. The JIT has matched the official
compiler in all of them. For example, Blood reads a left operand `ctx[i]` after the right operand, which the
lowering reproduces.

## Layout

| Path                                               | Content                                             |
| -------------------------------------------------- | --------------------------------------------------- |
| [jit/src/frontend](jit/src/frontend)               | Lexer, parser, type checks and lowering             |
| [jit/src/compiler](jit/src/compiler)               | Core language, code generator, certificates         |
| [jit/src/runtime](jit/src/runtime)                 | Executable memory and the call into the code        |
| [cli/src](cli/src)                                 | Command line and generator for random programs      |
| [proof](proof)                                     | Lean model, compiler, proof and certificate checker |
| [scripts/differential.sh](scripts/differential.sh) | Comparison with the official compiler               |
| [scripts/limits.sh](scripts/limits.sh)             | Certificates at the limits of the JIT               |

A change to the generated code belongs in
[Compile.lean](proof/BloodJit/Compile.lean) and
[codegen.blood](jit/src/compiler/codegen.blood) together.

## License

[MIT](LICENSE)
