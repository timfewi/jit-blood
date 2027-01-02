# jit-blood

A JIT compiler for a subset of Blood, written in Blood, with a Lean 4 proof of its x86-64
code generator. The [README](README.md) describes the use, the supported language, what is
proven and what is not. The planned use is running code that a language model writes.

## Layout

- `jit` is the library. The lexer and parser in `jit/src/frontend` check a source file and
  lower it to the core language in `jit/src/compiler/ir.blood`, a flat arena in which
  children precede their parents. `jit/src/frontend/text.blood` has the layout of texts and
  the functions of `std.bytes`, written in the supported language. `codegen.blood` emits one
  image per entry function, and `jit/src/runtime/memory.blood` maps and runs it.
- `cli` holds the command line and `fuzz.blood`, the generator for random programs.
- `proof` holds the Lean model, the verified compiler, the proof and the certificate checker.
- `scripts/differential.sh` compares the JIT with the official compiler and the Lean
  interpreter. `scripts/limits.sh` tests programs at the limits. `scripts/acceptance.sh`
  checks that the JIT refuses the programs in `tests/refused`, which official Blood refuses.
- `tests/order` holds fixed cases for the order of evaluation, `tests/texts` those for texts,
  `tests/numbers` those for arithmetic and control flow, `tests/options`, `tests/errors`,
  `tests/literals` and `tests/lists` those for these values, `tests/textlists` those for lists
  of texts, `tests/maps` those for maps, `tests/hosts` those for host and entry functions that
  can fail, `tests/builds` those for programs that build texts, `tests/structs` those for
  structs and `mut` parameters, `tests/enums` those for enums, `tests/matches` those for
  `match` with numbers, `bool` and strings, and `tests/places` those for the lines of traps.
- `proof/BloodJit/CrossCheck.lean` compares the machine model with definitions copied from
  the Rattle repository. Their license is in `licenses`.

## Rules for changes

- `codegen.blood` and `proof/BloodJit/Compile.lean` specify the same bytes. Change both
  together and run `just prove` and `just differential`.
- The runtime has to keep the contract `HostCall` in `proof/BloodJit/Main.lean`. Offsets of
  the control block and the entry points appear in both.
- Generated code never calls the host. A host call saves the state in the control block and
  leaves through the normal return. The runtime enters again with the answer.
- The proof uses only Lean's three standard axioms and no `sorry`. `proof/Audit.lean`
  enforces this. List new main theorems there.
- `certificate.blood` and `proof/Certify.lean` share a text format. Raise its version with
  every change of the format.
- The JIT may refuse more than Blood, but never accept what Blood refuses. An accepted
  program has to behave like in official Blood, including the order of evaluation and the
  kind of trap. Check doubtful cases with the official compiler and add them to the group of
  fixed cases that they belong to, with a line each in `runs.txt` and `main.blood` and the new
  count in `scripts/differential.sh`.
- Add programs that official Blood refuses to `tests/refused/programs.txt`, with `<NAME>` for
  the namespace and `<CR>` for a carriage return. Read the messages of both compilers: each
  has to refuse the program for the reason that the case is about. `scripts/acceptance.sh`
  compares them with `messages.txt` in the same directory, which gets a line for each program.
- Every node of a source needs the place where its expression starts, and those of the library
  have none, see `Program.places`. `scripts/differential.sh` compares the line of each trap with
  official Blood.
- Hostile sources must not exhaust the host. Keep the limits on size, nesting and scope.
- Update the README when the language, the proven statement or its assumptions change.

## Working with Blood

Blood is newer than most training data. Load the `blood` skill before editing `.blood`
files, or run `blood guide` and `blood guide std`. Both match the pinned compiler. The
version is pinned in `workspace.blood` and `flake.nix`. Change both together, then link
the skill of the new compiler to the agents. A checkout can have the local recipe
`just skills` for that.

## Checks

Run `just` for a list of the recipes. Use `just test` while editing and `just check` before
handing off. `just verify` runs both stages of CI and belongs before every release and merge.
`just verify-lean` builds the proof and checker, runs the axiom audit and replays the
proof in a fresh Lean kernel environment. `just verify-tests` includes `just check`,
release tests, builds, certificate mutations, the limits, the refused programs, the
comparison and the flake check.
`nix develop` provides all tools for them. A checkout can have a pre-commit hook in `.githooks`
that runs `just check` and enters that shell by itself. Do not bypass it. The repository does
not contain it, and a linked worktree has no such directory. Run `just check` there by hand.

GitHub runs both stages on Ubuntu 26.04 for every pull request. One that changes only Markdown files,
`LICENSE`, texts in `licenses`, `.editorconfig` or `.gitignore` passes without the checks. A
push to `main` runs only if `proof`, `flake.nix` or `flake.lock` changed, to fill the cache of
the built proof. `main` is protected: it only takes commits that are up to date with it and have
a green run of the job `verify`, also from administrators. Open a pull request for every change.
Keep the name of the job, because the protection refers to it. The list of files without checks
is in `.github/workflows/verify.yml`. Add only files there that no check, script or source
reads.
