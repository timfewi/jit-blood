set shell := ["bash", "-euo", "pipefail", "-c"]
set positional-arguments

# The largest programs need more than the default of 30 s on a busy machine.
export BLOOD_TEST_TIMEOUT_MS := "120000"

import? '.githooks/local.just'

[private]
default:
    @printf '%s  ·  just <recipe>\n' "${PWD##*/}"
    @just --list --unsorted --list-heading ''

# ── Development ───────────────────────────────────────────────────────────────

# Run the program; forwards arguments to it.
[group('Development')]
start *args:
    @blood --frozen run jit_blood_cli.main -- "$@"

# Run Blood tests; accepts targets and filters such as -k TEXT.
[group('Development')]
test *args:
    @blood --frozen test "$@"

# Build build/jit-blood and the program generator build/fuzz.
[group('Development')]
build:
    @mkdir -p build
    @blood --frozen build jit_blood_cli.main -o build/jit-blood
    @blood --frozen build jit_blood_cli.fuzz.main -o build/fuzz

# Check the Lean proof with its axioms and build the certificate checker.
[group('Development')]
prove:
    @cd proof && lake build

# Compile and run a program, then certify its machine code.
[group('Development')]
certify file *args: build prove
    @certificate=$(mktemp build/certificate.XXXXXX); trap 'rm "$certificate"' EXIT; \
        build/jit-blood certificate "$1" --observe "${@:2}" >"$certificate"; \
        proof/.lake/build/bin/certify "$certificate"

# Check that the Lean executable rejects changed bytes and inconsistent runs.
[group('Development')]
certificates: build prove
    @python3 scripts/certificates.py

# Compare random programs with the official compiler and the Lean interpreter.
[group('Development')]
differential first='1' groups='16': build prove
    @scripts/differential.sh "$1" "$2"

# Certify programs at the size, depth and stack limits.
[group('Development')]
limits: build prove
    @scripts/limits.sh

# Check that the JIT refuses programs that official Blood refuses.
[group('Development')]
acceptance: build
    @scripts/acceptance.sh

# ── Checks ────────────────────────────────────────────────────────────────────

# Check, lint and test the workspace.
[group('Checks')]
check:
    @blood --frozen check
    @blood --frozen lint
    @blood --frozen test

# Audit the axioms and replay the proof in the Lean kernel even on a cache hit.
[group('Checks')]
verify-lean: prove
    @cd proof && lake env lean -DautoImplicit=false Audit.lean
    @cd proof && lake env leanchecker --verbose --fresh Certify

# Test both builds, the certificate checker, limits and agreement with Blood.
[group('Checks')]
verify-tests: check
    @blood --frozen test --release
    @just certificates limits acceptance differential
    @nix flake check --no-write-lock-file .

# Run both stages of CI.
[group('Checks')]
verify: verify-lean verify-tests
