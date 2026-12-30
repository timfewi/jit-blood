set shell := ["bash", "-euo", "pipefail", "-c"]
set positional-arguments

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

# Compare random programs with the official compiler and the Lean interpreter.
[group('Development')]
differential first='1' groups='16': build prove
    @scripts/differential.sh "$1" "$2"

# Certify programs at the size, depth and stack limits.
[group('Development')]
limits: build prove
    @scripts/limits.sh

# ── Checks ────────────────────────────────────────────────────────────────────

# Check, lint and test the workspace.
[group('Checks')]
check *args:
    @if [[ -f .githooks/local.just ]]; then exec just local-check "$@"; fi; \
        if (( $# )); then echo "Usage: just check" >&2; exit 2; fi; \
        blood --frozen check && blood --frozen lint && blood --frozen test

# Include release tests, builds, proof, differential and limit tests.
[group('Checks')]
verify *args:
    @if [[ -f .githooks/local.just ]]; then exec just local-verify "$@"; fi; \
        if (( $# )); then echo "Usage: just verify" >&2; exit 2; fi; \
        just check && blood --frozen test --release && just limits differential && nix flake check --no-write-lock-file .
