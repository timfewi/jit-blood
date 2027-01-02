"""Check the Lean executable against a real JIT image and damaged copies of it."""

from itertools import zip_longest
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
jit = root / "build/jit-blood"
checker = root / "proof/.lake/build/bin/certify"


def check(work, files, status, stdout, stderr):
    result = run([checker, *files], cwd=work, capture_output=True, text=True, check=False, timeout=60)
    if result.returncode != status:
        raise SystemExit(
            f"{files[0]}: expected exit {status}, got {result.returncode}\n"
            f"{result.stdout[:500]}{result.stderr[:500]}"
        )
    for stream, wanted, found in (("stdout", stdout, result.stdout), ("stderr", stderr, result.stderr)):
        for expected, actual in zip_longest(wanted.splitlines(True), found.splitlines(True)):
            if expected != actual:
                raise SystemExit(f"{files[0]}: {stream}: expected {expected!r}, got {actual!r}")


def test(work):
    (work / "main.blood").write_text("fn main(d: [u8], n: u64) -> u64 { step(step(d[n].to_u64())) }\n")
    (work / "host.blood").write_text("fn step(n: u64) -> u64 { n + 1 }\n")
    (work / "context").write_bytes(b"\x01\x02")
    args = [jit, "certificate", "main.blood", "1", "--host", "host.blood", "--context", "context"]
    args += ["--fuel", "2", "--depth", "5", "--observe"]
    result = run(args, cwd=work, capture_output=True, text=True, check=True, timeout=30)
    program, rest = result.stdout.split("\ncode ")
    hex_code, trace = rest.split("\n", 1)
    code = bytes.fromhex(hex_code)
    expected = "run 2 5 0102 1\nask 1 0 2\nanswer 3\nask 0 0 3\nanswer 4\nend 0 4 0\n"
    if result.stderr or not code or trace != expected:
        raise SystemExit(f"unexpected certificate: {trace!r}, stderr: {result.stderr!r}")

    size = len(code)
    (work / "good").write_text(result.stdout)
    success = f"certified good: {size} bytes, 1 runs\n"
    check(work, ["good"], 0, success, "")
    (work / "multiple").write_text(result.stdout + "run 1 5 0102 1\nask 0 0 2\nanswer 3\nend 5 0 0\n")
    check(work, ["multiple"], 0, f"certified multiple: {size} bytes, 2 runs\n", "")

    for bit in range(8):
        files = []
        errors = []
        for offset, byte in enumerate(code):
            name = f"byte-{offset}-bit-{bit}"
            changed = code[:offset] + bytes([byte ^ (1 << bit)]) + code[offset + 1 :]
            (work / name).write_text(f"{program}\ncode {changed.hex()}\n{trace}")
            files.append(name)
            errors.append(f"rejected {name}: code differs at byte {offset}\n")
        check(work, files, 1, "", "".join(errors))

    def reject(name, old, new, reason):
        if result.stdout.count(old) != 1:
            raise SystemExit(f"{name}: expected exactly one {old!r}")
        (work / name).write_text(result.stdout.replace(old, new))
        check(work, [name], 1, "", f"rejected {name}: {reason}\n")

    reject("short", hex_code, hex_code[:-2], f"the verified compiler needs {size} bytes, found {size - 1}")
    reject("long", hex_code, hex_code + "00", f"the verified compiler needs {size} bytes, found {size + 1}")
    reject("odd", hex_code, hex_code[:-1], "odd number of hex digits")
    reject("entry", "entry 0", "entry 1", "the verified compiler refuses this program")
    reject("variable", "var 0", "var 1", "the program is not well-formed")
    reject("order", "answer 3\n", "", "the records of a run are out of order")
    reject("unfinished", "end 0 4 0\n", "", "a run has no end")
    reject("overflow", "answer 4", f"answer {2**64}", f"{2**64} exceeds 64 bits")

    def ask(value, fuel):
        return f"BloodJit.Outcome.ask 0x0000000000000000#64 [0x{value:016x}#64] 0x{fuel:016x}#64"

    first = f"request 1: the machine reported {ask(2, 1)}, the interpreter {ask(1, 1)}"
    reject("changed-context", "0102 1", "0101 1", first)
    reject("argument", "0102 1", "0102 0", first)
    wrong = f"request 1: the machine reported {ask(1, 1)}, the interpreter {ask(2, 1)}"
    reject("request", "ask 1 0 2", "ask 1 0 1", wrong)
    second = f"request 2: the machine reported {ask(3, 0)}, the interpreter {ask(2, 0)}"
    reject("first-answer", "answer 3", "answer 2", second)

    mismatch = "the machine reported (0, (5, 0)), the interpreter (0, (4, 0))"
    reject("value", "end 0 4 0", "end 0 5 0", mismatch)
    reject("fuel", "end 0 4 0", "end 0 4 1", "the machine reported (0, (4, 1)), the interpreter (0, (4, 0))")
    reject("trap", "end 0 4 0", "end 4 0 0", "the machine reported (4, (0, 0)), the interpreter (0, (4, 0))")
    reject("answer", "answer 4", "answer 5", "the machine reported (0, (4, 0)), the interpreter (0, (5, 0))")
    reject("second-run", trace, trace + trace.replace("end 0 4", "end 0 5"), mismatch)
    check(work, ["good", "value", "good"], 1, success * 2, f"rejected value: {mismatch}\n")
    print(f"certificates: rejected all {8 * size} single-bit changes and invalid records")


with TemporaryDirectory(dir=root / "build") as directory:
    test(Path(directory))
