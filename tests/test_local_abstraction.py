"""Exercise local refinement and concrete trace recovery in IC3 and FCAR."""
from pathlib import Path
import subprocess
import sys
import tempfile

binary, algorithm = sys.argv[1:]
name = algorithm.upper()


def check(model, expected, *flags):
    result = subprocess.run(
        [binary, "-a", algorithm, "-v", "1", "-w", str(model.parent) + "/",
         *flags, model], capture_output=True, text=True, check=True, timeout=15)
    assert result.stdout.splitlines()[-1] == expected, result.stdout
    assert "empty selector core" not in result.stdout
    return result.stdout


with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    # Bad is an input allowed only in an unreachable state. Omitting the
    # constraint produces the empty cube, which intersects the initial state.
    guard = work / "guard.aag"
    guard.write_text("aag 3 1 1 0 1 1 1\n2\n4 4 0\n2\n7\n6 5 2\n")
    log = check(guard, "Safe", "--eq", "0", "--abstr-constr")
    assert f"{name} refine: depth=0 constraints=1" in log
    assert (work / "guard.w.aig").is_file()

    # q' = !c and c = (i -> q). The two roles must remain independent.
    # At depth zero the core can restore c without restoring the latch link.
    shared = work / "shared.aag"
    shared.write_text("aag 3 1 1 0 1 1 1\n2\n4 6 0\n2\n7\n6 5 2\n")
    log = check(shared, "Safe", "--eq", "0", "--abstr-constr")
    assert f"{name} concrete: constraints=0/1 transitions=1/1" in log, log
    log = check(shared, "Safe", "--eq", "0", "--abstr-trans")
    assert f"{name} concrete: constraints=1/1 transitions=0/1" in log, log
    log = check(shared, "Safe", "--eq", "0", "--abstr-constr", "--abstr-trans")
    assert f"{name} refine: depth=0 constraints=1 drivers=0" in log, log
    assert f"{name} concrete: constraints=1/1 transitions=0/1" in log, log

    # The bad signal stays concrete when it also drives a latch.
    loop = work / "loop.aag"
    loop.write_text("aag 1 0 1 0 0 1\n2 2 0\n2\n")
    log = check(loop, "Safe", "--eq", "0", "--abstr-trans")
    assert f"{name} concrete: constraints=0/0 transitions=1/1" in log, log

    for invalid in (["-a", "bcar"], ["-a", algorithm, "--is"], ["-a", algorithm, "-s", "kissat"]):
        result = subprocess.run([binary, *invalid, "--abstr-trans", guard],
                                capture_output=True, text=True, timeout=15)
        assert result.returncode and "--abstr-trans" in result.stderr, result

    # x' = i, y' = !y, c = !(x & y), bad = x | y. A candidate with x=1
    # is spurious at depth one, but x=0, y=1 is a real violation there.
    alternate = work / "alternate.aag"
    alternate.write_text("aag 5 1 2 0 2 1 1\n2\n4 2 0\n6 7 0\n11\n9\n8 6 4\n10 7 5\n")
    log = check(alternate, "Unsafe", "--eq", "0", "--abstr-constr", "--abstr-trans")
    assert "refine:" not in log and f"{name} concrete counterexample: depth=1" in log, log
    assert (work / "alternate.cex").read_text().splitlines()[2:4] == ["00", "0"]

    # a' = i, b' = j, c' = b, with j -> a. The first violation of !c
    # requires i at step zero and j at step one.
    mixed = work / "mixed.aag"
    mixed.write_text("aag 6 2 3 0 1 1 1\n2\n4\n6 2 0\n8 4 0\n10 8 0\n10\n13\n12 7 4\n")
    for flags in ([], ["--abstr-constr"], ["--abstr-trans"], ["--abstr-constr", "--abstr-trans"]):
        path = work / "mixed.cex"
        log = check(mixed, "Unsafe", "--eq", "0", *flags)
        if not flags:
            assert "refine:" not in log and "concrete:" not in log
        else:
            assert log.count(f"{name} refine:") >= len(flags), log
            if "--abstr-trans" in flags:
                assert f"{name} concrete counterexample: depth=3" in log, log
        trace = path.read_text().splitlines()
        assert trace[:3] == ["1", "b0", "000"] and len(trace) == 8
        assert trace[3][0] == trace[4][1] == "1"
        path.unlink()
        check(guard, "Safe", "--eq", "0", "--bp", "--nosd", "--all", *flags)

    # x' = i, y' = x, z' = y, bad = y | z. Excluding all depth-one paths
    # requires both drivers, even when the candidate cube selects just y or z.
    pipe = work / "pipe.aag"
    pipe.write_text("aag 5 1 3 0 1 1\n2\n4 2 0\n6 4 0\n8 6 0\n11\n10 9 7\n")
    log = check(pipe, "Unsafe", "--eq", "0", "--abstr-trans")
    assert f"{name} refine: depth=1 constraints=0 drivers=2" in log, log
    inputs = (work / "pipe.cex").read_text().splitlines()[3:-1]
    x = y = z = "0"
    for bit in inputs[:-1]:
        x, y, z = bit, x, y
    assert y == "1" or z == "1", inputs

    # The old paths have to be discarded after each refinement, including
    # FCAR's saved states across restarts and frame changes.
    chain = work / "chain.aag"
    chain.write_text("""aag 14 4 7 0 3 1 3
2
4
6
8
10 2 0
12 4 0
14 12 0
16 6 0
18 16 0
20 8 0
22 20 0
22
25
27
29
24 11 4
26 15 6
28 19 8
""")
    extra = ["--restart", "--restart_threshold", "1"] if algorithm == "fcar" else []
    log = check(chain, "Unsafe", "--abstr-constr", "--abstr-trans", "--eq", "0",
                "--bp", "--nosd", "--all", "--all_threshold", "1", *extra)
    assert log.count(f"{name} refine:") >= 2 and f"{name} concrete counterexample: depth=7" in log, log
    trace = (work / "chain.cex").read_text().splitlines()
    assert all(trace[3 + step][bit] == "1" for bit, step in enumerate((0, 1, 3, 5))), trace

    # With this seed a longer candidate precedes the depth-two violation.
    # No legal step three exists, so its constraint must not leak backwards.
    shorter = work / "shorter.btor2"
    shorter.write_text("""1 sort bitvec 1
2 sort bitvec 4
3 constd 2 11
4 one 2
5 state 2
6 state 2
7 init 2 5 3
8 init 2 6 4
9 add 2 5 4
10 sub 2 6 9
11 next 2 5 9
12 next 2 6 10
13 constd 2 8
14 eq 1 6 13
15 constd 2 14
16 neq 1 5 15
17 constraint 16
18 bad 14
""")
    log = check(shorter, "Unsafe", "--abstr-trans", "--seed", "20")
    assert f"{name} refine: depth=3" in log and f"{name} concrete counterexample: depth=2" in log, log
    simulator = Path(__file__).resolve().parents[1] / "deps/btor2tools/build/bin/btorsim"
    subprocess.run([simulator, "-c", shorter, work / "shorter.btor2.cexb"], check=True, timeout=15)
