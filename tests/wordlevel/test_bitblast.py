"""Shared positive and inverted AIG roots, port ordering and witness recovery."""

from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

from cli_checks import bounded, run


BTORSIM = Path(__file__).resolve().parents[2] / "deps/btor2tools/build/bin/btorsim"

# seed is a state with an initial value and no next function. At later
# frames it is a free input. a and c start at seed + 1 and advance to
# seed + x. b is always their complement. Only a constraint uses ticket.
SHARED = """1 sort bitvec 1
2 sort bitvec 4
3 sort bitvec 8
4 one 2
5 constd 2 3
6 constd 2 5
7 constd 2 6
8 const 3 00111100
10 state 2 seed
11 init 2 10 4
12 add 2 10 4
13 state 2 a
14 init 2 13 12
15 state 2 b
16 init 2 15 -12
17 state 2 c
18 init 2 17 12
20 input 2 dead
21 input 2 x
22 input 3 ticket
23 add 2 10 21
24 next 2 13 23
25 next 2 15 -23
26 next 2 17 23
27 eq 1 22 8
28 constraint 27
29 redor 1 23
30 constraint 29
31 eq 1 13 5
32 eq 1 -15 17
33 eq 1 13 17
34 eq 1 10 6
35 eq 1 23 7
36 and 1 31 32
37 and 1 33 34
38 and 1 36 37
39 and 1 38 35
"""


# Matching two overlapping slices propagates new segment boundaries back
# through x. Equality forces all 16 bits to agree, contradicting both
# disequalities taken together.
OVERLAP = """1 sort bitvec 1
2 sort bitvec 16
3 sort bitvec 15
4 input 2 x
5 slice 3 4 14 0
6 slice 3 4 15 1
7 eq 1 5 6
8 zero 2
9 ones 2
10 neq 1 4 8
11 neq 1 4 9
12 and 1 10 11
13 and 1 12 7
14 bad 13
"""

# Node 8 is used both on its own and through a longer concatenation.
# The middle slice crosses the boundary of that shared subexpression.
CONCAT = """1 sort bitvec 1
2 sort bitvec 8
3 sort bitvec 16
4 sort bitvec 24
5 sort bitvec 32
6 input 2 x
7 input 2 y
8 concat 3 7 6
9 concat 4 6 8
10 concat 5 7 9
11 slice 3 10 23 8
12 concat 3 6 7
13 neq 1 11 12
14 slice 3 10 15 0
15 neq 1 8 14
16 or 1 13 15
17 bad 16
"""


# The common ITE at 8 joins both arms into one segment class. Comparing
# x with zero and y with all ones needs only one bit per input. Comparing
# x with both constants also needs a third possible value for x.
FEEDERS = """1 sort bitvec 1
2 sort bitvec 16
3 input 1 sel
4 input 2 x
5 input 2 y
6 zero 2
7 ones 2
8 ite 2 3 6 6
9 ite 2 3 4 8
10 ite 2 3 {other} 8
11 neq 1 9 6
12 neq 1 10 7
13 and 1 11 12
14 neq 1 5 7
15 constraint 14
16 bad 13
"""


def export(binary, model, *options):
    path = model.with_suffix(".aig")
    subprocess.run([binary, *options, "--wl-bitblast-only", path, model],
                   check=True, timeout=30)
    return path


def replay(binary, model, depth, *options):
    run(binary, model, "Unsafe", "-a", "bmc", "-k", str(depth), "-w", model.parent, *options)
    witness = model.with_suffix(".btor2.cexb")
    subprocess.run([BTORSIM, "-c", model, witness], check=True, timeout=30)


def check_feeders(binary, folder):
    for other, inputs in ((5, 3), (4, 4)):
        model = folder / f"feeders-{other}.btor2"
        model.write_text(FEEDERS.format(other=other))
        with export(binary, model).open("rb") as aig:
            header = aig.readline().split()
            assert int(header[2]) == inputs, (model, header)
        replay(binary, model, 0)


def check_export(binary, model, options, input_count):
    path = export(binary, model, *options)
    with path.open("rb") as aig:
        magic, *header = aig.readline().split()
        _, inputs, latches, outputs, _, bad, constraints = map(int, header)
        # 12 symbolic latch resets and 4 initial input pins, plus two assumptions.
        assert magic == b"aig" and (inputs, latches, outputs, bad, constraints) == (
            input_count, 13, 0, 1, 18), (options, header)
        next_bits = []
        for i in range(12):
            successor, reset = map(int, aig.readline().split())
            assert reset == 2 * (inputs + i + 1), (options, i, reset)
            next_bits.append(successor)
        assert next_bits[:4] == next_bits[8:] == [lit ^ 1 for lit in next_bits[4:8]]
        assert aig.readline().split() == [b"0", b"1"]  # initial-step latch
    run(binary, path, "Unsafe", "-a", "bmc", "-k", "1")


def check_shared(binary, folder, coi, resize):
    options = []
    if not coi:
        options.append("--wl-no-coi")
    if not resize:
        options.append("--wl-no-package-resize")
    model = folder / "shared.btor2"
    model.write_text(SHARED + "40 bad 39\n")
    # x and seed retain all four bits. Resizing reduces ticket to one bit
    # per constant run and the dead input (if retained) to two bits.
    inputs = 8 + (3 if resize else 8)
    if not coi:
        inputs += 2 if resize else 4
    check_export(binary, model, options, inputs)

    # Bad needs seed = 5, which is impossible initially. At depth one,
    # x must be 2 then 1. Replay checks the original BTOR2 input indices
    # after dropping dead, and the expansion of the split ticket bits.
    run(binary, model, "Unknown", "-a", "bmc", "-k", "0", *options)
    replay(binary, model, 1, *options)
    # MemoryBMC collects gates from the same API without building AIGER.
    bounded(binary, model, 1, 1, *options)

    # Negating the conjunction of an invariant and a constraint is safe.
    model.write_text(SHARED + "40 and 1 32 29\n41 bad -40\n")
    run(binary, model, "Safe", "-a", "ic3", *options)


if __name__ == "__main__":
    binary = Path(sys.argv[1]).resolve(strict=True)
    with tempfile.TemporaryDirectory() as folder:
        for name, text in (("overlap", OVERLAP), ("concat", CONCAT)):
            model = Path(folder) / f"{name}.btor2"
            model.write_text(text)
            run(binary, model, "Safe", "-a", "ic3")
        check_feeders(binary, Path(folder))
    for coi, resize in product((True, False), repeat=2):
        with tempfile.TemporaryDirectory() as folder:
            check_shared(binary, Path(folder), coi, resize)
    print("PASS overlapping slices, shared concat, feeder widths, shared roots and six witness replays")
