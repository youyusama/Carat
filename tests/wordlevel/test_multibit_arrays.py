"""Reproduce the 60 two-bit array fixtures used for representative-slot checks."""

import argparse
from itertools import product
from pathlib import Path
import random
import re
import tempfile

from cli_checks import MODES, bounded, run


def write(array, index, value):
    return array[:index] + (value,) + array[index + 1:]


def generate(seed):
    rng = random.Random(seed)
    lines = ["1 sort bitvec 1", "2 sort bitvec 2", "3 sort array 2 2"]

    def add(text):
        n = len(lines) + 1
        lines.append(f"{n} {text}")
        return n

    zero, one, three = add("zero 2"), add("one 2"), add("ones 2")
    false = add("zero 1")
    x = add("input 2 x")
    t = add("state 2 t")
    terminal = add("state 1 terminal")
    a = add("state 3 a")
    init = rng.randrange(3)
    add(f"init 2 {t} {zero}")
    add(f"init 1 {terminal} {false}")
    add(f"init 3 {a} {zero}")
    initial = [a, one, add(f"write 3 {a} {zero} {one}")][init]
    b = add("state 3 b")
    add(f"init 3 {b} {initial}")
    last = add(f"eq 1 {t} {three}")
    inc = add(f"inc 2 {t}")
    add(f"constraint -{terminal}")
    j = add(f"read 2 {a} {x}")
    u = add(f"read 2 {b} {j}")
    y = add(f"xor 2 {t} {x}")
    indices = [rng.randrange(7) for _ in range(4)]
    choices = [t, x, j, u, y, one, zero]
    v0, v1, v2, v3 = [choices[i] for i in indices]
    c = add(f"write 3 {a} {x} {v0}")
    c = add(f"write 3 {c} {j} {v1}")
    d = add(f"write 3 {b} {j} {v2}")
    d = add(f"write 3 {d} {x} {v3}")
    equal = add(f"eq 1 {a} {b}")
    updated_equal = add(f"eq 1 {c} {d}")
    scalar_equal = add(f"eq 1 {u} {y}")
    states = [a, b, c, d]
    left, right = rng.randrange(4), rng.randrange(4)
    an = add(f"ite 3 {equal} {c} {states[left]}")
    bn = add(f"ite 3 {updated_equal} {states[right]} {d}")
    prop = seed % 3
    term = [equal, updated_equal, scalar_equal][prop]
    bad = add(f"and 1 {last} {-term if seed % 2 else term}")
    add(f"next 2 {t} {inc}")
    add(f"next 1 {terminal} {last}")
    add(f"next 3 {a} {an}")
    add(f"next 3 {b} {bn}")
    add(f"bad {bad}")

    # Exhaust all four inputs at every reachable state. The terminal latch
    # rules out all later frames, and the bad condition is enabled only at 3.
    zeros = (0, 0, 0, 0)
    reachable = {(zeros, [zeros, (1, 1, 1, 1), (1, 0, 0, 0)][init])}
    model = "\n".join(lines) + "\n"
    for time in range(4):
        following = set()
        for (a, b), x in product(reachable, range(4)):
            j = a[x]
            u, y = b[j], time ^ x
            choices = [time, x, j, u, y, 1, 0]
            v0, v1, v2, v3 = [choices[i] for i in indices]
            c = write(write(a, x, v0), j, v1)
            d = write(write(b, j, v2), x, v3)
            states = [a, b, c, d]
            following.add((c if a == b else states[left], states[right] if c == d else d))
            if time == 3 and [a == b, c == d, u == y][prop] != bool(seed % 2):
                return model, 3
        reachable = following
    return model, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--ic3", action="store_true", help="also run the 480 IC3 configurations")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    unsafe = 0
    with tempfile.TemporaryDirectory(prefix="array-multi-") as directory:
        for seed in range(60):
            model, depth = generate(seed)
            path = Path(directory) / f"multi{seed}.btor2"
            path.write_text(model)
            bounded(binary, path, depth, 3)
            unsafe += depth is not None
            if args.ic3:
                policy = ([], ["--wl-equality-selection=earliest"], ["--wl-no-early-expand"], [])[seed % 4]
                for mode, resize in product(MODES, ([], ["--wl-no-package-resize"])):
                    expected = "Safe" if depth is None else "Unsafe"
                    log = run(binary, path, expected, "-a", "ic3", "--wl-validate-aig-trace",
                              "--wl-coverage=" + mode, *policy, *resize, timeout=120)
                    if depth is not None:
                        assert re.search(r"(SourceIR Verify|concrete replay confirmed) at depth 3\b", log), (seed, log)
    print(f"PASS 60 multi-bit array models, {unsafe} counterexamples at depth 3, IC3={args.ic3}")


if __name__ == "__main__":
    main()
