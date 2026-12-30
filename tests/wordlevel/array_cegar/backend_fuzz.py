#!/usr/bin/env python3
"""Cross-check array backends against exhaustive finite-state reachability.

The default range [310, 660) includes the 19 BCAR regressions with no legal
initial valuation. Reproduce the additional review runs with

    python3 backend_fuzz.py /path/to/carat --suite ic3-kissat --start 0 --stop 360
    python3 backend_fuzz.py /path/to/carat --suite fcar --start 0 --stop 180
    python3 backend_fuzz.py /path/to/carat --suite sat --start 310 --stop 350
    python3 backend_fuzz.py /path/to/carat --suite mixed --start 0 --stop 180

Use --suite bcar-sat on the default range to check BCAR with each incremental
SAT solver. A failed initial bad query must not constrain later queries.
"""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import re
import subprocess
import tempfile

from differential import Model


def generate(seed):
    """Keep random draws and node creation order stable for regression seeds."""
    rng = random.Random(seed)
    pick = rng.choice
    m = Model()
    z, one = m.zero, m.one
    i = m.state(pick([None, z, one]), array=False)
    a = m.state(pick([None, z, one]))
    b = m.state(pick([None, a, m("write", a, -i, z), z, one]))
    r = m("read", b, i)
    j = m.state(pick([None, z, one, r, m("eq", a, b)]), array=False)
    c = m.state(pick([a, b, m("ite", r, a, b), m("write", b, -i, j)]))
    u, v, w = m("input", array=True), m("input"), m("input")
    arrays = [a, b, c, u]
    bits = [i, j, r, v, w, m("eq", a, b), m("neq", c, b),
            m("read", a, w), m("read", c, -w)]

    def bit():
        return pick([1, -1]) * pick(bits)

    def array():
        return pick(arrays)

    for _ in range(rng.randrange(4, 16)):
        op = pick(("and", "or", "xor", "eq", "neq", "ite", "read", "write", "write", "select"))
        if op == "write":
            arrays.append(m(op, array(), bit(), bit()))
        elif op == "select":
            arrays.append(m("ite", bit(), array(), array()))
        elif op == "ite":
            bits.append(m(op, bit(), bit(), bit()))
        elif op == "read":
            bits.append(m(op, array(), bit()))
        elif op in ("eq", "neq"):
            bits.append(m(op, array(), array()))
        else:
            bits.append(m(op, bit(), bit()))

    # Omitting a next assignment gives a free successor at every step.
    if rng.random() > 0.3:
        m("next", i, bit())
    if rng.random() > 0.2:
        m("next", j, bit())
    for state in (a, b, c):
        if rng.random() > 0.15:
            m("next", state, pick([array(), m("write", array(), bit(), bit()),
                                   m("ite", bit(), array(), array())]))
    for _ in range(pick([0, 1, 1, 2])):
        m("constraint", pick([bit(), m("or", bit(), m(pick(["eq", "neq"]), array(), array())),
                              m("eq", array(), array()), m("xor", bit(), bit())]))
    bad = m(pick(["eq", "neq"]), array(), array())
    if rng.random() < 0.4:
        bad = m(pick(["and", "or", "xor"]), bad, bit())
    if rng.random() < 0.8:
        bad = m("and", bad, m.delay(one, pick([1, 2, 3])))
    m("bad", bad)
    return m


def configurations(seed, suite):
    mode = ("dc", "uc", "oc")[seed % 3]
    alternate = [f"--wl-coverage={mode}", "--wl-no-package-resize",
                 "--wl-no-coi", "--wl-no-early-expand"]
    validate = "--wl-validate-aig-trace"
    solvers = ("minicore", "cadical", "minisat")
    if suite == "backends":
        yield ["-a", "fcar"]
        yield ["-a", "bcar", *alternate]
        yield ["-a", "kind", "-k", "8"]
    elif suite == "bcar-sat":
        for solver in solvers:
            yield ["-a", "bcar", "-s", solver, *alternate, validate]
    elif suite == "sat":
        for algo in ("ic3", "fcar", "bmc", "kind"):
            for solver in solvers:
                args = ["-a", algo, "-s", solver, validate]
                if algo in ("bmc", "kind"):
                    args.extend(["-k", "5" if algo == "bmc" else "8"])
                yield args
    elif suite == "mixed":
        # Rotate the encoding and preprocessing independently of the solver.
        algorithms = ("fcar", "ic3", "bcar", "kind", "bmc")
        for j, (algo, solver) in enumerate(product(algorithms, ("cadical", "minisat", "minicore"))):
            coverage = ("dc", "gc", "uc", "oc")[(seed + j) % 4]
            args = ["-a", algo, "-s", solver, validate, f"--wl-coverage={coverage}"]
            if seed * j % 5 == 1:
                args.extend(["--wl-no-early-expand", "--wl-no-coi"])
            if seed % 3 == 0:
                args.append("--wl-no-package-resize")
            if seed % 2:
                args.append("--wl-no-array-lemmas")
            if algo in ("bmc", "kind"):
                args.extend(["-k", "6"])
            yield args
            if algo in ("ic3", "fcar", "bcar"):
                yield [*args, "--ctg"]
    else:
        algo = "ic3" if suite == "ic3-kissat" else "fcar"
        yield ["-a", algo, validate]
        yield ["-a", algo, *alternate, validate]
        if suite == "ic3-kissat":
            yield ["-a", "bmc", "-s", "kissat", "-k", "5", "--step", str(seed % 4 + 1), validate]


def run(binary, path, args, depth, timeout):
    command = [str(binary), "-v", "1", *args, str(path)]
    proc = subprocess.run(command, cwd=path.parent, text=True, timeout=timeout,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = proc.stdout
    lines = output.strip().splitlines()
    verdict = lines[-1] if lines else ""
    algo = args[1]
    bound = int(args[args.index("-k") + 1]) if "-k" in args else None
    expected = {"Unsafe"} if depth is not None else {"Safe"}
    if bound is not None and (depth is None or depth > bound):
        # Induction can prove safety early. Plain bounded search cannot.
        expected = {"Safe", "Unknown"} if algo == "kind" and depth is None else {"Unknown"}

    def require(ok, reason):
        if not ok:
            raise RuntimeError(f"{reason}\n{command}\n{output}")

    require(proc.returncode == 0, f"exit status {proc.returncode}")
    require(not any(marker in output for marker in (
        "Unknown:", "incomplete:", "failed:", "runtime error:", "AddressSanitizer",
        "UndefinedBehaviorSanitizer", "terminate called", "exception")),
        "execution failure")
    require(verdict in expected, f"expected {sorted(expected)}, BFS depth {depth}")
    if verdict == "Unknown":
        require(f"{algo.upper()} Bound: {bound}" in lines and "result=unknown" in output,
                "backend stopped before the specified bound")
    if verdict == "Unsafe":
        match = re.search(r"(?:SourceIR Verify|WL memory BMC concrete replay confirmed) at depth (\d+)",
                          output)
        require(match is not None, "missing concrete source verification")
        witness = int(match.group(1))
        require(depth <= witness and (bound is None or witness <= bound),
                f"invalid witness depth {witness}, BFS depth {depth}")
    return verdict


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("binary", type=Path, help="Carat executable")
    parser.add_argument("--suite", choices=("backends", "ic3-kissat", "fcar", "bcar-sat", "sat", "mixed"),
                        default="backends")
    parser.add_argument("--start", type=int, default=310, help="first seed (inclusive)")
    parser.add_argument("--stop", type=int, default=660, help="last seed (exclusive)")
    parser.add_argument("--timeout", type=int, default=10, help="seconds per invocation")
    opts = parser.parse_args()
    if opts.start >= opts.stop or opts.timeout < 1:
        parser.error("expected a nonempty seed range and a positive timeout")
    binary = opts.binary.resolve(strict=True)
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix="array-backends-") as directory:
        for seed in range(opts.start, opts.stop):
            model = generate(seed)
            depth = model.reach()
            path = Path(directory) / f"seed-{seed}.btor2"
            path.write_text(model.native())
            for args in configurations(seed, opts.suite):
                try:
                    verdict = run(binary, path, args, depth, opts.timeout)
                except Exception as exc:
                    raise RuntimeError(f"seed {seed}, options {args}\n{model.native()}") from exc
                name = args[1] + ("/" + args[args.index("-s") + 1] if "-s" in args else "")
                if "--ctg" in args:
                    name += "/ctg"
                counts[name, verdict] += 1
    print(f"PASS {sum(counts.values())} checks on seeds [{opts.start}, {opts.stop})")
    for (algo, verdict), n in sorted(counts.items()):
        print(algo, verdict, n)


if __name__ == "__main__":
    main()
