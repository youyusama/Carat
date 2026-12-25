#!/usr/bin/env python3
"""Check native array CEGAR against explicit reachability and scalar BTOR2.

All generated finite models have Boolean addresses and elements. The oracle
explores every initial state, input and free successor using two-element tuples.
It never invokes Carat to compute a reference verdict.
"""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import re
import subprocess
import tempfile


MODES = ("dc", "gc", "uc", "oc")
BITS = (0, 1)
MEMORIES = tuple(product(BITS, repeat=2))
FIXTURES = Path(__file__).resolve().parent / "models"


def check(test, message):
    if not test:
        raise RuntimeError(message)


class Model:
    """Small acyclic BTOR2 expressions, with explicit parallel assignments."""

    def __init__(self):
        self.nodes = {}
        self.arrays = set()
        self.states, self.inputs = [], []
        self.init, self.next = {}, {}
        self.zero, self.one = self("zero"), self("one")

    def __call__(self, op, *args, array=False):
        node = len(self.nodes) + 3
        self.nodes[node] = (op, args)
        if (array or op == "write" or
                (op == "ite" and args[1] in self.arrays) or
                (op in ("init", "next") and args[0] in self.arrays)):
            self.arrays.add(node)
        if op == "state":
            self.states.append(node)
        if op == "input":
            self.inputs.append(node)
        if op in ("init", "next"):
            getattr(self, op)[args[0]] = args[1]
        return node

    def state(self, init=None, array=True):
        node = self("state", array=array)
        if init is not None:
            self("init", node, init)
        return node

    def hold(self, *states):
        for state in states:
            self("next", state, state)

    def delay(self, node, steps):
        for _ in range(steps):
            stage = self.state(self.zero, array=False)
            self("next", stage, node)
            node = stage
        return node

    def native(self):
        lines = ["1 sort bitvec 1", "2 sort array 1 1"]
        for node, (op, args) in self.nodes.items():
            sort = [] if op in ("constraint", "bad") else [2 if node in self.arrays else 1]
            lines.append(" ".join(map(str, [node, op, *sort, *args])))
        return "\n".join(lines) + "\n"

    def scalar(self):
        """Replace each array port by two scalar ports and mux reads/writes."""
        lines = ["1 sort bitvec 1"]
        values = {}

        def emit(op, *args):
            node = len(lines) + 1
            sort = [] if op in ("constraint", "bad") else [1]
            lines.append(" ".join(map(str, [node, op, *sort, *args])))
            return node

        for node, (op, refs) in self.nodes.items():
            args = [values[x] if x > 0 else -values[-x] for x in refs]
            if op == "read":
                cells, i = args
                value = emit("ite", i, cells[1], cells[0])
            elif op == "write":
                cells, i, data = args
                value = (emit("ite", i, cells[0], data), emit("ite", i, data, cells[1]))
            elif op in ("eq", "neq") and isinstance(args[0], tuple):
                eq = emit("and", *(emit("eq", x, y) for x, y in zip(*args)))
                value = eq if op == "eq" else -eq
            elif node in self.arrays:
                value = tuple(emit(op, *(x[i] if isinstance(x, tuple) else x for x in args))
                              for i in BITS)
            else:
                value = emit(op, *args)
            values[node] = value
        return "\n".join(lines) + "\n"

    def evaluate(self, state, inputs):
        values = dict(zip(self.states, state))
        values.update(zip(self.inputs, inputs))

        def get(ref):
            return values[ref] if ref > 0 else 1 - values[-ref]

        bad = False
        for node, (op, refs) in self.nodes.items():
            args = [get(x) for x in refs]
            if op == "state":
                if values[node] is None:
                    initial = get(self.init[node])
                    if node in self.arrays and not isinstance(initial, tuple):
                        initial = (initial, initial)
                    values[node] = initial
            elif op in ("input", "init", "next"):
                continue
            elif op == "constraint":
                if not args[0]:
                    return None  # A bad signal in this frame cannot be used.
            elif op == "bad":
                bad = bool(args[0])
            elif op == "read":
                values[node] = args[0][args[1]]
            elif op == "write":
                cells = list(args[0])
                cells[args[1]] = args[2]
                values[node] = tuple(cells)
            elif op == "ite":
                values[node] = args[1] if args[0] else args[2]
            elif op in ("eq", "neq"):
                values[node] = int((args[0] == args[1]) == (op == "eq"))
            elif op == "and":
                values[node] = args[0] & args[1]
            elif op == "or":
                values[node] = args[0] | args[1]
            elif op == "xor":
                values[node] = args[0] ^ args[1]
            elif op in ("zero", "one"):
                values[node] = int(op == "one")
            else:
                raise ValueError(op)
        return bad, {x: get(y) for x, y in self.next.items()}

    def reach(self):
        """Return the shortest concrete bad depth, or None at a fixed point."""
        def domain(node):
            return MEMORIES if node in self.arrays else BITS

        frontier = set(product(*((None,) if x in self.init else domain(x) for x in self.states)))
        inputs = tuple(product(*(domain(x) for x in self.inputs)))
        seen = set()
        depth = 0
        while frontier:
            seen.update(frontier)
            successors = set()
            for state, choice in product(frontier, inputs):
                result = self.evaluate(state, choice)
                if result is None:
                    continue
                bad, update = result
                if bad:
                    return depth  # No requirement that a legal successor exists.
                values = [(update[x],) if x in update else domain(x) for x in self.states]
                successors.update(product(*values))
            frontier = successors - seen
            depth += 1
        return None


def examples():
    """Return (name, model, expected shortest depth) for directed cases."""
    # Section 8.2. The write at t=3 is first observed at t=4, then delayed twice.
    m = Model()
    a, b = m.state(m.zero), m.state(m.zero)
    i = m("input")
    enable = m.delay(m.one, 3)
    m("next", a, m("write", a, i, enable))
    m.hold(b)
    q = m("eq", a, b)
    m("bad", m.delay(m("and", m.delay(enable, 1), q), 2))
    yield "support", m, None

    # Section 8.3. A copied root pair and an independent conflicting comparison.
    m = Model()
    a, b, r, s, c = [m.state(m.zero) for _ in range(5)]
    d = m.state(m.one)
    m("next", a, r)
    m("next", b, s)
    m("next", r, m("write", s, m("input"), m.one))
    m.hold(s, c, d)
    m("bad", m("and", m.delay(m.one, 2), m("or", m("eq", a, b), m("eq", c, d))))
    yield "propagation", m, None

    m = Model()
    a, b, c, d = [m.state(m.zero) for _ in range(4)]
    m.hold(a, b, c, d)
    m("bad", m("eq", m("write", c, m.zero, m("eq", a, b)), d))
    yield "cross_group", m, None

    # Section 8.4. At t=2 the old witness is overwritten in both variants.
    for another in (False, True):
        m = Model()
        a, b = m.state(m.zero), m.state(m.zero)
        h = m("input")
        ready = m.delay(m.one, 1)
        second = m.delay(ready, 1)
        write = m("write", a, m.zero, m.one)
        keep = m("write", a, h, m.one) if another else a
        clear = m("write", a, m.zero, m.zero)
        m("constraint", h)
        m("next", a, m("ite", second, clear, m("ite", ready, keep, write)))
        m.hold(b)
        q = m("eq" if another else "neq", a, b)
        m("bad", m("and", m.delay(second, 1), q))
        yield "remaining_difference" if another else "repaired", m, None

    # Section 8.5. The first corrected read changes the second address.
    m = Model()
    a, b = m.state(m.zero), m.state(m.zero)
    m.hold(a, b)
    x = m("read", a, m.zero)
    y = m("read", m("write", b, m.one, m.one), x)
    m("bad", m("and", x, y))
    yield "nested", m, None

    # Section 8.6. A first-frame lemma must permit equality after the copy.
    m = Model()
    r, s = m.state(), m.state()
    i, u = m.state(array=False), m.state(array=False)
    a = m.state(m("write", r, i, u))
    b = m.state(s)
    m.hold(r, s, i, u, b)
    m("next", a, b)
    m("constraint", m("neq", u, m("read", s, i)))
    m("bad", m("eq", a, b))
    yield "first", m, 1

    # Section 8.7. Two different symbolic writes can cover the entire domain.
    for full in (False, True):
        m = Model()
        a, b = m.state(m.zero), m.state(m.one)
        i, j = m("input"), m("input")
        m.hold(a, b)
        changed = m("write", a, i, m.one)
        if full:
            changed = m("write", changed, j, m.one)
        m("bad", m("eq", changed, b))
        yield "filled" if full else "unwritten", m, 0 if full else None

    m = Model()
    a, b = m.state(m.zero), m.state(m.zero)
    m.hold(b)
    m("bad", m("neq", a, b))
    yield "no_next", m, 1

    m = Model()
    a = m.state()
    i = m.state(array=False)
    saved = m.state(m("read", a, -i), array=False)
    m.hold(i, saved)
    m("bad", m("neq", saved, m("read", a, -i)))
    yield "free_successor", m, 1

    m = Model()
    a, b = m.state(), m.state()
    m("next", a, b)
    m("next", b, a)
    unequal = m("neq", a, b)
    m("bad", m("and", m.delay(unequal, 1), m("eq", b, a)))
    yield "swap", m, None

    for independent in (False, True):
        m = Model()
        a, b = m.state(m.zero), m.state(m.zero)
        u, v = m("input", array=True), m("input", array=True)
        m("next", a, u)
        m("next", b, v if independent else u)
        m("bad", m("neq", a, b))
        yield "independent" if independent else "copy", m, 1 if independent else None

    m = Model()
    initial = m.state(m.one, array=False)
    m("next", initial, m.zero)
    m("constraint", initial)
    m("bad", m("read", m("input", array=True), m("input")))
    yield "dead_end", m, 0

    m = Model()
    a = m.state(m.zero)
    m("next", a, m("write", a, m.one, m.one))
    m("bad", m("read", a, m.one))
    m("constraint", -m("read", a, -m.zero))
    yield "endpoint_constraint", m, None

    m = Model()
    m("input", array=True)
    m.state()
    m("bad", m.delay(m.one, 1))
    yield "dead_arrays", m, 1


def generated(seed):
    """Exercise dependencies among comparisons, read values and update choices."""
    rng = random.Random(seed)
    m = Model()
    a = m.state(rng.choice([m.zero, m.one, None]))
    b = m.state(a if seed % 2 == 0 else m.zero)
    x, y = m("input"), m("input")
    old = m("eq", b, a)
    i = m("xor", x, old)
    data = m("read", a, i)
    test = m("read", b, -data)
    change = m("xor", data, y)
    left = m("write", m("write", a, i, data), -x, change)
    right = m("write", b, -x, change if seed % 2 == 0 else test)
    gate = rng.choice([y, test, old, -old])
    m("next", a, m("ite", gate, left, b))
    m("next", b, m("ite", gate, right, a))
    done = m.delay(m.one, rng.randrange(1, 4))
    if seed % 3 == 0:
        m("constraint", m("or", test, -x))
    m("bad", m("and", done, m("neq", a, b)))
    return m


class Runner:
    def __init__(self, binary):
        self.binary = str(binary)
        self.results = Counter()

    def invoke(self, path, *options, invalid=False):
        command = [self.binary, "-v", "1", *options, str(path)]
        try:
            result = subprocess.run(command, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=30)
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError(f"timeout running {command}\n{path.read_text()}") from exc
        if invalid:
            check(result.returncode > 0, f"invalid option accepted {command}\n{result.stdout}")
        else:
            check(result.returncode == 0, f"{command}\n{path.read_text()}\n{result.stdout}")
        return result.stdout

    def verify(self, path, depth, *options, mode="gc", alg="ic3", scalar=False,
               bound=None, validate=True):
        args = ["-a", alg, *options]
        if mode:
            args.append(f"--wl-coverage={mode}")
        if validate:
            args.append("--wl-validate-aig-trace")
        if bound is not None:
            args.extend(["-k", str(bound)])
        output = self.invoke(path, *args)

        def require(test, reason):
            if not test:
                raise RuntimeError(f"{reason}\n{path} {args}\n{path.read_text()}\n{output}")

        bounded = alg in ("bmc", "wlbmc")
        expected = "Unsafe" if depth is not None else "Safe"
        if bounded and (depth is None or depth > bound):
            expected = "Unknown"
        require(output.strip() and output.strip().splitlines()[-1] == expected,
                f"expected {expected}, shortest bad depth {depth}")
        require(not any(msg in output for msg in ("Unknown:", "incomplete:", "failed:",
                                                   "runtime error:", "ERROR: AddressSanitizer")),
                "execution failure")
        prefix = "guard prefix check through" in output
        if mode != "dc" or bounded or scalar:
            require(not prefix, "unexpected guard prefix check")
        if alg == "wlbmc":
            require("WL memory BMC bound" in output and "array refinement" not in output,
                    "native memory BMC routing")
        elif not prefix:
            require("WL memory BMC bound" not in output, "unexpected memory BMC call")
        if not scalar and alg != "wlbmc":
            require(f"coverage={mode or 'gc'}" in output, "effective coverage setting")
        if scalar:
            require("array refinement" not in output, "scalar routing")
        elif expected == "Unsafe":
            pattern = (r"WL memory BMC concrete replay confirmed at depth (\d+)"
                       if prefix or alg == "wlbmc" else r"SourceIR Verify at depth (\d+)")
            confirmed = re.search(pattern, output)
            require(confirmed is not None, "missing source counterexample verification")
            witness = int(confirmed.group(1))
            require(witness >= depth and (not bounded or witness <= bound),
                    "counterexample depth disagrees with BFS")
        self.results[expected] += 1
        return output


def options_matrix(run):
    delay, inputs, alarm = (FIXTURES / (name + ".btor2") for name in ("delay", "inputs", "alarm"))
    # An omitted bound and -1 must reach the same witness as INT_MAX.
    boundary = FIXTURES / "boundary.btor2"
    for alg, solver in (("bmc", "minicore"), ("bmc", "kissat"), ("wlbmc", "minicore")):
        confirmation = ("WL memory BMC concrete replay confirmed at depth 2"
                        if alg == "wlbmc" else "SourceIR Verify at depth 2")
        bounds = (None, "-1", "2147483647")
        if alg == "bmc":
            bounds += ("-2",)
        for bound in bounds:
            options = () if bound is None else ("-k", bound)
            out = run.invoke(boundary, *options, "-a", alg, "-s", solver,
                             "--wl-validate-aig-trace")
            check(out.strip().endswith("Unsafe") and confirmation in out, out)
        for bound in ("-2147483649", "2147483648", "invalid", "1xyz"):
            run.invoke(boundary, "-a", alg, "-k", bound, invalid=True)
    run.invoke(boundary, "-a", "wlbmc", "-k", "-2", invalid=True)
    for bound in (0, 1, 2):
        run.verify(boundary, 2, alg="wlbmc", bound=bound)
    for option in ("--wl-coverage=invalid", "--wl-coverage=1",
                   "--wl-equality-selection=invalid", "--wl-equality-selection=0"):
        run.invoke(delay, option, invalid=True)
    for mode in (None, *MODES):
        out = run.verify(delay, None, mode=mode)
        check(all(field in out for field in ("lemmas=on", "selection=greedy",
                                             "early_expand=on")), out)
        check("max_delay=1" in out, out)
        check(("guard prefix check through 0" in out) == (mode == "dc"), out)
        check(("prefix_length=1" in out) == (mode == "dc"), out)
        run.verify(inputs, 0, mode=mode)
        run.verify(FIXTURES / "empty.btor2", None, alg="bcar", mode=mode)
        run.verify(FIXTURES / "free-reset.btor2", 1, alg="fcar", mode=mode)
        out = run.verify(alarm, None, mode=mode)
        check(out.count("array refinement ") <= 1, out)
        check(not re.search(r"selectors=[1-9]", out), out)
        if "array refinement " in out:
            check("new_lemmas=1" in out and "active_lemmas=1" in out, out)
    for mode, lemmas, selection, early in product(MODES, BITS, ("earliest", "greedy"), BITS):
        args = [f"--wl-equality-selection={selection}"]
        if not lemmas:
            args.append("--wl-no-array-lemmas")
        if not early:
            args.append("--wl-no-early-expand")
        out = run.verify(alarm, None, *args, mode=mode)
        check(f"selection={selection}" in out, out)
        check(f"lemmas={'on' if lemmas else 'off'}" in out, out)
        check(f"early_expand={'on' if early else 'off'}" in out, out)
        if lemmas:
            check(not re.search(r"selectors=[1-9]", out), out)
        else:
            check("array refinement" in out and re.search(r"selectors=[1-9]", out), out)
            check(not re.search(r"registered_lemmas=[1-9]", out), out)
            check(("full_groups=1" in out) == bool(early or mode == "dc"), out)
        run.verify(inputs, 0, *args, mode=mode)

    # Keep the COI and package resize switches independent in the backend matrix.
    for mode, alg, coi, resize in product(MODES, ("ic3", "fcar", "bcar", "kind", "bmc"),
                                          BITS, BITS):
        args = []
        if not coi:
            args.append("--wl-no-coi")
        if not resize:
            args.append("--wl-no-package-resize")
        for path, depth in ((delay, None), (FIXTURES / "delay2.btor2", None), (inputs, 0)):
            run.verify(path, depth, *args, mode=mode, alg=alg, bound=4)
    run.verify(FIXTURES / "deadend.btor2", 0, "-s", "kissat", "--step", "3", alg="bmc", bound=2)
    for solver in ("minicore", "minisat", "cadical", "kissat"):
        if solver != "kissat":
            run.verify(FIXTURES / "later.btor2", 2, "-s", solver, alg="bcar")
            run.verify(FIXTURES / "empty.btor2", None, "-s", solver, alg="bcar")
        run.verify(FIXTURES / "assume.btor2", 1, "-s", solver, alg="bmc", bound=1)
        # The real bad at depth 2 has no legal successor at depth 3.
        for bound in (1, 2, 3):
            run.verify(FIXTURES / "boundary.btor2", 2, "-s", solver, "--step", "4",
                       alg="bmc", bound=bound)
        run.verify(inputs, 0, "-s", solver, alg="bmc", bound=0)
        run.verify(delay, None, "-s", solver, alg="bmc", bound=2, mode="dc")


def finite_models(run, directory, seeds):
    cases = {}
    for name, model, expected in examples():
        depth = model.reach()
        check(depth == expected, f"inconsistent reference for {name}: {depth} != {expected}")
        cases[name] = model, depth
    for seed in range(seeds):
        m = generated(seed)
        cases[f"seed{seed}"] = m, m.reach()
    for name, (model, depth) in cases.items():
        native = directory / f"{name}.btor2"
        scalar = directory / f"{name}-flat.btor2"
        native.write_text(model.native())
        scalar.write_text(model.scalar())
        run.verify(scalar, depth, "--wl-no-package-resize", scalar=True)
        for i, mode in enumerate(MODES):
            run.verify(native, depth, mode=mode, validate=i % 2 == 0)
        if not name.startswith("seed"):
            run.verify(native, depth, alg="wlbmc", bound=3 if depth is None else depth)
        if depth is not None and depth > 0:
            run.verify(native, depth, alg="bmc", bound=depth - 1)
            run.verify(native, depth, alg="bmc", bound=depth)

    export = directory / "flat.aig"
    run.invoke(directory / "copy-flat.btor2", "--wl-bitblast-only", str(export))
    check(export.read_bytes().startswith(b"aig "), "missing scalar AIG export")

    # A regular file in place of the CNF directory must fail without an exception.
    args = ("-a", "bmc", "--bmc_cnf", "--bmc_cnf_k", "0", "--bmc_cnf_dir")
    out = run.invoke(export, *args, str(directory))
    cnf = directory / "flat.bmc_k0.cnf"
    check(cnf.is_file() and "p cnf " in cnf.read_text(), out)
    out = run.invoke(export, *args, str(cnf))
    check(out.strip().endswith("Unknown") and "Cannot create CNF directory" in out, out)
    print(f"{len(cases)} finite models checked against BFS and scalar expansion")


def wide_address(run, directory):
    # A single update at any 80-bit address must change the all-zero array.
    source = """1 sort bitvec 1
2 sort bitvec 80
3 sort array 2 1
4 zero 1
5 one 1
6 state 3
7 init 3 6 4
8 state 3
9 init 3 8 4
10 input 2
11 write 3 6 -10 5
12 next 3 6 11
13 next 3 8 8
14 state 1
15 init 1 14 4
16 next 1 14 5
17 eq 1 6 8
18 and 1 14 17
19 bad 18
"""
    path = directory / "bv80.btor2"
    path.write_text(source)
    for mode in MODES:
        run.verify(path, None, mode=mode)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--seeds", type=int, default=16)
    args = parser.parse_args()
    run = Runner(args.binary.resolve())
    options_matrix(run)
    with tempfile.TemporaryDirectory(prefix="array-cegar-") as tmp:
        finite_models(run, Path(tmp), args.seeds)
        wide_address(run, Path(tmp))
    print(f"{sum(run.results.values())} checks, {dict(run.results)} (Unknown only for bounds)")


if __name__ == "__main__":
    main()
