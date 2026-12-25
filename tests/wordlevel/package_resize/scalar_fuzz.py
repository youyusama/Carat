"""Generate scalar BTOR2 machines and check both resize modes against finite-state BFS."""

import argparse
from collections import Counter, deque
from itertools import product
from pathlib import Path
import random
import subprocess
import tempfile


def generate(seed):
    # Keep the original seed ordering so failures reproduce the development cases.
    choice = random.Random(seed).choice
    width = (2, 2, 3, 4)[seed % 4]
    terms = ["0", "F", "p", "q", "x", ("if", "b", "p", "q"), ("if", "e", "0", "q"),
             ("if", "e", "F", "p"), ("if", "e", "x", "p"), ("if", "b", "q", "x"),
             ("if", "b", "0", "F")]
    pi = choice([None, None, "0", "F"])
    qi = choice(["p", None, "0", "F", ("if", "b", "p", "F"), ("if", "b", "0", "p")])
    pn = choice([None, None, "p", "q"] + terms)
    qn = choice([None, None, "p", "q"] + terms)
    if seed % 11 == 0:
        pn, qn = "q", "p"
    if seed % 13 == 0:
        pn, qn = "p", "q"
    if seed % 17 == 0:
        pn, qn = None, ("if", "b", "p", "q")
    if seed % 23 == 0:
        pi, qi = None, "p"
    bn = choice(["e", "b", ("not", "b")])

    def atom():
        left = choice(terms[2:])
        right = choice(terms[:2] if seed % 3 == 0 else ["0", "F", "p", "q", "x"])
        return choice(["eq", "neq", "neq"]), left, right

    sn = atom()
    bad = ("and", "s", (choice(["and", "and", "or"]), atom(), atom()))
    # Some models require three distinct values at the next frame.
    if seed % 7 == 0:
        sn = ("and", ("eq", "x", "p"), ("neq", "x", "q"))
        bad = ("and", "s", ("and", ("neq", "x", "p"), ("neq", "x", "q")))
    elif seed % 7 == 1:
        sn = ("neq", "p", "0")
        bad = ("and", "s", ("neq", "q", "F"))
    elif seed % 7 == 2:
        sn = ("neq", "q", "F")
        bad = ("and", "s", ("and", ("neq", "p", "0"), ("neq", "q", "F")))

    text = ["1 sort bitvec 1", f"2 sort bitvec {width}", "3 zero 1", "4 zero 2", "5 ones 2",
            "6 state 1 b", "7 state 2 p"]
    ids = {"0": 4, "F": 5, "b": 6, "p": 7}

    def add(line):
        n = len(text) + 1
        text.append(f"{n} {line}")
        return n

    def emit(term):
        if term not in ids:
            op, *args = term
            operands = " ".join(str(emit(t)) for t in args)
            ids[term] = add(("ite 2" if op == "if" else op + " 1") + " " + operands)
        return ids[term]

    if pi is not None:
        add(f"init 2 7 {emit(pi)}")
    if qi is not None:
        init = emit(qi)
    ids["q"] = add("state 2 q")
    if qi is not None:
        add(f"init 2 {ids['q']} {init}")
    ids["s"] = add("state 1 s")
    add(f"init 1 {ids['s']} 3")
    ids["x"] = add("input 2 x")
    ids["e"] = add("input 1 e")
    for name, term, sort in [("p", pn, 2), ("q", qn, 2), ("b", bn, 1), ("s", sn, 1)]:
        if term is not None:
            add(f"next {sort} {ids[name]} {emit(term)}")
    add(f"bad {emit(bad)}")
    return "\n".join(text) + "\n", reach(width, pi, qi, pn, qn, bn, sn, bad)


def reach(width, pi, qi, pn, qn, bn, sn, bad):
    # Evaluate source terms at full width. Missing assignments introduce
    # independent choices each time the corresponding boundary is crossed.
    values = range(1 << width)
    env = {"0": 0, "F": (1 << width) - 1}

    def evaluate(term):
        if isinstance(term, str):
            return env[term]
        op = term[0]
        left = evaluate(term[1])
        if op == "not":
            return not left
        if op == "if":
            return evaluate(term[2] if left else term[3])
        right = evaluate(term[2])
        if op == "eq":
            return left == right
        if op == "neq":
            return left != right
        if op == "and":
            return left and right
        if op == "or":
            return left or right
        raise AssertionError(term)

    def possibilities(term):
        return values if term is None else (evaluate(term),)

    seen = set()
    for b in (False, True):
        env["b"] = b
        for p in possibilities(pi):
            env["p"] = p
            for q in possibilities(qi):
                seen.add((p, q, b, False))
    todo = deque((v, 0) for v in seen)
    while todo:
        state, depth = todo.popleft()
        env["p"], env["q"], env["b"], env["s"] = state
        successors = set()
        for x, e in product(values, (False, True)):
            env.update(x=x, e=e)
            if evaluate(bad):
                return depth
            successors.add((possibilities(pn), possibilities(qn), evaluate(bn), evaluate(sn)))
        for ps, qs, b, s in successors:
            for p, q in product(ps, qs):
                new = p, q, b, s
                if new not in seen:
                    seen.add(new)
                    todo.append((new, depth + 1))
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--seeds", type=int, default=640)
    parser.add_argument("--probe", type=Path)
    args = parser.parse_args()
    if args.seeds < 1:
        parser.error("--seeds must be positive")
    binary = args.binary.resolve(strict=True)
    depths = Counter()
    with tempfile.TemporaryDirectory(prefix="resize-scalar-") as tmp:
        for seed in range(args.seeds):
            model, depth = generate(seed)
            path = Path(tmp) / f"{seed}.btor2"
            path.write_text(model)
            expected = "Safe" if depth is None else "Unsafe"
            for flags in ([], ["--wl-no-package-resize"]):
                cmd = [binary, "-a", "ic3", "--wl-validate-aig-trace", *flags, path]
                proc = subprocess.run(cmd, cwd=tmp, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                      timeout=10, text=True)
                lines = proc.stdout.strip().splitlines()
                if proc.returncode or not lines or lines[-1] != expected or "error:" in proc.stdout:
                    raise AssertionError(f"{cmd} expected {expected} at depth {depth}\n{model}\n{proc.stdout}")
            if args.probe:
                row = subprocess.check_output([args.probe, path], text=True, timeout=10)
                for field in row.split()[1:]:
                    symbol, size = field.split("=")
                    lo, hi = symbol.split(".")[-2:]
                    assert 0 < int(size) <= int(hi) - int(lo) + 1, row
            depths[depth] += 1
    print(f"PASS {args.seeds} scalar machines with IC3 on/off, BFS depths {dict(depths)}")


if __name__ == "__main__":
    main()
