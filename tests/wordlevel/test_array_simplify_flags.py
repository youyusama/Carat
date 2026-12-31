"""Check the array simplification flag, its interactions and source trace recovery."""

from itertools import product
from pathlib import Path
import re
import subprocess
import sys

from cli_checks import MODES, bounded, run


MODELS = Path(__file__).resolve().parent / "array_simplify" / "models"
OPTIONS = ("--wl-no-array-simplify", "--wl-no-coi", "--wl-no-array-lemmas",
           "--wl-no-package-resize", "--wl-no-early-expand")


def flags(bits):
    return [option for option, disabled in zip(OPTIONS, bits) if disabled]


def check_model(binary, kind, safe):
    definition = kind == "definition"
    expected = "Safe" if safe else "Unsafe"
    path = MODELS / f"{kind}-{expected.lower()}.btor2"
    for mode, bits in product(MODES, product((False, True), repeat=5)):
        disable, no_coi, no_lemmas, _, no_early = bits
        args = ["-a", "ic3", "--wl-validate-aig-trace", "--wl-coverage=" + mode, *flags(bits)]
        log = run(binary, path, expected, *args)
        context = (path, args, log)
        first = next((s for s in log.splitlines() if s.startswith("word-level abstraction:")), "")
        pairs = 1 + int(no_coi and definition) if disable else 0
        for field in (f"coverage={mode}", f"pairs={pairs}", "lemmas=" + ("off" if no_lemmas else "on"),
                      "early_expand=" + ("off" if no_early else "on")):
            assert field in first.split(), (field, context)
        assert ("array simplification:" in log) != disable, context
        if not disable:
            marker = "defined_inputs=1 context=constraints" if definition else "defined_inputs=0 context=algebraic"
            assert marker in log, context
        if no_lemmas:
            assert not re.search(r"new_lemmas=[1-9]", log), context
        if not safe:
            match = re.search(r"(?:SourceIR Verify|WL memory BMC concrete replay confirmed) at depth (\d+)", log)
            assert match and int(match[1]) >= int(definition), context

    for bits in product((False, True), repeat=2):
        log = bounded(binary, path, None if safe else int(definition), 2, *flags(bits))
        assert ("array simplification:" in log) != bits[0], (path, bits, log)


def main(binary):
    help_result = subprocess.run([binary, "--help"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, timeout=10)
    assert help_result.returncode == 1 and help_result.stdout.count(OPTIONS[0]) == 1, help_result

    # Without the initial constant slot the first abstract read can miss.
    # Refinement must still add the same fixed cell without a selector.
    path = Path(__file__).resolve().parents[1] / "btor2" / "array_safe.btor2"
    for mode in MODES:
        for enabled in (True, False):
            args = [] if enabled else ["--wl-no-initial-constant-slots"]
            log = run(binary, path, "Safe", "-a", "ic3", "--wl-coverage=" + mode, *args)
            assert f"initial_constant_slots={'on' if enabled else 'off'}" in log, log
            builds = re.findall(r"word-level model build: .*selectors=(\d+) slots=(\d+)", log)
            assert builds == ([("0", "1")] if enabled else [("0", "0"), ("0", "1")]), log

    # COI removes unused source inputs. A fresh simplifier node must never
    # take over one of their IDs and prevent completion of the source trace.
    for name, depth in (("minimal-id-collision", 0), ("id-collision", 1)):
        path = MODELS / (name + ".btor2")
        for bits in product((False, True), repeat=2):
            log = run(binary, path, "Unsafe", "-a", "ic3", "--wl-validate-aig-trace", *flags(bits))
            match = re.search(r"confirmed by SourceIR Verify at depth (\d+)", log)
            assert match and int(match[1]) == depth, (path, bits, log)
    print("PASS 8 COI and simplification combinations with confirmed depth 0 and 1 traces", flush=True)

    for kind in ("algebra", "definition"):
        for safe in (True, False):
            check_model(binary, kind, safe)
    print("PASS 512 IC3, 8 initial constant slot and 16 native MemoryBMC flag combinations")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
