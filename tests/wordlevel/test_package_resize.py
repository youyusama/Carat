"""Fixed PackageResize regressions for scalar ports and array abstractions."""

from itertools import product
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from cli_checks import MODES, bounded, run


ROOT = Path(__file__).resolve().parent / "package_resize"
BTORSIM = Path(__file__).resolve().parents[2] / "deps/btor2tools/build/bin/btorsim"

# Earliest bad depth (None = safe), then selected port widths after resizing.
# The first four cases used to produce incorrect Safe answers with resizing on.
CASES = {
    "both-free": (1, {"p": 2, "q": 2, "x": 2}),
    "one-free": (1, {"p": 2, "q": 2, "x": 2}),
    "known-free-successor": (1, {"q": 2, "x": 2}),
    "shared-init": (0, {"p": 2, "q": 2}),
    "known": (1, {"p": 2, "q": 2, "x": 2}),
    "known-explicit-input": (1, {"q": 2, "x": 2, "y": 2}),
    "known-self": (None, {"q": 1, "x": 1}),
    # Graph coloring still outperforms the generic two-bit bound.
    "keep-color": (0, {"p.seg.0.31": 1, "x.seg.0.31": 1}),
    "three-array": (1, {}),
}

EXTRA = {
    "free-hold": (0, {"p": 1}),
    "unspecified": (1, {"p": 2, "q": 2}),
    "alias-safe": (None, {"p": 2, "q": 2}),
    "alias-chain": (0, {"p": 2, "q": 2, "r": 2}),
    "init-ite": (0, {"p": 2, "q": 2}),
    "next-ite": (1, {"p": 2, "q": 2}),
    "no-next-transfer": (2, {"p": 2, "q": 2}),
    "cycle-free": (1, {"p": 2, "q": 2}),
    "cycle-known": (0, {"p": 1, "q": 1, "x": 1}),
    "mixed-class": (1, {"p": 3, "q": 3, "x": 3, "y": 1}),
    "two-constant-ite": (1, {"q": 2, "x": 2}),
    "order-alias": (0, {"p": 2, "q": 2}),
    "split-copy": (0, {"p.seg.4.7": 2, "q.seg.0.3": 2, "p.seg.0.3": 1, "q.seg.4.7": 1}),
    "fixed-add": (0, {"x": 16, "p": 16}),
    "wide-general": (1, {"p": 3, "q": 3, "x": 3}),
    "eight-distinct": (0, {"p6": 3, "x": 3}),
}

ARRAYS = {"stable": None, "symbolic": 1, "symbolic-wide": 1, "free-array-next": 1, "copy-array": 0}

# Number of frozen selectors, number of element ports, original -> resized width.
ARRAY_PORTS = {
    "three-array": (0, 2, "2->2"),
    "stable": (1, 1, "2->2"),
    "symbolic": (2, 2, "2->2"),
    "symbolic-wide": (2, 2, "16->3"),
    "free-array-next": (1, 1, "2->2"),
    "copy-array": (1, 2, "2->2"),
}


def check_ports(probe, path, expected):
    lines = subprocess.check_output([probe, path], text=True, timeout=30).splitlines()
    if path.stem in ARRAY_PORTS:
        selectors, cells, change = ARRAY_PORTS[path.stem]
        ports = ["selector=" + change] * selectors + ["cell=" + change] * cells
        assert [line.split() for line in lines] == [[path.stem, mode, *ports] for mode in MODES], (path, lines)
        return

    assert len(lines) == 1, (path, lines)
    ports = [field.split("=") for field in lines[0].split()[1:]]
    for name, width in expected.items():
        matches = [int(w) for symbol, w in ports if symbol == name or symbol.startswith(name + ".seg.")]
        assert matches == [width], (path, name, width, lines)


def check_ic3(binary, path, depth, *flags):
    expected = "Safe" if depth is None else "Unsafe"
    output = run(binary, path, expected, "-a", "ic3", "--wl-validate-aig-trace", *flags)
    if depth is not None and path.stem in ARRAY_PORTS:
        match = re.search(r"confirmed by SourceIR Verify at depth (\d+)", output)
        assert match and int(match[1]) >= depth, (path, flags, output)
        if path.stem == "three-array":
            assert int(match[1]) == 1, (path, flags, output)


def check_ic3_initial_witness(binary, *flags):
    # IC3 may leave bits of p unspecified. The first transition copies p
    # into q, so the witness must use the same initial choices as that step.
    model = ROOT / "extra" / "mixed-class.btor2"
    with tempfile.TemporaryDirectory() as folder:
        run(binary, model, "Unsafe", "-a", "ic3", "-w", folder, *flags)
        witness = Path(folder) / (model.name + ".cexb")
        subprocess.run([BTORSIM, "-c", model, witness], check=True, timeout=30)


def main(binary, probe):
    resize = ([], ["--wl-no-package-resize"])
    checks = 0
    for coi, flags in product(([], ["--wl-no-coi"]), resize):
        check_ic3_initial_witness(binary, *coi, *flags)
        checks += 1

    for folder, cases in (("cases", CASES), ("extra", EXTRA)):
        for name, (depth, widths) in cases.items():
            path = ROOT / folder / (name + ".btor2")
            check_ports(probe, path, widths)
            bounded(binary, path, depth, 3)
            for flags in resize:
                check_ic3(binary, path, depth, *flags)
            checks += 3
            if name == "three-array":
                for mode, flags in product(MODES, resize):
                    check_ic3(binary, path, depth, "--wl-coverage=" + mode, *flags)
                    checks += 1

    for name, depth in ARRAYS.items():
        path = ROOT / "array" / (name + ".btor2")
        check_ports(probe, path, {})
        bounded(binary, path, depth, 3)
        checks += 1
        for mode, flags, early in product(MODES, resize, ([], ["--wl-no-early-expand"])):
            check_ic3(binary, path, depth, "--wl-coverage=" + mode, *flags, *early)
            checks += 1
    print(f"PASS {len(CASES) + len(EXTRA) + len(ARRAYS)} models, port widths and {checks} solver checks")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]).resolve(strict=True))
