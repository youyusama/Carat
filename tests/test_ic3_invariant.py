#!/usr/bin/env python3
"""Check IC3 invariant shrinking, CNF numbering and AIGER witnesses."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("carat", type=Path)
    parser.add_argument("fixture", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="carat-invariant-") as directory:
        work = Path(directory)
        sparse = work / "sparse.aag"
        sparse.write_text("aag 7 3 4 0 0 1\n2\n4\n6\n8 8 0\n10 7 0\n12 12 1\n14 10 0\n14\n")
        subprocess.run([args.fixture, sparse], check=True, timeout=120)
        subprocess.run([args.carat, sparse, "--eq", "0", "-w", str(work) + "/"],
                       check=True, timeout=30)
        trace = (work / "sparse.cex").read_text().splitlines()
        if trace[2:4] != ["x0x0", "xx0"]:
            raise AssertionError(f"Unexpected original latch or input positions: {trace}")

        # Ternary simulation includes the synthetic initial-step latch in its proof.
        reset = work / "reset.aag"
        reset.write_text("aag 3 1 1 0 1 1\n2\n4 4 6\n4\n6 2 3\n")
        subprocess.run([args.carat, reset, "--shrink-inv", "-w", str(work) + "/"],
                       check=True, timeout=30)
        if not (work / "reset.w.aig").is_file():
            raise AssertionError("Missing gate-reset witness")

        model = work / "cycle.aag"
        model.write_text("aag 4 0 3 0 1 1\n2 4 1\n4 2 1\n6 9 1\n7\n8 5 3\n")
        result = subprocess.run(
            [args.carat, str(model), "--eq", "0", "--shrink-inv",
             "-w", str(work) + "/", "-v", "1"],
            text=True, capture_output=True, timeout=30)
        if (result.returncode != 0 or not result.stdout.rstrip().endswith("Safe")
                or "Invariant shrinking:" not in result.stdout
                or not (work / "cycle.w.aig").is_file()):
            raise AssertionError(result.stdout + result.stderr)
        print("PASS --shrink-inv safe witness integration")


if __name__ == "__main__":
    main()
