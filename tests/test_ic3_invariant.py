#!/usr/bin/env python3
"""Check IC3 invariant shrinking and the safe witness written by the CLI."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("carat", type=Path)
    parser.add_argument("fixture", type=Path)
    args = parser.parse_args()
    subprocess.run([args.fixture], check=True, timeout=120)

    with tempfile.TemporaryDirectory(prefix="carat-invariant-") as directory:
        work = Path(directory)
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
