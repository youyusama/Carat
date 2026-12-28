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

        internal = work / "internal.aag"
        internal.write_text("aag 5 0 4 0 1 1\n2 2 0\n4 4 0\n6 10 0\n8 6 0\n8\n10 4 2\n")
        # Only gate 8 is independent of current inputs. Gate 12 depends
        # on the primary input through gate 10. Latch 6 has a free reset.
        mixed = work / "mixed.aag"
        mixed.write_text("aag 6 1 2 0 3 1\n2\n4 2 0\n6 3 6\n12\n8 7 4\n10 8 2\n12 10 4\n")
        for alg in ("ic3", "fcar", "bcar"):
            cmd = [args.carat, "--is", "--eq", "0", "-v", "1", "-a", alg]
            for path, verdict in ((internal, "Safe"), (mixed, "Unsafe"), (sparse, "Unsafe")):
                result = subprocess.run([*cmd, path], check=True, capture_output=True,
                                        text=True, timeout=30)
                if result.stdout.strip().splitlines()[-1] != verdict:
                    raise AssertionError((result.args, result.stdout))
                if path != sparse and "Primed innards: 1" not in result.stdout.splitlines():
                    raise AssertionError("expected exactly one input-independent gate")

        justice = work / "justice.aag"
        justice.write_text("aag 3 0 2 0 1 0 0 1\n2 0 1\n4 0 1\n1\n6\n6 4 2\n")
        for invalid in ([justice], [justice, "-a", "l2s"], [internal, "-s", "kissat"],
                        [internal, "-a", "fcar", "-s", "kissat"],
                        [internal, "-a", "bcar", "-s", "kissat"], [mixed, "-a", "bmc"],
                        [mixed, "-a", "kind"], [internal, "-a", "wlbmc"]):
            result = subprocess.run([args.carat, "--is", *invalid], capture_output=True,
                                    text=True, timeout=30)
            if result.returncode == 0 or "--is" not in result.stderr:
                raise AssertionError(result.stdout + result.stderr)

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
