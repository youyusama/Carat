"""Run the original array CEGAR suite in a BUILD_TESTING=ON build directory."""

import argparse
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="Carat test build directory")
    args = parser.parse_args()
    return subprocess.call(["cmake", "--build", args.build, "--target", "check-array-cegar"])


if __name__ == "__main__":
    raise SystemExit(main())
