"""CLI checks shared by the fixed word-level regressions."""

import re
import subprocess

MODES = ("dc", "gc", "uc", "oc")


def run(binary, model, expected, *options, timeout=30):
    cmd = [binary, "-v", "1", *options, model]
    proc = subprocess.run(cmd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=timeout)
    output = proc.stdout
    lines = output.strip().splitlines()
    errors = ("runtime error:", "ERROR: AddressSanitizer", "failed:", "incomplete:")
    if (proc.returncode or not lines or lines[-1] != expected
            or any(marker in output for marker in errors)):
        raise AssertionError(f"{cmd} expected {expected}, exit {proc.returncode}\n{output}")
    return output


def bounded(binary, model, depth, bound, *options):
    """A successful bounded query needs a replay or a completed prefix."""
    expected = "Unknown" if depth is None else "Unsafe"
    output = run(binary, model, expected, "-a", "wlbmc", "-k", str(bound), *options)
    if depth is None:
        assert f"found no counterexample through bound {bound}" in output, (model, output)
    else:
        match = re.search(r"WL memory BMC concrete replay confirmed at depth (\d+)", output)
        assert match and int(match[1]) == depth, (model, depth, output)
    return output
