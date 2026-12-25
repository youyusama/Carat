#!/usr/bin/env bash
set -euo pipefail

carat="${1:-./build/carat}"
root="$(cd "$(dirname "$0")/.." && pwd)"
export LD_LIBRARY_PATH="$root/deps/btor2tools/build/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

run_expect() {
    local expected="$1"
    local model="$2"
    shift 2
    local output
    if ! output="$("$carat" -v 1 -s minicore "$@" "$model")" ||
       [[ "${output##*$'\n'}" != "$expected" ]]; then
        printf '%s expected %s\n%s\n' "$model" "$expected" "$output" >&2
        return 1
    fi
    if [[ "$model" == */array*_unsafe.btor2 && "$output" != *"confirmed by SourceIR Verify"* ]]; then
        printf 'Missing source trace confirmation for %s\n%s\n' "$model" "$output" >&2
        return 1
    fi
}

run_expect Safe "$root/tests/btor2/array_safe.btor2" -a ic3
run_expect Unsafe "$root/tests/btor2/array_unsafe.btor2" -a ic3
run_expect Safe "$root/tests/btor2/array_equality_repair_safe.btor2" -a ic3
run_expect Unsafe "$root/tests/btor2/array_equality_unsafe.btor2" -a ic3
run_expect Safe "$root/tests/btor2/package_resize_safe.btor2" -a ic3
run_expect Unsafe "$root/tests/btor2/package_resize_unsafe.btor2" -a ic3
run_expect Unsafe "$root/tests/btor2/bitvector_unsafe.btor2" -a ic3

run_expect Unsafe "$root/tests/btor2/bitvector_unsafe.btor2" -a bmc -k 1 -w "$tmp"
"$root/deps/btor2tools/build/bin/btorsim" -c \
    "$root/tests/btor2/bitvector_unsafe.btor2" \
    "$tmp/bitvector_unsafe.btor2.cexb"

# The array Unsafe check above includes internal WLSimulator verification.
# No array witness export or patched btorsim is needed for this smoke test.
