# Carat tests

Normal builds leave `BUILD_TESTING` off. After running `./setup.sh` from the
repository root, configure a separate test directory once.

```sh
cmake -S . -B build-test -DBUILD_TESTING=ON -DCMAKE_BUILD_TYPE=Debug -DUSE_LLD=OFF
```

When a feature or fix is ready, run the module checks.

```sh
cmake --build build-test --target check -j 4
```

Each target rebuilds its prerequisites and invokes CTest with the corresponding
label. A build error, failed check or timeout returns a nonzero status. The
timeouts guard against hangs. There are no timing or speedup assertions.

| Target | CTest label | Scope |
| --- | --- | --- |
| `check` | `module` | Fixed C++ checks. Builds only the tested components and fixtures. |
| `check-integration` | `integration` | Checker internals, fixed BTOR2 regressions, CLI options, witness replay and MemoryBMC |
| `check-extended` | `extended` | Explicit reachability, scalar expansion, seeded models and backend comparisons |

The last two suites use Python 3.8+ and the `carat` executable from the same
build directory. Integration also uses Bash and the `btorsim` built by
`setup.sh`. Use these targets explicitly when the change warrants them.

```sh
cmake --build build-test --target check-integration -j 4
cmake --build build-test --target check-extended -j 4
```

To rerun just one test, build its prerequisites and filter CTest by name.
Unfiltered `ctest` runs **all three suites** and uses binaries already on disk.
Use `-V` to see successful test output and counts.

```sh
cmake --build build-test --target test_wl_simulator
(cd build-test && ctest -R '^test_wl_simulator$' --output-on-failure)
```

## Coverage

- **Modules.** MiniCore phase hints, scalar and array simulation, bounded
  unrolling, array equality IR and simplification with trace reconstruction.
  The [array CEGAR checks](wordlevel/array_cegar/README.md) cover static linkage,
  finite rules, coverage encodings, read replay, representative slots, rewrites
  and selection. The combined `check-array-cegar` target also includes precision
  rebuilding and two differential tests from the other suites.
- **PackageResize.** The [30 fixed models](wordlevel/package_resize) cover
  free initialization, missing transitions, copies, cycles, conditional updates,
  frozen selectors and array cells. [The regression driver](wordlevel/test_package_resize.py)
  checks the verdict with resizing on and off, the bounded replay depth and
  actual widths. In particular, `keep-color` must shrink both 32-bit ports to
  one bit. [RestoreTrace checks](wordlevel/package_resize/restore.cpp) exercise
  split ports, incomplete assignments and cyclic initialization.
- **Array simplification and COI.** [Six models](wordlevel/array_simplify/models)
  cover algebraic and definition-based simplification, flag combinations and
  recovery of removed input IDs 9 and 22. The two collision cases require
  confirmed SourceIR traces at depth 0 and 1 respectively.
- **Checker integration.** [IC3](test_ic3_invariant.cpp) checks invariant
  shrinking and the [CLI driver](test_ic3_invariant.py) checks witness export.
  [BTOR2 smoke](run_btor2_smoke.sh) covers array equality before and after
  [repair](btor2/array_equality_repair_safe.md), both PackageResize verdicts
  and bit-vector witness replay.
- **MemoryBMC.** [Encoding checks](wordlevel/test_emm_encoding.cpp) exercise
  CNF propagation and read dependencies. [Batch checks](wordlevel/test_memory_bmc_batches.cpp)
  cover partial batches, unextendible prefixes and witness endpoints.
  The [CLI checks](test_wl_memory_bmc.py) use `--memory-only --random 40` and
  compare bounded results to scalar models. A completed bound with no
  counterexample yields `Unknown`.
- **Extended.** The [array differential suite](wordlevel/array_cegar/differential.py)
  and [backend matrix](wordlevel/array_cegar/backend_fuzz.py) use explicit
  reachability. The [scalar generator](wordlevel/package_resize/scalar_fuzz.py)
  checks 640 seeds with resizing on and off. The [two-bit array generator](wordlevel/test_multibit_arrays.py)
  enumerates 60 models and checks MemoryBMC through the terminal frame.
  To also run their 480 IC3 configurations, use a Release test build and run
  `python3 -E -B tests/wordlevel/test_multibit_arrays.py <build-dir>/carat --ic3`.

## Standalone checks

Run these scripts individually from the repository root. They stay outside
CTest. The portfolio tests use controlled Linux subprocesses. The word-level
scripts run additional algorithm combinations and may take longer.

```sh
python3 -E -B tests/test_portfolio.py
python3 -E -B tests/test_wl_dual_refinement.py --binary build-test/carat
python3 -E -B tests/test_wl_cegar.py --binary build-test/carat --quick --random 0
python3 -E -B tests/test_wl_array_constraints.py --binary build-test/carat --output build-test/array-constraints
```

## Adding an existing test

Register the test in [CMakeLists.txt](CMakeLists.txt). For a deterministic C++
module, use `carat_module_test(target source [libraries...])`. For a checker
test, register its command with `carat_test` and add its build prerequisites to
the matching suite. Use the current build's targets and absolute fixture paths.
Give each process its own temporary directory for generated models and logs.
Keep persistent reports under the build directory.
