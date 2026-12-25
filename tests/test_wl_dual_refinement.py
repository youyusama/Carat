#!/usr/bin/env python3
"""Unified greedy production checks (historical filename retained for scripts)."""
import argparse
import os
import subprocess
import tempfile
from pathlib import Path
from test_wl_memory_bmc import Model, run, verdict

p = argparse.ArgumentParser()
p.add_argument('--binary', default='build/carat')
p.add_argument('--skip-aiger', action='store_true', help='Skip bundled legacy AIGER I/O under UBSan')
a = p.parse_args()
env = os.environ.copy()
env['LD_LIBRARY_PATH'] = str(Path('deps/btor2tools/build/lib').resolve())
checks = 0
with tempfile.TemporaryDirectory(prefix='unified-refinement-') as tmp:
    path = Path(tmp) / 'model.btor2'

    def check(m, expected):
        global checks
        path.write_text('\n'.join(m.native.lines) + '\n')
        for alg in ('ic3', 'fcar', 'bcar', 'kind', 'bmc'):
            out = run([a.binary, '-a', alg, '-s', 'minicore', '-v', '1', '-k', '4', '--wl-no-coi', path], env, 40)
            allowed = {'Unknown'} if expected == 'Safe' and alg == 'bmc' else ({'Safe', 'Unknown'} if expected == 'Safe' and alg == 'kind' else {expected})
            assert verdict(out) in allowed, (alg, expected, out)
            if expected == 'Unsafe':
                assert 'SourceIR Verify' in out, out
            assert 'joint fallback' not in out and 'forced read-greedy' not in out, out
            checks += 1

    for width in (2, 32, 80):
        m = Model(flatten=width <= 3); z = m.const(1, 0); root = m.state(1, width, z); i = m.input(width)
        m.meta('next', root, root); m.bad(m.read(root, i)); check(m, 'Safe')
    # Dependent addresses/data and synchronous updates remain on the same path.
    m = Model(); z = m.const(2, 0); mem = m.state(2, 2, z); p = m.input(2); r = m.read(mem, p); q = m.read(mem, r)
    m.meta('next', mem, m.write(mem, p, m.op('and', q, z))); m.bad(m.op('neq', q, z)); check(m, 'Safe')
    m = Model(); o = m.const(1, 1); mem = m.state(1, 2, o); choice = m.state(1); p = m.input(2)
    m.meta('next', mem, mem); m.bad(m.op('and', m.read(mem, p), choice)); check(m, 'Unsafe')
    # A zero reference need not find the bug immediately; selected points seed later candidates.
    m = Model(); mem = m.state(1, 2); p = m.input(2); m.meta('next', mem, mem); m.bad(m.read(mem, p)); check(m, 'Unsafe')
    m = Model(); z = m.const(1, 0); mem = m.state(1, 2, z); p = m.input(2); saved = m.state(1, init=z)
    m.meta('next', mem, mem); m.meta('next', saved, m.read(mem, p)); m.bad(saved); check(m, 'Safe')
    m = Model(); z = m.const(1, 0); p = m.input(2); x = m.state(1, 2, z); y = m.state(1, 2, z)
    m.meta('next', x, x); m.meta('next', y, y); m.bad(m.op('or', m.read(x, p), m.read(y, p))); check(m, 'Safe')
    # Formerly ineligible array shapes now use unified greedy.
    m = Model(); x = m.input(1, 2); p = m.input(2); m.bad(m.read(x, p)); check(m, 'Unsafe')
    m = Model(); x = m.state(1, 2); y = m.state(1, 2); p = m.input(2)
    m.meta('next', x, y); m.meta('next', y, y); m.bad(m.read(x, p)); check(m, 'Unsafe')
    m = Model(); x = m.state(1, 2); p = m.input(2); m.bad(m.read(x, p)); check(m, 'Unsafe')
    m = Model(); x = m.state(1, 2); m.meta('next', x, x); m.bad(m.op('eq', x, x)); check(m, 'Unsafe')
    m = Model(); y = m.state(1, 2); x = m.state(1, 2); p = m.input(2)
    m.meta('init', x, y); m.meta('next', x, x); m.meta('next', y, y); m.bad(m.read(x, p)); check(m, 'Unsafe')
    # Read-free false equality/inequality and background differences.
    m = Model(); z = m.const(1, 0); o = m.const(1, 1); x = m.state(1, 2, z); i = m.input(2)
    m.meta('next', x, x); m.bad(m.op('eq', x, m.write(x, i, o))); check(m, 'Safe')
    m = Model(); z = m.const(1, 0); x = m.state(1, 2, z); m.meta('next', x, x)
    m.bad(m.op('neq', x, x)); check(m, 'Safe')
    m = Model(); z = m.const(1, 0); o = m.const(1, 1); x = m.state(1, 2, z); y = m.state(1, 2, o)
    m.meta('next', x, x); m.meta('next', y, y); m.bad(m.op('eq', x, y)); check(m, 'Safe')
    # A COI-dead array does not bypass final source verification.
    m = Model(); m.input(1, 2); m.bad(m.const(1, 1)); path.write_text('\n'.join(m.native.lines) + '\n')
    out = run([a.binary, '-a', 'ic3', '-v', '1', path], env, 40)
    assert verdict(out) == 'Unsafe' and 'SourceIR Verify' in out, out; checks += 1
    # Independent exact WLBMC, scalar BTOR2 and AIGER flows retain their behavior.
    m = Model(); x = m.input(1, 2); i = m.input(2); m.bad(m.read(x, i)); path.write_text('\n'.join(m.native.lines) + '\n')
    out = run([a.binary, '-a', 'wlbmc', '-k', '0', path], env, 40)
    assert verdict(out) == 'Unsafe', out; checks += 1
    path.write_text('1 sort bitvec 1\n2 one 1\n3 bad 2\n')
    out = run([a.binary, '-a', 'ic3', path], env, 40)
    assert verdict(out) == 'Unsafe', out; checks += 1
    if not a.skip_aiger:
        aig = Path(tmp) / 'scalar.aig'
        run([a.binary, '--wl-bitblast-only', aig, path], env, 40)
        out = run([a.binary, '-a', 'ic3', aig], env, 40)
        assert verdict(out) == 'Unsafe', out; checks += 1
    rejected = subprocess.run([a.binary, '--wl-array-refinement=joint', path], env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=40)
    assert rejected.returncode != 0, rejected.stdout; checks += 1
print(f'PASS {checks} unified greedy production checks')
