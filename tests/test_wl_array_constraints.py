#!/usr/bin/env python3
"""Array-input equality constraints: CEGAR, exact BMC, and scalar references.

Run from the repository root. Models, commands, logs and results.json are saved
under --output. Timeouts/Unknown on CEGAR are reported as INCOMPLETE, never PASS;
the process exits nonzero for either incomplete runs or incorrect results.
No full-array fallback or production-code change is assumed by these tests.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

from test_wl_memory_bmc import Model


@dataclass
class Case:
    name: str
    model: Model
    expected: str
    depth: int
    description: str


def uniform(width, value=1):
    m = Model(flatten=width <= 4)
    data = m.const(2, value)
    memory = m.state(2, width, data)
    m.meta('next', memory, memory)
    incoming = m.input(2, width)
    m.constraint(m.op('eq', incoming, memory))
    return m, memory, incoming, data


def cases():
    result = []
    for width in (2, 32, 80):
        m, memory, incoming, data = uniform(width, 0)
        m.bad(m.const(1, 1))
        result.append(Case(f'zero_equal_sat_bv{width}', m, 'Unsafe', 0,
                           'Input equals an all-zero held array; a legal bad exists at frame 0.'))

        m, memory, incoming, data = uniform(width)
        m.bad(m.const(1, 1))
        result.append(Case(f'nonzero_equal_sat_bv{width}', m, 'Unsafe', 0,
                           'Input must be 1 at every address; bad is unconditionally true.'))

        m, memory, incoming, data = uniform(width)
        index = m.input(width)
        m.bad(m.op('neq', m.read(incoming, index), data))
        result.append(Case(f'equal_read_safe_bv{width}', m, 'Safe', 1,
                           'Array equality forbids a differing read at any input address.'))

        m, memory, incoming, data = uniform(width)
        # Exercise normalized neq and transitive constraints on a second input.
        other = m.input(2, width)
        m.constraint(m.op('not', m.op('neq', other, incoming)))
        m.bad(m.const(1, 1))
        result.append(Case(f'equality_chain_sat_bv{width}', m, 'Unsafe', 0,
                           'Two input arrays constrained equal to each other and to an all-one state.'))

        m, memory, incoming, data = uniform(width, 0)
        ones = m.state(2, width, m.const(2, 1))
        m.meta('next', ones, ones)
        m.constraint(m.op('eq', incoming, ones))
        m.bad(m.const(1, 1))
        result.append(Case(f'contradictory_equalities_safe_bv{width}', m, 'Safe', 1,
                           'An input cannot equal both uniform zero and uniform one arrays.'))

        m = Model(flatten=width <= 4)
        zero = m.const(2, 0)
        memory = m.state(2, width, zero)
        m.meta('next', memory, memory)
        incoming = m.input(2, width)
        expression = memory
        # Three concrete differences from a zero completion, with native symbolic
        # write addresses. The scalar constraints keep these addresses distinct.
        for address, value in ((0, 1), (1, 2), (2, 3)):
            index = m.input(width)
            m.constraint(m.op('eq', index, m.const(width, address)))
            expression = m.write(expression, index, m.const(2, value))
        m.constraint(m.op('eq', incoming, expression))
        m.bad(m.const(1, 1))
        result.append(Case(f'three_writes_sat_bv{width}', m, 'Unsafe', 0,
                           'Input equals a zero array with three nonzero writes; multiple difference addresses.'))

        for safe in (True, False):
            m = Model(flatten=width <= 4)
            zero, one = m.const(2, 0), m.const(2, 1)
            memory = m.state(2, width, zero)
            incoming, index = m.input(2, width), m.input(width)
            ready = m.ready()
            # The write moves between addresses 0 and 1; input arrays are fresh
            # each frame, but the old store must survive in the following state.
            m.constraint(m.op('eq', index, m.ite(ready, m.const(width, 1), m.const(width, 0))))
            m.constraint(m.op('eq', incoming, m.write(memory, index, one)))
            m.meta('next', memory, incoming)
            saved = m.state(width, init=m.const(width, 0))
            m.meta('next', saved, index)
            property_value = m.op('neq' if safe else 'eq', m.read(memory, saved), one)
            m.bad(m.op('and', ready, property_value))
            name = 'relational_next_safe' if safe else 'relational_next_sat'
            result.append(Case(f'{name}_bv{width}', m, 'Safe' if safe else 'Unsafe', 1,
                               'constraint(input == write(state,index,1)); next(state)=input; check the previous write.'))

    # Small finite domains reveal how the number of selected points grows.
    for width in (1, 3, 4):
        m, memory, incoming, data = uniform(width)
        m.bad(m.const(1, 1))
        result.append(Case(f'nonzero_equal_sat_bv{width}', m, 'Unsafe', 0,
                           'Uniform nonzero input equality, for finite-domain growth measurement.'))

    m = Model()
    ones = m.state(2, 2, m.const(2, 1))
    m.meta('next', ones, ones)
    switching = m.state(2, 2, m.const(2, 0))
    m.meta('next', switching, ones)
    fresh = m.input(2, 2)
    m.constraint(m.op('eq', fresh, switching))
    m.bad(m.ready())
    result.append(Case('changing_equal_input_sat_bv2', m, 'Unsafe', 1,
                       'A constrained input changes from all zero to all one on the next frame.'))
    return result


def execute(command, log, timeout, env):
    started = time.monotonic()
    timed_out = False
    with log.open('w') as stream:
        process = subprocess.Popen([str(x) for x in command], stdout=stream,
                                   stderr=subprocess.STDOUT, env=env, start_new_session=True)
        try:
            process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            # Terminate only this test's process group, including any children.
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
    text = log.read_text(errors='replace')
    matches = re.findall(r'^(Safe|Unsafe|Unknown)$', text, re.MULTILINE)
    result = 'Timeout' if timed_out else matches[-1] if matches else 'NoResult'
    refinements = [int(n) for n in re.findall(r'word-level array refinement (\d+)', text)]
    selectors = [int(n) for n in re.findall(r'selectors=(\d+)', text)]
    reasons = re.findall(r'^.*(?:Unknown:|incomplete:|reload failed:|verification Unknown).*$', text, re.MULTILINE)
    return dict(command=[str(x) for x in command], result=result, returncode=process.returncode,
                seconds=round(time.monotonic()-started, 3), refinements=max(refinements or [0]),
                selectors=max(selectors or [0]), confirmed='confirmed' in text,
                reason=reasons[-1] if reasons else '', log=str(log)), text


def assess(case, role, record, text):
    if record['result'] == 'Timeout':
        return 'INCOMPLETE'
    if record['returncode'] != 0 or record['result'] == 'NoResult':
        return 'ERROR'
    expected = case.expected
    if role == 'exact' and expected == 'Safe':
        # A completed finite proof is not an unbounded Safe verdict.
        return 'PASS' if record['result'] == 'Unknown' and f'through bound {case.depth}' in text else 'ERROR'
    if record['result'] == 'Unknown':
        return 'INCOMPLETE'
    if record['result'] != expected:
        return 'ERROR'
    if expected == 'Unsafe' and role != 'scalar' and not record['confirmed']:
        return 'ERROR'
    return 'PASS'


def main():
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, default=root/'build/carat')
    parser.add_argument('--reference-binary', type=Path, help='Reference checker (defaults to --binary)')
    parser.add_argument('--output', type=Path, default=root/'refs/array_constraint_validation')
    parser.add_argument('--timeout', type=float, default=5)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--case', help='Select case names by regular expression')
    parser.add_argument('--configs', nargs='+', choices=('default', 'no-resize', 'no-coi'),
                        default=['default', 'no-resize', 'no-coi'])
    args = parser.parse_args()
    if args.reference_binary is None:
        args.reference_binary = args.binary
    if args.timeout <= 0 or args.jobs < 1:
        parser.error('timeout and jobs must be positive')
    selected = [c for c in cases() if not args.case or re.search(args.case, c.name)]
    if not selected:
        parser.error('no matching cases')
    args.output.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env['LD_LIBRARY_PATH'] = str(root/'deps/btor2tools/build/lib')+':'+env.get('LD_LIBRARY_PATH', '')
    records, tasks, manifest = [], [], []
    for case in selected:
        native = args.output/(case.name+'.btor2')
        native.write_text('\n'.join(case.model.native.lines)+'\n')
        manifest.append(dict(name=case.name, expected=case.expected, depth=case.depth,
                             description=case.description, scalarized=case.model.flatten))
        exact = [args.reference_binary, '-a', 'wlbmc', '-s', 'minicore', '-v', 1, '-k', case.depth, native]
        tasks.append((case, 'exact', 'reference', exact))
        if case.model.flatten:
            flat = args.output/(case.name+'.flat.btor2')
            flat.write_text('\n'.join(case.model.flat.lines)+'\n')
            scalar = [args.reference_binary, '-a', 'ic3', '-s', 'minicore', '--wl-no-package-resize', flat]
            tasks.append((case, 'scalar', 'reference', scalar))
        for config in args.configs:
            command = [args.binary, '-a', 'ic3', '-s', 'minicore', '-v', 1]
            if config == 'no-resize':command.append('--wl-no-package-resize')
            if config == 'no-coi':command.append('--wl-no-coi')
            tasks.append((case, 'cegar', config, command+[native]))
    (args.output/'cases.json').write_text(json.dumps(manifest, indent=2)+'\n')

    def task(item):
        case, role, config, command = item
        log = args.output/f'{case.name}.{role}.{config}.log'
        record, text = execute(command, log, args.timeout, env)
        record.update(case=case.name, expected=case.expected, role=role, config=config,
                      status=assess(case, role, record, text))
        return record

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for record in pool.map(task, tasks):
            records.append(record)
            print('{status} {case} {role}/{config}: {result}, refinements={refinements}, '
                  'selectors={selectors}, {seconds}s'.format(**record), flush=True)
            (args.output/'results.json').write_text(json.dumps(records, indent=2)+'\n')
    counts = {status:sum(r['status']==status for r in records) for status in ('PASS', 'INCOMPLETE', 'ERROR')}
    print(json.dumps(dict(cases=len(selected), runs=len(records), **counts)), flush=True)
    return 1 if counts['ERROR'] else 2 if counts['INCOMPLETE'] else 0


if __name__ == '__main__':
    raise SystemExit(main())
