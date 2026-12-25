"""Exercise the real runner with small, controllable solver subprocesses."""

from contextlib import redirect_stderr
import importlib.util
import io
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import queue
import threading
import unittest


SCRIPTS = Path(__file__).resolve().parents[1] / 'scripts'
FAKE_SOLVER = r'''
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

model = Path(sys.argv[1])
name = sys.argv[sys.argv.index('-a') + 1]
spec = json.loads(model.read_text())[name]
pids = model.parent / 'pids'
if spec.get('ignore_term'):
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
elif 'term_stdout' in spec:
    def stop(sig, frame):
        print(spec['term_stdout'], flush=True)
        sys.exit(sig)
    signal.signal(signal.SIGTERM, stop)
if spec.get('child'):
    child_path = pids / (name + '.child')
    code = ('import os, signal, time; from pathlib import Path; '
            'signal.signal(signal.SIGTERM, signal.SIG_IGN); '
            'Path(' + repr(str(child_path)) + ').write_text(str(os.getpid())); '
            'time.sleep(60)')
    subprocess.Popen([sys.executable, '-c', code])
    while not child_path.exists():
        time.sleep(0.005)
Path('intermediate.txt').write_text(name)
if '-w' in sys.argv:
    output = Path(sys.argv[sys.argv.index('-w') + 1])
    (output / 'trace.cex').write_text(name)
(pids / name).write_text(json.dumps({'pid': os.getpid(), 'cwd': os.getcwd(), 'argv': sys.argv,
                                    'memory_limit': resource.getrlimit(resource.RLIMIT_AS)}))
while any(not (pids / other).exists() for other in spec.get('barrier', [])):
    time.sleep(0.005)
if 'prefix' in spec:
    print(spec['prefix'], flush=True)
if spec.get('large_output'):
    for _ in range(64):
        print('x' * 4096, flush=True)
        print('y' * 4096, file=sys.stderr, flush=True)
time.sleep(spec.get('delay', 0))
if 'allocate_mb' in spec:
    try:
        allocation = bytearray(spec['allocate_mb'] * 1024 * 1024)
    except MemoryError:
        print('Memory allocation rejected', file=sys.stderr, flush=True)
        sys.exit(12)
    print('Memory allocation succeeded', file=sys.stderr, flush=True)
if 'stdout' in spec:
    print(spec['stdout'], flush=True)
if 'stderr' in spec:
    print(spec['stderr'], file=sys.stderr, flush=True)
if spec.get('forever'):
    while True:
        time.sleep(1)
sys.exit(spec.get('exit', 0))
'''


@unittest.skipUnless(sys.platform.startswith('linux'), 'Linux process groups required')
class PortfolioTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='carat portfolio test ')
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.scripts = self.root / 'scripts'
        self.scripts.mkdir()
        shutil.copy2(str(SCRIPTS / 'portfolio.py'), str(self.scripts / 'portfolio.py'))
        self.fake = self.root / 'fake carat'
        self.fake.write_text('#!' + sys.executable + '\n' + FAKE_SOLVER)
        self.fake.chmod(0o755)
        self.model = self.root / 'model with spaces.btor2'
        self.pids = self.root / 'pids'
        self.pids.mkdir()
        self.scratch = self.root / 'scratch'
        self.scratch.mkdir()
        self.env = dict(os.environ, TMPDIR=str(self.scratch), PYTHONDONTWRITEBYTECODE='1')
        self.processes = []
        self.addCleanup(self.cleanup_processes)

    def cleanup_processes(self):
        # Ensure a failed regression does not leave its fake solvers running.
        for path in self.pids.iterdir():
            try:
                data = json.loads(path.read_text())
                pid = data if isinstance(data, int) else data['pid']
                os.kill(pid, signal.SIGKILL)
            except (ProcessLookupError, ValueError):
                pass
        for proc in self.processes:
            if proc.poll() is None:
                proc.kill()
            proc.communicate(timeout=5)

    def configure(self, cases, profile='safety'):
        self.model.write_text(json.dumps(cases))
        config = {
            'common_args': ['-v', '1'],
            'workers': [{'name': name, 'args': ['-a', name]} for name in cases],
        }
        (self.scripts / ('portfolio_' + profile + '.json')).write_text(json.dumps(config))

    def command(self, *args, profile='safety'):
        selection = ['--type', profile] if profile is not None else []
        return [sys.executable, str(self.scripts / 'portfolio.py'),
                str(self.model), *selection, '--carat', str(self.fake), *args]

    def run_portfolio(self, *args, profile='safety'):
        proc = subprocess.Popen(self.command(*args, profile=profile), cwd=str(self.root),
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                text=True, env=self.env)
        self.processes.append(proc)
        stdout, stderr = proc.communicate(timeout=10)
        return proc.returncode, stdout, stderr

    def assert_stopped(self, name):
        data = json.loads((self.pids / name).read_text())
        pid = data if isinstance(data, int) else data['pid']
        stat = Path('/proc') / str(pid) / 'stat'
        if stat.exists():
            # An orphan may briefly remain a zombie until PID 1 reaps it.
            self.assertEqual(stat.read_text().rsplit(')', 1)[1].split()[0], 'Z')

    def test_first_safe_cleans_process_group_and_temporary_files(self):
        self.configure({
            'slow': {'forever': True, 'ignore_term': True, 'child': True},
            'winner': {'stdout': 'Safe', 'barrier': ['slow']},
        })
        path = self.scripts / 'portfolio_safety.json'
        config = json.loads(path.read_text())
        config['memory_limit_mb'] = 128
        path.write_text(json.dumps(config))
        code, stdout, stderr = self.run_portfolio()
        self.assertEqual((code, stdout), (0, 'Safe\n'))
        self.assertIn('[winner] completed: Safe', stderr)
        self.assert_stopped('slow')
        self.assert_stopped('slow.child')
        self.assertEqual(list(self.scratch.iterdir()), [])

    def test_reports_all_exit_reasons_and_empty_output_by_default(self):
        self.configure({
            'unknown': {'stdout': 'Unknown'},
            'broken': {'stderr': 'solver failed', 'exit': 7},
            'silent': {'forever': True, 'ignore_term': True},
            'cancelled': {'forever': True, 'term_stdout': 'Unknown'},
            'winner': {'stdout': 'Unsafe', 'delay': 0.2,
                       'barrier': ['unknown', 'broken', 'silent', 'cancelled']},
        })
        code, stdout, stderr = self.run_portfolio()
        self.assertEqual((code, stdout), (0, 'Unsafe\n'))
        for name in ('unknown', 'broken', 'silent', 'cancelled', 'winner'):
            self.assertEqual(stderr.count('[' + name + ']'), 1)
        self.assertIn('[unknown] completed: Unknown', stderr)
        self.assertIn('[broken] failed: abnormal exit (exit=7)', stderr)
        self.assertIn('solver failed', stderr)
        self.assertIn('[silent] terminated by portfolio: winner=winner', stderr)
        self.assertIn('(no output)', stderr)
        self.assertIn('[cancelled] terminated by portfolio: winner=winner (exit=15)', stderr)
        self.assertIn('[winner] completed: Unsafe', stderr)
        self.assert_stopped('silent')
        self.assert_stopped('cancelled')

    def test_only_final_stdout_with_successful_exit_is_a_result(self):
        self.configure({
            'abstract': {'stdout': 'SAFE: abstract proof\nUNSAFE: abstract cex\nSafe\nUnknown',
                         'stderr': 'Unsafe'},
            'badexit': {'stdout': 'Unsafe', 'exit': 3},
            'trailing': {'stdout': 'Safe\nnot a final result'},
        })
        code, stdout, stderr = self.run_portfolio()
        self.assertEqual((code, stdout), (2, 'Unknown\n'))
        self.assertIn('[abstract] completed: Unknown', stderr)
        self.assertIn('[badexit] failed: abnormal exit', stderr)
        self.assertIn('[trailing] failed: missing final', stderr)

    def test_all_failures_are_not_a_successful_unknown(self):
        self.configure({'broken': {'exit': 1}, 'missing': {}})
        self.assertEqual(self.run_portfolio()[:2], (1, 'Unknown\n'))

    def test_large_logs_do_not_block_solvers(self):
        self.configure({'winner': {'large_output': True, 'stdout': 'Safe'}})
        code, stdout, stderr = self.run_portfolio()
        self.assertEqual((code, stdout), (0, 'Safe\n'))
        self.assertEqual(stderr.count('x' * 4096), 64)
        self.assertEqual(stderr.count('y' * 4096), 64)

    def test_witness_and_retained_logs_are_isolated(self):
        self.configure({
            'loser': {'forever': True},
            'winner': {'stdout': 'Unsafe', 'barrier': ['loser']},
        })
        logs, witness = self.root / 'saved logs', self.root / 'saved witness'
        code, stdout, stderr = self.run_portfolio('--log-dir', str(logs), '-w', str(witness))
        self.assertEqual((code, stdout), (0, 'Unsafe\n'))
        self.assertIn('Witness: 1 file(s) copied', stderr)
        self.assertEqual((witness / 'trace.cex').read_text(), 'winner')
        runs = list(logs.iterdir())
        self.assertEqual(len(runs), 1)
        for name in ('winner', 'loser'):
            task = runs[0] / name
            self.assertEqual((task / 'intermediate.txt').read_text(), name)
            self.assertEqual((task / 'witness' / 'trace.cex').read_text(), name)
            self.assertTrue((task / 'stdout.log').is_file())
            self.assertTrue((task / 'stderr.log').is_file())
            argv = json.loads((self.pids / name).read_text())['argv']
            self.assertEqual(argv[argv.index('-v') + 1], '1')

    def test_sigint_and_sigterm_clean_up_workers(self):
        for sig in (signal.SIGINT, signal.SIGTERM):
            with self.subTest(signal=sig):
                for path in self.pids.iterdir():
                    path.unlink()
                self.configure({'slow': {'forever': True, 'ignore_term': True}})
                proc = subprocess.Popen(self.command(), stdout=subprocess.PIPE,
                                        stderr=subprocess.PIPE, text=True, env=self.env)
                self.processes.append(proc)
                deadline = time.monotonic() + 5
                while not (self.pids / 'slow').exists() and time.monotonic() < deadline:
                    time.sleep(0.01)
                self.assertTrue((self.pids / 'slow').exists())
                proc.send_signal(sig)
                stdout, stderr = proc.communicate(timeout=5)
                self.assertEqual((proc.returncode, stdout), (128 + sig, 'Unknown\n'))
                self.assertIn('terminated by portfolio: received ' + sig.name, stderr)
                self.assert_stopped('slow')
                self.assertEqual(list(self.scratch.iterdir()), [])

    def test_all_workers_and_profile_selection(self):
        for profile in ('safety', 'array', 'liveness'):
            with self.subTest(profile=profile):
                self.model = self.root / ('model.aag' if profile == 'liveness' else 'model.btor2')
                # Distinct worker names/results verify the chosen JSON is loaded.
                name = profile + '-winner'
                other = profile + '-other'
                result = 'Unsafe' if profile == 'array' else 'Safe'
                self.configure({
                    name: {'stdout': result, 'barrier': [other]},
                    other: {'stdout': 'Unknown'},
                }, profile)
                code, stdout, stderr = self.run_portfolio(profile=profile)
                self.assertEqual((code, stdout), (0, result + '\n'))
                self.assertIn('[' + name + '] completed: ' + result, stderr)
                self.assertTrue((self.pids / other).exists())
                self.assertEqual(stderr.count('[' + other + ']'), 1)

    def test_rejects_reserved_options_before_starting_any_workers(self):
        self.configure({'winner': {'stdout': 'Safe'}})
        path = self.scripts / 'portfolio_safety.json'
        config = json.loads(path.read_text())
        for option in ('-w/other', '--wl-bitblast-only=other.aig', '--bmc_cnf', '--help'):
            with self.subTest(option=option):
                config['workers'][0]['args'] = ['-a', 'winner', option]
                path.write_text(json.dumps(config))
                code, stdout, stderr = self.run_portfolio()
                self.assertEqual((code, stdout), (1, 'Unknown\n'))
                self.assertIn('not a portfolio solver option', stderr)
                self.assertEqual(list(self.pids.iterdir()), [])

    def test_missing_executable(self):
        self.configure({'winner': {'stdout': 'Safe'}})
        self.fake.unlink()
        code, stdout, stderr = self.run_portfolio()
        self.assertEqual((code, stdout), (1, 'Unknown\n'))
        self.assertIn('not found or not executable', stderr)

    def test_input_symlink_preserves_frontend_extension(self):
        self.configure({'winner': {'stdout': 'Safe'}})
        target = self.root / 'source.data'
        self.model.rename(target)
        self.model.symlink_to(target)
        self.assertEqual(self.run_portfolio()[:2], (0, 'Safe\n'))

    def test_executable_that_cannot_be_started(self):
        self.configure({'first': {}, 'second': {}})
        self.fake.write_text('not an executable format\n')
        code, stdout, stderr = self.run_portfolio()
        self.assertEqual((code, stdout), (1, 'Unknown\n'))
        for name in ('first', 'second'):
            self.assertIn('[' + name + '] failed: cannot start:', stderr)
        self.assertEqual(list(self.scratch.iterdir()), [])

    def test_cleanup_includes_children_of_an_already_finished_worker(self):
        self.configure({
            'orphan': {'stdout': 'Unknown', 'child': True},
            'winner': {'stdout': 'Safe', 'barrier': ['orphan'], 'delay': 0.1},
        })
        self.assertEqual(self.run_portfolio()[:2], (0, 'Safe\n'))
        self.assert_stopped('orphan.child')

    def test_conflicting_completed_results_are_an_error(self):
        self.configure({'safe': {'stdout': 'Safe'}, 'unsafe': {'stdout': 'Unsafe'}})
        spec = importlib.util.spec_from_file_location('portfolio_under_test', self.scripts / 'portfolio.py')
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        wait = runner._wait_for_task
        barrier = threading.Barrier(2)

        def deliver_after_both_exit(task, completed):
            # Reproduce both solvers exiting before the coordinator observes
            # either result, without relying on scheduler timing.
            local = queue.Queue()
            wait(task, local)
            barrier.wait(timeout=5)
            completed.put(local.get_nowait())

        runner._wait_for_task = deliver_after_both_exit
        directory = self.root / 'conflicting-run'
        directory.mkdir()
        with redirect_stderr(io.StringIO()), self.assertRaisesRegex(ValueError, 'conflicting Safe and Unsafe'):
            runner._run(self.fake, self.model,
                        [('safe', ['-a', 'safe'], 0), ('unsafe', ['-a', 'unsafe'], 0)],
                        directory, False, [])
        self.assert_stopped('safe')
        self.assert_stopped('unsafe')

    def test_type_is_required_and_validated(self):
        self.configure({'winner': {'stdout': 'Safe'}})
        for profile, message in ((None, 'required: --type'), ('other', 'invalid choice')):
            with self.subTest(profile=profile):
                code, stdout, stderr = self.run_portfolio(profile=profile)
                self.assertEqual((code, stdout), (2, ''))
                self.assertIn(message, stderr)
                self.assertEqual(list(self.pids.iterdir()), [])

    def test_model_is_required(self):
        for args in ([], ['--type', 'safety']):
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(self.scripts / 'portfolio.py'), *args],
                    capture_output=True, text=True, env=self.env, timeout=5,
                )
                self.assertEqual((result.returncode, result.stdout), (2, ''))
                self.assertIn('required: model', result.stderr)
                self.assertEqual(list(self.pids.iterdir()), [])

    def test_help_does_not_require_type_or_model(self):
        for option in ('-h', '--help'):
            with self.subTest(option=option):
                result = subprocess.run(
                    [sys.executable, str(self.scripts / 'portfolio.py'), option],
                    capture_output=True, text=True, env=self.env, timeout=5,
                )
                self.assertEqual((result.returncode, result.stderr), (0, ''))
                self.assertIn('-h, --help', result.stdout)
                self.assertIn('--type {safety,array,liveness}', result.stdout)
                self.assertIn('Both --type and the input model are required.', result.stdout)
                self.assertIn('Examples:', result.stdout)
                self.assertEqual(list(self.pids.iterdir()), [])

    def test_verbosity_option_is_removed(self):
        self.configure({'winner': {'stdout': 'Safe'}})
        code, stdout, stderr = self.run_portfolio('-v', '1')
        self.assertEqual((code, stdout), (2, ''))
        self.assertIn('unrecognized arguments: -v 1', stderr)
        self.assertEqual(list(self.pids.iterdir()), [])

    def test_profile_checks_supported_extension(self):
        self.model = self.root / 'model.aag'
        self.configure({'winner': {'stdout': 'Safe'}}, 'array')
        code, stdout, stderr = self.run_portfolio(profile='array')
        self.assertEqual((code, stdout), (1, 'Unknown\n'))
        self.assertIn('expected an existing .btor2 model', stderr)
        self.assertEqual(list(self.pids.iterdir()), [])

    def test_memory_limit_default_override_and_zero(self):
        self.configure({name: {'stdout': 'Unknown'} for name in ('default', 'override', 'unlimited')})
        path = self.scripts / 'portfolio_safety.json'
        config = json.loads(path.read_text())
        config['memory_limit_mb'] = 128
        config['workers'][1]['memory_limit_mb'] = 192
        config['workers'][2]['memory_limit_mb'] = 0
        path.write_text(json.dumps(config))
        inherited = resource.getrlimit(resource.RLIMIT_AS)
        code, stdout, stderr = self.run_portfolio()
        self.assertEqual((code, stdout), (2, 'Unknown\n'))
        for name, megabytes in (('default', 128), ('override', 192)):
            limit = min([megabytes * 1024 * 1024] +
                        [value for value in inherited if value != resource.RLIM_INFINITY])
            actual = json.loads((self.pids / name).read_text())['memory_limit']
            self.assertEqual(actual, [limit, limit])
            self.assertIn('Memory limit: {} bytes (RLIMIT_AS)'.format(limit), stderr)
        actual = json.loads((self.pids / 'unlimited').read_text())['memory_limit']
        self.assertEqual(actual, list(inherited))

    def test_memory_allocation_failure_does_not_stop_other_workers(self):
        self.configure({
            'limited': {'allocate_mb': 96, 'stdout': 'Safe'},
            'winner': {'allocate_mb': 96, 'stdout': 'Unsafe', 'delay': 0.2, 'barrier': ['limited']},
        })
        path = self.scripts / 'portfolio_safety.json'
        config = json.loads(path.read_text())
        config['memory_limit_mb'] = 64
        config['workers'][1]['memory_limit_mb'] = 192
        path.write_text(json.dumps(config))
        code, stdout, stderr = self.run_portfolio()
        self.assertEqual((code, stdout), (0, 'Unsafe\n'))
        self.assertIn('[limited] failed: abnormal exit (exit=12)', stderr)
        self.assertIn('Memory allocation rejected', stderr)
        self.assertIn('[winner] completed: Unsafe', stderr)
        self.assertIn('Memory allocation succeeded', stderr)

    def test_invalid_memory_limits_fail_before_starting_workers(self):
        self.configure({'worker': {'stdout': 'Safe'}})
        path = self.scripts / 'portfolio_safety.json'
        original = path.read_text()
        for scope in ('default', 'worker'):
            for value in (-1, 1.5, '128', True, None, 2 ** 64):
                with self.subTest(scope=scope, value=value):
                    config = json.loads(original)
                    target = config if scope == 'default' else config['workers'][0]
                    target['memory_limit_mb'] = value
                    path.write_text(json.dumps(config))
                    code, stdout, stderr = self.run_portfolio()
                    self.assertEqual((code, stdout), (1, 'Unknown\n'))
                    self.assertIn('memory_limit_mb must be a non-negative integer', stderr)
                    self.assertEqual(list(self.pids.iterdir()), [])

    def test_memory_limit_preserves_stricter_inherited_limit(self):
        self.configure({'worker': {'stdout': 'Unknown'}})
        path = self.scripts / 'portfolio_safety.json'
        config = json.loads(path.read_text())
        config['memory_limit_mb'] = 1024
        path.write_text(json.dumps(config))
        # Limit the coordinator in a fresh process; the worker must not loosen
        # this inherited cap even though its JSON requests a larger one.
        launcher = (
            'import os, resource, sys; '
            'resource.setrlimit(resource.RLIMIT_AS, (512 * 1024 * 1024,) * 2); '
            'os.execv(sys.argv[1], sys.argv[1:])'
        )
        proc = subprocess.Popen([sys.executable, '-c', launcher, *self.command()],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=self.env)
        self.processes.append(proc)
        stdout, stderr = proc.communicate(timeout=10)
        self.assertEqual((proc.returncode, stdout), (2, 'Unknown\n'), stderr)
        actual = json.loads((self.pids / 'worker').read_text())['memory_limit']
        self.assertEqual(actual, [512 * 1024 * 1024] * 2)


if __name__ == '__main__':
    unittest.main()
