#!/usr/bin/env python3
"""Compare the opt-in closure executor with the original completed checker."""
from pathlib import Path
import hashlib
import os
import resource
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parent
CHECKER = ROOT / 'checker.exe'
TIMEOUT = int(os.environ.get('R4A_TIMEOUT', '180'))
_, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))

def execute(data, flags, directory, mode):
    source = directory / f'{mode}.input'
    output = directory / f'{mode}.checked'
    source.write_bytes(data)
    result = subprocess.run([str(CHECKER), *flags, *(['--cclosure'] if mode == 'closure' else []), str(source), str(output)], capture_output=True, timeout=TIMEOUT)
    assert result.returncode in (0, 1, 2), (result.returncode, result.stderr)
    return result, output.read_bytes() if output.exists() else None

def compare(case):
    label, data, flags = case
    with tempfile.TemporaryDirectory(prefix='rocq4all-cclosure-') as work:
        work = Path(work)
        original, before = execute(data, flags, work, 'reference')
        closure, after = execute(data, flags, work, 'closure')
        assert (original.returncode, original.stdout, original.stderr, before) == (closure.returncode, closure.stdout, closure.stderr, after), label
        if closure.returncode == 0:
            assert after, label
            checked = work / 'closure.checked'
            digest = hashlib.sha256(after).hexdigest()
            replay = subprocess.run([str(CHECKER), '--rocq', '--cclosure', *[x for x in flags if x in ('--prop', '--sprop')], str(checked)], capture_output=True, timeout=TIMEOUT)
            assert replay.returncode == 0, (label, replay.stderr)
            assert hashlib.sha256(checked.read_bytes()).hexdigest() == digest
    return label

with tempfile.TemporaryDirectory(prefix='rocq4all-cclosure-corpus-') as work:
    work = Path(work)
    subprocess.run([str(ROOT / 'export_tests.exe'), str(work)], check=True)
    cases = []
    for line in (work / 'manifest').read_text().splitlines():
        name, mode, _ = line.split()
        path = work / f'{name}.ndjson'
        cases.append((name, path.read_bytes(), ['--' + flag for flag in mode.split(',')]))
    fixtures = ['NightlyStringLiteral', 'NightlyDecisionFrame', 'SameHeadCongruence', 'ProjectionOrder', 'NatLinearScheduling', 'FixFEqNightly', 'NestedMutual']
    for name in fixtures:
        path = ROOT.parent / 'tools/lean-template-import/tests' / f'{name}.ndjson'
        for incremental in [False, True]:
            flags = ['--lean', *(['--incremental'] if incremental else [])]
            cases.append((name + (' incremental' if incremental else ''), path.read_bytes(), flags))
    with ThreadPoolExecutor(max_workers=3) as executor:
        list(executor.map(compare, cases))
    print(f'PASS closure executor ({len(cases)} exact reference/closure outcomes and checked outputs, accepted raw replay)')
