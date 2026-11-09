#!/usr/bin/env python3
"""Bounded experimental mutual-import and public-checker replay regressions."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MUTUAL = Path(sys.argv[1] if len(sys.argv) > 1 else 'pipeline/mutual_checker.exe').resolve()
CHECKER = Path(sys.argv[2] if len(sys.argv) > 2 else 'pipeline/checker.exe').resolve()
READER = Path(sys.argv[3]).resolve() if len(sys.argv) > 3 else None
ENV = dict(os.environ, OCAMLRUNPARAM='b,l=512M')
COUNT = 0


def run(label, source, expected, verify=None):
    global COUNT
    with tempfile.TemporaryDirectory(prefix='mutual-import-test-') as tmp:
        out = Path(tmp) / 'checked.ndjson'
        if isinstance(source, list):
            source_path = Path(tmp) / 'input.ndjson'
            source_path.write_text(''.join(json.dumps(x, ensure_ascii=False) + '\n' for x in source))
        else:
            source_path = HERE / source
        p = subprocess.run([str(MUTUAL), str(source_path), str(out)], capture_output=True,
                           text=True, timeout=60, env=ENV)
        if p.returncode != expected:
            raise AssertionError(f'{label}: expected {expected}, got {p.returncode}\n{p.stdout}\n{p.stderr}')
        if expected == 0:
            rows = [json.loads(s) for s in out.read_text().splitlines()]
            if verify:
                verify(rows)
            replay = subprocess.run([str(CHECKER), str(out), str(Path(tmp) / 'replay.ndjson')],
                                    capture_output=True, text=True, timeout=60, env=ENV)
            if READER and verify:
                read = subprocess.run([str(READER), str(out), str(source_path)], capture_output=True,
                                      text=True, timeout=60, env=ENV)
                if read.returncode:
                    raise AssertionError(f'{label}: canonical source/native inventory read-back failed: {read.stderr}')
            if replay.returncode:
                raise AssertionError(f'{label}: public raw-environment replay failed: {replay.stderr}')
        COUNT += 1
        print(f'PASS {label}', flush=True)


def verify_counts(expected):
    def verify(rows):
        counts = [len(x['rinductive']['bodies']) for x in rows if 'rinductive' in x]
        fix_sizes = {len(x['fix']['defs']) for x in rows if 'fix' in x}
        for count in expected:
            assert count in counts, (expected, counts)
            assert count in fix_sizes, ('missing native recursor group', count, fix_sizes)
        names = {x['in']: x['str']['str'] for x in rows if 'in' in x and 'str' in x}
        recursors = [x['rconst'] for x in rows if 'rconst' in x
                     and '"rec"' in names.get(x['rconst']['name'], '')]
        assert recursors and all(c['body'] is not None for c in recursors), 'temporary recursor signature escaped'
    return verify


run('parameterized and three-family mutual blocks', 'MutualInductives.ndjson', 0, verify_counts([2, 3]))
def verify_nonrecursive(rows):
    verify_counts([2])(rows)
    blocks = [r['rinductive'] for r in rows if 'rinductive' in r and len(r['rinductive']['bodies']) == 2]
    assert blocks and all(b['finite'] == 'finite' for b in blocks), blocks


run('nonrecursive mutual families preserve source metadata', 'MutualNonrecursive.ndjson', 0, verify_nonrecursive)
run('CSLib generated mutual below families', 'MutualBelow.ndjson', 0, verify_counts([2]))
run('open constructor equations with an auxiliary mutual cycle', 'MutualRecursorEquations.ndjson', 0, verify_counts([3]))
run('nested rose/list auxiliary recursor equations', 'NestedRecursorEquations.ndjson', 0)
run('ordinary singleton/nested input compatibility', 'ProofRecordEta.ndjson', 0)
BASE = [json.loads(s) for s in (HERE / 'MutualInductives.ndjson').read_text().splitlines()]


if READER:
    # A readable inventory is insufficient: changing just a source rule must
    # fail canonical comparison against the original accepted checked output.
    with tempfile.TemporaryDirectory() as tmp:
        original = HERE / 'MutualInductives.ndjson'
        checked = Path(tmp) / 'checked.ndjson'
        accepted = subprocess.run([str(MUTUAL), str(original), str(checked)],
                                  capture_output=True, text=True, timeout=60, env=ENV)
        assert accepted.returncode == 0, accepted.stderr
        changed = copy.deepcopy(BASE)
        sort = next(row['ie'] for row in changed if 'sort' in row)
        block = next(row['inductive'] for row in changed
                     if 'inductive' in row and len(row['inductive']['types']) > 1)
        block['recs'][0]['rules'][0]['rhs'] = sort
        source = Path(tmp) / 'changed-source.ndjson'
        source.write_text(''.join(json.dumps(row, ensure_ascii=False) + '\n' for row in changed))
        compared = subprocess.run([str(READER), str(checked), str(source)],
                                 capture_output=True, text=True, timeout=60, env=ENV)
        assert compared.returncode == 1, (compared.stdout, compared.stderr)
        assert 'canonical source recursor mismatch' in compared.stderr, compared.stderr
        COUNT += 1
        print('PASS canonical comparison detects a changed source rule', flush=True)
        wrong_source = subprocess.run([str(READER), str(checked), str(HERE / 'ProofRecordEta.ndjson')],
                                      capture_output=True, text=True, timeout=60, env=ENV)
        assert wrong_source.returncode == 1, (wrong_source.stdout, wrong_source.stderr)
        assert 'source supplies no native mutual recursors' in wrong_source.stderr, wrong_source.stderr
        COUNT += 1
        print('PASS canonical comparison refuses an unrelated singleton source', flush=True)



def mutate(label, change, expected=1):
    rows = copy.deepcopy(BASE)
    block = next(x['inductive'] for x in rows if 'inductive' in x and len(x['inductive']['types']) > 1)
    change(block)
    run(label, rows, expected)


mutate('false consistent recursion metadata', lambda b: [t.update(isRec=not t['isRec']) for t in b['types']])
mutate('inconsistent mutual recursion flags', lambda b: b['types'][1].update(isRec=not b['types'][0]['isRec']))
mutate('wrong family inventory', lambda b: b['types'][1].update(all=[b['types'][1]['name']]))
mutate('wrong recursor family inventory', lambda b: b['recs'][0].update(all=[]))
mutate('missing mutual recursor', lambda b: b['recs'].pop())
mutate('wrong motive count', lambda b: b['recs'][0].update(numMotives=1))
mutate('wrong minor count', lambda b: b['recs'][0].update(numMinors=0))
mutate('wrong constructor index', lambda b: b['ctors'][0].update(cidx=37))
mutate('wrong constructor owner', lambda b: b['ctors'][0].update(induct=b['types'][1]['name']))
mutate('wrong constructor field count', lambda b: b['ctors'][0].update(numFields=17))
mutate('wrong rule field count', lambda b: b['recs'][0]['rules'][0].update(nfields=17))
mutate('duplicate rule', lambda b: b['recs'][0]['rules'].append(copy.deepcopy(b['recs'][0]['rules'][0])))
mutate('missing rule', lambda b: b['recs'][0]['rules'].pop())
mutate('unsupported unsafe mutual member', lambda b: b['types'][0].update(isUnsafe=True))
mutate('unsupported nested mutual member', lambda b: b['types'][0].update(numNested=1), 2)
print(f'all {COUNT} mutual checks passed')
