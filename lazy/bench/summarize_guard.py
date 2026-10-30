#!/usr/bin/env python3
# E0: compare two load_guard.sh runs.   summarize_guard.py BEFORE AFTER
# (prefixes; reads BEFORE-eslot.tsv, BEFORE-pad.tsv, AFTER-...).  Prints the
# per-row load/run before/after with ratios (eslot), the slot counts, and the
# padded-environment table (load / run ms per pad, before -> after).
import sys
def eslot(p):
    d = {}
    for l in open(p + '-eslot.tsv'):
        if not l.startswith('ESLOT'): continue
        f = l.rstrip('\n').split('\t')
        d[f[1]] = dict(load=float(f[3]), run=float(f[4]), ns=int(f[5]), nf=int(f[6]), tall=float(f[7]), tf=float(f[8]))
    return d
def pad(p):
    d = {}; env = {}; rows = []
    for l in open(p + '-pad.tsv'):
        if not l.startswith('PAD'): continue
        f = l.rstrip('\n').split('\t')
        d[(f[1], f[4], int(f[5]))] = (float(f[6]), float(f[7])); env[f[1]] = f[3]
        if f[1] not in rows: rows.append(f[1])
    return d, env, rows
def fm(x): return '<0.001' if x < 0.001 else '%.3g' % x
def ratio(a, b): return '-' if a < 0.001 or b < 0.001 else '%.2f' % (b / a)
b, a = sys.argv[1], sys.argv[2]
eb, ea = eslot(b), eslot(a)
print('| row | ng before / after | forced | load before | load after | ratio | run before | run after | ratio |')
print('|---|---|---|---|---|---|---|---|---|')
for r in eb:
    if r not in ea: continue
    x, y = eb[r], ea[r]
    print(f"| {r} | {x['ns']} / {y['ns']} | {x['nf']} / {y['nf']} | {fm(x['load'])} | {fm(y['load'])} | {ratio(x['load'], y['load'])} | "
          f"{fm(x['run'])} | {fm(y['run'])} | {ratio(x['run'], y['run'])} |")
pb, envb, rows = pad(b); pa, _, _ = pad(a)
keys = sorted({(h, k) for (_, h, k) in pb}, key=lambda hk: (hk[0] != 'head', hk[1]))
print()
print('| row (env) | ' + ' | '.join(f'+{k} {h}' for (h, k) in keys) + ' |')
print('|---|' + '---|' * len(keys))
for r in rows:
    cells = []
    for (h, k) in keys:
        x = pb.get((r, h, k)); y = pa.get((r, h, k))
        cells.append('-' if not x or not y else f'{fm(x[0])} → {fm(y[0])} / {fm(x[1])} → {fm(y[1])}')
    print(f'| {r} ({envb[r]}) | ' + ' | '.join(cells) + ' |')
