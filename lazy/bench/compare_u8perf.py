#!/usr/bin/env python3
# WP-U8perf: the tables of RESULTS-urp-u8perf.md.
#   python3 compare_u8perf.py NEW.tsv NOFUEL.tsv
# NEW: run.sh with sides old vlazy veager vlazy_fuel veager_fuel on this branch
# (vlazy/veager = the fuel-free engines with the tail-call node and the
# direct-style evaluator); NOFUEL: results/urp-nofuel.tsv (WP-U7i, same sides).
# Per row: verdicts, NEW totals (load / run), the urp-nofuel totals, the
# speedups nofuel/new (total, run) and the ratios new/fuelled (total, run;
# fuelled = NEW's *_fuel sides, measured in the same run).
import sys, collections
def load(f):
    d, rows = {}, []
    for l in open(f):
        if l.startswith('#') or not l.strip(): continue
        x = l.rstrip('\n').split('\t'); d[(x[0], x[1])] = x
        if x[0] not in rows: rows.append(x[0])
    return d, rows
u, rows = load(sys.argv[1]); nf, _ = load(sys.argv[2])
SIDES = ['old', 'vlazy', 'veager', 'vlazy_fuel', 'veager_fuel']
cnt = collections.defaultdict(collections.Counter)
for (r, s), x in u.items(): cnt[s][x[2]] += 1
for s in SIDES: print(f'- {s}: ' + ', '.join(f'{v} {n}' for v, n in sorted(cnt[s].items())))
for r in rows:
    vs = {u[(r, s)][2] for s in SIDES if (r, s) in u} & {'true', 'false'}
    if len(vs) > 1: print('- CONTRADICTION', r, vs)
    for s in ('vlazy', 'veager'):
        a, b = u.get((r, s)), nf.get((r, s))
        if a and b and a[2] != b[2]: print(f'- VERDICT CHANGE vs urp-nofuel {r} {s}: {b[2]} -> {a[2]}')
        c = u.get((r, s + '_fuel'))
        if a and c and a[2] != c[2]: print(f'- fuel-free vs fuelled {r} {s}: {a[2]} / {c[2]}')
def ok(x): return x is not None and not (x[2] == 'timeout' or x[2].startswith('error'))
def fmt(x, split=False):
    if x is None: return '-'
    if not ok(x): return x[2].split()[0]
    t = float(x[4]); v = '' if x[2] in ('true', 'false') else f' ({x[2]})'
    if split: return '%.3g (%.3g / %.3g)%s' % (t, float(x[8]), float(x[9]), v)
    return '%.3g%s' % (t, v)
def ratio(a, b, col=4):
    if not ok(a) or not ok(b): return '-'
    x, y = float(a[col]), float(b[col])
    return '%.2f' % (x / y) if y > 0 else '-'
print()
hdr = ['row', 'verdict (' + '/'.join(SIDES) + ')', 'old', 'vlazy', 'veager', 'vlazy (nofuel)', 'veager (nofuel)',
       'vlazy_fuel', 'veager_fuel', 'lazy: nofuel/new', 'run: nofuel/new', 'lazy: new/fuel', 'run: new/fuel',
       'eager: nofuel/new', 'eager: new/fuel']
print('| ' + ' | '.join(hdr) + ' |'); print('|' + '---|' * len(hdr))
for r in rows:
    vd = '/'.join((u[(r, s)][2][:1] if u[(r, s)][2] in ('true', 'false', 'none') else u[(r, s)][2][:2]) if (r, s) in u else '-' for s in SIDES)
    L, E, LF, EF = u.get((r, 'vlazy')), u.get((r, 'veager')), u.get((r, 'vlazy_fuel')), u.get((r, 'veager_fuel'))
    NL, NE = nf.get((r, 'vlazy')), nf.get((r, 'veager'))
    cells = [r, vd, fmt(u.get((r, 'old'))), fmt(L, True), fmt(E, True), fmt(NL, True), fmt(NE, True), fmt(LF, True), fmt(EF, True),
             ratio(NL, L), ratio(NL, L, 9), ratio(L, LF), ratio(L, LF, 9), ratio(NE, E), ratio(E, EF)]
    print('| ' + ' | '.join(cells) + ' |')
