#!/usr/bin/env python3
# WP-U7i: the tables of RESULTS-urp-nofuel.md from a run.sh output with sides
# old fuelold vlazy veager vlazy_fuel veager_fuel (vlazy/veager = the fuel-free
# engines, *_fuel = the fuelled blocks, for comparison only).
#   python3 compare_nofuel.py NEW.tsv [REF.tsv]
# Verdict counts per side, contradictions (true vs false across sides), verdicts
# against the row's expectation, verdict changes fuel-free vs fuelled; then per
# row: verdict and median total ms (engines: total (load / run)) and the ratios
# fuel-free / fuelled (total, load, run).  REF (optional, e.g. final-pr.tsv):
# its vlazy (the lv-lazy-pr engine) as one more column.
import sys, collections
def load(f):
    d, rows = {}, []
    for l in open(f):
        if l.startswith('#') or not l.strip(): continue
        x = l.rstrip('\n').split('\t'); d[(x[0], x[1])] = x
        if x[0] not in rows: rows.append(x[0])
    return d, rows
u, rows = load(sys.argv[1])
ref = load(sys.argv[2])[0] if len(sys.argv) > 2 else {}
SIDES = ['old', 'fuelold', 'vlazy', 'veager', 'vlazy_fuel', 'veager_fuel']
SIDES = [s for s in SIDES if any((r, s) in u for r in rows)]
cnt = collections.defaultdict(collections.Counter)
for (r, s), x in u.items(): cnt[s][x[2]] += 1
for s in SIDES: print(f'- {s}: ' + ', '.join(f'{v} {n}' for v, n in sorted(cnt[s].items())))
for r in rows:
    vs = {u[(r, s)][2] for s in SIDES if (r, s) in u} & {'true', 'false'}
    if len(vs) > 1: print('- CONTRADICTION', r, vs)
    for s in SIDES:
        x = u.get((r, s))
        if x and len(x) > 15 and x[2] in ('true', 'false') and x[15] in ('true', 'false') and x[2] != x[15]:
            print('- UNEXPECTED', r, s, x[2], 'expected', x[15])
    for e in ('vlazy', 'veager'):
        a, b = u.get((r, e)), u.get((r, e + '_fuel'))
        if a and b and a[2] != b[2]: print(f'- VERDICT CHANGE {r} {e}: fuel-free {a[2]} / fuelled {b[2]}')
def num(x):
    return None if x is None or x[2] in ('timeout',) or x[2].startswith('error') else float(x[4])
def fmt(x, split=False):
    if x is None: return '-'
    if x[2] == 'timeout' or x[2].startswith('error'): return x[2].split()[0]
    t = float(x[4]); v = '' if x[2] in ('true', 'false') else f' ({x[2]})'
    if split: return '%.3g (%.3g / %.3g)%s' % (t, float(x[8]), float(x[9]), v)
    return '%.3g%s' % (t, v)
def ratio(a, b, col=4):
    if not a or not b or a[2] in ('timeout',) or b[2] in ('timeout',) or a[2].startswith('error') or b[2].startswith('error'): return '-'
    x, y = float(a[col]), float(b[col])
    return '%.2f' % (x / y) if y > 0 else '-'
print()
hdr = ['row', 'verdict (' + '/'.join(SIDES) + ')'] + [s for s in SIDES] + (['ref lazy (final-pr)'] if ref else []) + \
      ['lazy/lazyF', 'load', 'run', 'eager/eagerF']
print('| ' + ' | '.join(hdr) + ' |'); print('|' + '---|' * len(hdr))
for r in rows:
    vd = '/'.join((u[(r, s)][2][:1] if u[(r, s)][2] in ('true', 'false', 'none') else u[(r, s)][2][:2]) if (r, s) in u else '-' for s in SIDES)
    cells = [r, vd] + [fmt(u.get((r, s)), s.startswith('v')) for s in SIDES]
    if ref: cells.append(fmt(ref.get((r, 'vlazy')), True))
    a, b = u.get((r, 'vlazy')), u.get((r, 'vlazy_fuel'))
    cells += [ratio(a, b), ratio(a, b, 8), ratio(a, b, 9), ratio(u.get((r, 'veager')), u.get((r, 'veager_fuel')))]
    print('| ' + ' | '.join(cells) + ' |')
