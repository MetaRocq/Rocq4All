#!/usr/bin/env python3
# WP-U8drv: the tables of RESULTS-urp-u8drv.md.
#   python3 compare_u8drv.py NEW.tsv BEFORE.tsv
# NEW: run.sh with sides old vlazy veager vlazy_fuel veager_fuel on this branch
# (vlazy/veager = the fuel-free engines with the direct-style driver and ops);
# BEFORE: results/urp-u8perf.tsv (WP-U8perf, same sides).
# Per row: verdicts, NEW totals (load / run) for the fuel-free sides, BEFORE's totals,
# the fuelled totals of NEW's run (*_fuel), and the ratios new/before and new/fuelled
# (total), for lazy and eager.
import sys, collections
def load(f):
    d, rows = {}, []
    for l in open(f):
        if l.startswith('#') or not l.strip(): continue
        x = l.rstrip('\n').split('\t'); d[(x[0], x[1])] = x
        if x[0] not in rows: rows.append(x[0])
    return d, rows
u, rows = load(sys.argv[1]); bf, _ = load(sys.argv[2])
SIDES = ['old', 'vlazy', 'veager', 'vlazy_fuel', 'veager_fuel']
cnt = collections.defaultdict(collections.Counter)
for (r, s), x in u.items(): cnt[s][x[2]] += 1
for s in SIDES: print(f'- {s}: ' + ', '.join(f'{v} {n}' for v, n in sorted(cnt[s].items())))
for r in rows:
    vs = {u[(r, s)][2] for s in SIDES if (r, s) in u} & {'true', 'false'}
    if len(vs) > 1: print('- CONTRADICTION', r, vs)
    for s in ('vlazy', 'veager'):
        a, b = u.get((r, s)), bf.get((r, s))
        if a and b and a[2] != b[2]: print(f'- VERDICT CHANGE vs u8perf {r} {s}: {b[2]} -> {a[2]}')
        c = u.get((r, s + '_fuel'))
        if a and c and a[2] != c[2]: print(f'- fuel-free vs fuelled {r} {s}: {a[2]} / {c[2]}')
def tot(x):
    if x is None: return None
    if x[2] == 'timeout': return 'timeout'
    try: return float(x[4])
    except Exception: return None
def lr(x):
    try: return f' ({float(x[8]):.3g} / {float(x[9]):.3g})'
    except Exception: return ''
def fmt(v): return '-' if v is None else (v if isinstance(v, str) else f'{v:.3g}')
def ratio(a, b):
    if isinstance(a, float) and isinstance(b, float) and b > 0: return f'{a / b:.2f}'
    return '-'
print()
print('| row | verdict (old/vlazy/veager/vlazy_fuel/veager_fuel) | vlazy before | vlazy after (load / run) | vlazy fuelled'
      ' | after/before | after/fuelled | veager before | veager after | veager fuelled | after/before | after/fuelled |')
print('|---|---|---|---|---|---|---|---|---|---|---|---|')
for r in rows:
    v = '/'.join((u[(r, s)][2][:1] if u[(r, s)][2] != 'timeout' else 'ti') if (r, s) in u else '?' for s in SIDES)
    cells = []
    for s in ('vlazy', 'veager'):
        a, b, c = tot(u.get((r, s))), tot(bf.get((r, s))), tot(u.get((r, s + '_fuel')))
        after = fmt(a) + (lr(u[(r, s)]) if s == 'vlazy' and isinstance(a, float) else '')
        cells += [fmt(b), after, fmt(c), ratio(a, b), ratio(a, c)]
    print(f'| {r} | {v} | ' + ' | '.join(cells) + ' |')
