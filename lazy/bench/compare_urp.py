#!/usr/bin/env python3
# WP-U5: the conversion table of RESULTS-urp.md from run.sh outputs.
#   python3 compare_urp.py NEW.tsv [REF.tsv] [--rows a,b,...]
# Verdict counts per side, contradictory verdicts (true vs false across sides)
# and verdicts against the row's expectation; then per row the median total
# ms (vlazy/veager: total (load / run)) of NEW's sides old fuelold vlazy veager
# and REF's (final-pr.tsv: old = the fuelled block) old vlazy veager.
import sys, collections
args = [a for a in sys.argv[1:] if not a.startswith('--rows')]
only = None
for a in sys.argv[1:]:
    if a.startswith('--rows='): only = a.split('=', 1)[1].split(',')
def load(f):
    d, rows = {}, []
    for l in open(f):
        if l.startswith('#') or not l.strip(): continue
        x = l.rstrip('\n').split('\t'); d[(x[0], x[1])] = x
        if x[0] not in rows: rows.append(x[0])
    return d, rows
u, rows = load(args[0])
p = load(args[1])[0] if len(args) > 1 else {}
NEW = ['old', 'fuelold', 'vlazy', 'veager']; REF = ['old', 'vlazy', 'veager']
cnt = collections.defaultdict(collections.Counter)
for (r, s), x in u.items(): cnt[s][x[2]] += 1
for s in NEW: print(f'- {s}: ' + ', '.join(f'{v} {n}' for v, n in sorted(cnt[s].items())))
for r in rows:
    vs = {u[(r, s)][2] for s in NEW if (r, s) in u} & {'true', 'false'}
    if len(vs) > 1: print('- CONTRADICTION', r, vs)
    for s in NEW:
        x = u.get((r, s))
        if x and len(x) > 15 and x[2] in ('true', 'false') and x[15] in ('true', 'false') and x[2] != x[15]:
            print('- UNEXPECTED', r, s, x[2], 'expected', x[15])
def fmt(x):
    if x is None: return '-'
    if x[2] == 'timeout' or x[2].startswith('error'): return x[2]
    t = float(x[4]); v = '' if x[2] in ('true', 'false') else f' ({x[2]})'
    if x[1] in ('vlazy', 'veager'): return '%.3g (%.3g / %.3g)%s' % (t, float(x[8]), float(x[9]), v)
    return '%.3g%s' % (t, v)
print()
print('| row | old (split) | fuelold | lazy | eager |' + (' ref old | ref lazy | ref eager |' if p else ''))
print('|---|---|---|---|---|' + ('---|---|---|' if p else ''))
for r in rows:
    if only and r not in only: continue
    line = f'| {r} | ' + ' | '.join(fmt(u.get((r, s))) for s in NEW) + ' |'
    if p: line += ' ' + ' | '.join(fmt(p.get((r, s))) for s in REF) + ' |'
    print(line)
