#!/usr/bin/env python3
# WP-U5: medians of run_pipeline.sh's output (also reads final-pr-pipeline.tsv):
#   python3 summarize_pipeline.py OUT.tsv
# one markdown row per (input, flag): verdict(s), median wall s per engine,
# median max RSS MB per engine.
import sys, statistics
from collections import OrderedDict
rows = OrderedDict()
engines = []
for line in open(sys.argv[1]):
    if line.startswith('#') or not line.strip():
        continue
    f = line.rstrip('\n').split('\t')
    if len(f) < 6:
        continue
    name, flag, eng, _, verdict, usage = f[:6]
    if eng not in engines:
        engines.append(eng)
    d = rows.setdefault((name, flag), {})
    t = usage.split()
    d.setdefault(eng, []).append((verdict, float(t[0]) if t else float('nan'),
                                  int(t[1]) / 1024 if len(t) > 1 else float('nan')))
print('| input | verdict | ' + ' | '.join(engines) + ' | max RSS MB ' + ' / '.join(engines) + ' |')
print('|---|---|' + '---|' * len(engines) + '---|')
for (name, flag), d in rows.items():
    verdicts = sorted({v for e in d for (v, _, _) in d[e]})
    wall = ['%.2f' % statistics.median(w for _, w, _ in d[e]) if e in d else '-' for e in engines]
    rss = ['%.0f' % statistics.median(m for _, _, m in d[e]) if e in d else '-' for e in engines]
    print(f'| {name} `{flag}` | {"/".join(verdicts)} | ' + ' | '.join(wall) + ' | ' + ' / '.join(rss) + ' |')
