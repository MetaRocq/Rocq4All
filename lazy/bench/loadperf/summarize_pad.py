#!/usr/bin/env python3
# Table of pad_scale.sh's output: load / run ms with K declarations added
# before (head) or after (tail) the row's environment.
import sys
d = {}
for l in open(sys.argv[1]):
    if not l.startswith('PAD'): continue
    f = l.rstrip('\n').split('\t')
    d[(f[1], f[8], f[4], int(f[5]))] = (float(f[6]), float(f[7])); d[(f[1], 'env')] = f[3]
rows = []
for k in d:
    if k[1] == 'env' and k[0] not in rows: rows.append(k[0])
print("| row (own env) | build | +0 | +1000 head | +4000 head | +16000 head | +16000 tail | load slope (head) |")
print("|---|---|---|---|---|---|---|---|")
for r in rows:
    for b in ["u", "i"]:
        if (r, b, 'head', 0) not in d: continue
        c = lambda h, k: "%.3g / %.3g" % d[(r, b, h, k)]
        sl = (d[(r, b, 'head', 16000)][0] - d[(r, b, 'head', 0)][0]) / 16000 * 1e3
        print(f"| {r} ({d[(r, 'env')]}) | {b} | {c('head', 0)} | {c('head', 1000)} | {c('head', 4000)} | {c('head', 16000)} | {c('tail', 16000)} | {sl:.2f} µs/decl |")
