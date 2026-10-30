#!/usr/bin/env python3
# Table of pipe_split.sh's output (results/load-pipeline.txt): per input with
# at least one engine load: process time (instrumented checker, total_s),
# engine entries (calls of en_compare/en_types/en_head, shortcuts included),
# loads, load / closure / mk_prog / run ms, engine share, mean |decls| and ng.
import re, sys
print('| input | verdict | time ms | entries | loads | load ms (closure / mk_prog) | run ms | engine share | mean env / ng |')
print('|---|---|---|---|---|---|---|---|---|')
for line in open(sys.argv[1]):
    f = line.rstrip('\n').split('\t')
    if len(f) < 7: continue
    name, flag, eng, verd = f[:4]
    lp = f[6]
    m = re.search(r'entries compare (\d+) types (\d+) head (\d+).*total_s ([\d.]+) loads (\d+).*load_ms ([\d.]+) \[closure ([\d.]+) \((\d+) steps\) mk_prog ([\d.]+)\] runs (\d+) \(none (\d+)\) run_ms ([\d.]+).*sum_env (\d+) sum_ng (\d+)', lp)
    if not m: continue
    c, t, h, tot, loads, lm, cl, steps, mk, runs, rn, rm, se, sn = m.groups()
    if loads == '0': continue
    tot = float(tot) * 1e3
    print(f"| {name} `{flag}` ({eng}) | {verd} | {tot:.1f} | {int(c)+int(t)+int(h)} | {loads} | {float(lm):.2f} ({float(cl):.2f} / {float(mk):.2f}) | "
          f"{float(rm):.2f} | {100*(float(lm)+float(rm))/tot:.1f}% | {int(se)/int(loads):.0f} / {int(sn)/int(loads):.1f} |")
