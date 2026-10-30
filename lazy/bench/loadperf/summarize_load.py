#!/usr/bin/env python3
# RESULTS-load tables from load-stages.tsv (load_table.sh) and
# load-eslot.tsv (eslot_all.sh):  summarize_load.py STAGES ESLOT
import sys, re
stages = {}
for line in open(sys.argv[1]):
    if line.startswith('#') or not line.strip(): continue
    f = line.rstrip('\n').split('\t')
    if len(f) < 7:  # the plain run timed out (fold_Nadd's vlazy)
        f = f[:3] + ['timeout', '', '', ''] + f[4:]
    row, b, env, verdict, wall, load, run = f[:7]
    st = {}
    for m in re.finditer(r'(\S+)=([\d.]+)\[([\d.]+)\]', f[7] if len(f) > 7 else ''):
        st[m.group(1)] = (float(m.group(2)), float(m.group(3)))
    stages[(row, b)] = dict(env=env, verdict=verdict, wall=wall, load=load, run=run, st=st)
eslot = {}
for line in open(sys.argv[2]):
    if not line.startswith('ESLOT'): continue
    f = line.rstrip('\n').split('\t')
    eslot[f[1]] = dict(load=float(f[3]), run=float(f[4]), ns=int(f[5]), nf=int(f[6]),
                       tall=float(f[7]), tf=float(f[8]), rall=int(f[9]), rf=int(f[10]))
rows = []
for (row, b) in stages:
    if row not in rows: rows.append(row)
def g(st, k): return st.get(k, (0.0, 0))[0]
def fm(x):
    if x == '' or x is None: return '-'
    x = float(x)
    return '<0.001' if x < 0.001 else ('%.3g' % x)
print('### Table 1: load split per row (ms per load; unary build = checker.exe numerals)\n')
print('Plain harness: `load`/`run` (median of 7).  Instrumented harness (timers on, ~10-30% overhead on rows with many closure steps): '
      'closure DFS (steps), of which lookups; mk_prog = translation of all closure bodies + goal + tables + checks.  '
      '`int load` = the int-numeral build\'s plain load.\n')
print('| row | env | load | run | int load | closure (steps) | lookups (n) | trans bodies | trans goal | checks | tables+lindex | ng | forced | trans forced |')
print('|---|---|---|---|---|---|---|---|---|---|---|---|---|---|')
for row in rows:
    u = stages.get((row, 'u')); i = stages.get((row, 'i'))
    if not u: continue
    st = u['st']
    e = eslot.get(row)
    if not st:
        print(f"| {row} | {u['env']} | {fm(u['load'])} | {fm(u['run'])} | {fm(i['load']) if i else '-'} | - | - | - | - | - | - | - | - | - |"); continue
    print(f"| {row} | {u['env']} | {fm(u['load'])} | {fm(u['run'])} | {fm(i['load']) if i else '-'} | "
          f"{fm(g(st,'closure'))} ({int(st.get('closure',(0,0))[1])}) | {fm(g(st,'lookup(tred_lookup)'))} ({int(st.get('lookup(tred_lookup)',(0,0))[1])}) | "
          f"{fm(g(st,'mk_prog.trans_bodies'))} | {fm(g(st,'mk_prog.trans_goal'))} | {fm(g(st,'mk_prog.checks'))} | "
          f"{fm(g(st,'mk_prog.tables')+g(st,'mk_prog.lindex')+g(st,'mk_prog.readings')+g(st,'mk_prog.mreadings'))} | "
          f"{e['ns'] if e else '-'} | {e['nf'] if e else '-'} | {fm(e['tf']) if e else '-'} |")

# Table 2: E's bound per row (needs the kernel numbers: KERNEL=kernel.tsv of
# RESULTS-kernel, field 5 = median ms of side kernel_conv)
import os
kern = {}
kf = os.environ.get('KERNEL')
if kf:
    for line in open(kf):
        if line.startswith('#'): continue
        f = line.rstrip('\n').split('\t')
        if len(f) > 4 and f[1] == 'kernel_conv':
            try: kern[f[0]] = float(f[4])
            except ValueError: pass
print('\n### Table 2: what design E leaves of the load (unary build, ms; bounds from Table 1)\n')
print('E-load low = translation of the goal; E-load high = + interning the goal\'s constructor/inductive leaves (today\'s st_fold, '
      'which also folds the closure\'s bodies: an over-estimate).  E-run extra = translation of the slots the run forced '
      '(today paid in the load).  `load+run` today vs `E total` = E-load high + run + E-run extra.  k = kernel lazy (RESULTS-kernel).\n')
print('| row | env | ng / forced | load today | E-load low | E-load high | E-run extra | load+run today | E total | k |')
print('|---|---|---|---|---|---|---|---|---|---|')
for row in rows:
    u = stages.get((row, 'u'))
    if not u or not u['st'] or u['load'] == '': continue
    st = u['st']; e = eslot.get(row)
    lo = g(st, 'mk_prog.trans_goal'); hi = lo + g(st, 'closure.st_fold')
    tf = e['tf'] if e else 0.0
    today = float(u['load']) + float(u['run'])
    etot = hi + float(u['run']) + tf
    k = kern.get(row)
    print(f"| {row} | {u['env']} | {e['ns'] if e else '-'} / {e['nf'] if e else '-'} | {fm(u['load'])} | {fm(lo)} | {fm(hi)} | {fm(tf)} | "
          f"{fm(today)} | {fm(etot)} | {fm(k) if k is not None else '-'} |")
