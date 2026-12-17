#!/usr/bin/env python3
"""PROTOTYPE (WP-V1): the RESULTS-value.md tables from run.sh TSVs.
Usage: summarize_value.py DEFAULT.tsv ROCQGC.tsv"""
import sys
import os
SIDES = os.environ.get("SIDES", "old evalue evalue-eager evalue-on evproto").split()
# Rocq's lazy (ms), from lp-B2's RESULTS.md (same machine, run_rocq.sh)
ROCQ = {"mul30":"<1","mul100":"3","fold200":"660","rev1000":"293","map200":"1","fold10_delta":"<1",
"open_mul":"<1","A1_fin_proofs":"3","A2_fin_proj":"1","A3_fin_free":"1","B1_search_proofs":"2",
"B3_search_free":"9","C1_gcd_wf":"1","C2_vrev":"1","D_pfilter":"6","E2_tauto":"<1","kchain20k":"28",
"kchain100k":"431","fold_Nadd":"52","church_mul":"3","church_exp":"18","dead_arg":"<1","shared_let":"7",
"open_add":"1","mr_string_of_kername":"<1","mr_string_of_nat":"1","add200":"<1","rev10":"<1","fact8":"20",
"zmul":"<1","ack23":"<1","share_beta":"<1","mul30_neq":"<1","fact8_neq":"19"}
def load(f):
    d = {}; order = []
    for l in open(f):
        if l.startswith("#"): continue
        c = l.rstrip("\n").split("\t")
        if len(c) < 3: continue
        if c[0] not in order: order.append(c[0])
        d[(c[0], c[1])] = c
    return d, order
def ms(c):
    if c is None: return "—"
    if c[2] in ("timeout", "error"): return c[2]
    return c[4]
def verdict(c):
    if c is None: return "—"
    return c[2] if c[2] not in ("timeout","error") else c[2]
def fl(x):
    try: return float(x)
    except: return None
def ratio(o, v):
    a, b = fl(ms(o)), fl(ms(v))
    if a is None or b is None or b == 0: return "—"
    return "%.2fx" % (a / b)
def table(f, title):
    d, order = load(f)
    print("### " + title + "\n")
    cols = [x for x in SIDES]
    print("| row | " + " | ".join(("**%s** (load / cmp)" % c) if c == "evalue" else c for c in cols) + " | old/evalue | old/best value side | Rocq lazy | verdicts (" + "/".join(cols) + ") |")
    print("|---|" + "---|" * (len(cols) + 4))
    disagree = []
    for r in order:
        cs = {x: d.get((r, x)) for x in cols}
        cells = []
        for x in cols:
            c = cs[x]
            if x == "evalue" and c is not None and c[2] not in ("timeout", "error"):
                cells.append("%s (%s / %s)" % (c[4], c[8], c[9]))
            else:
                cells.append(ms(c))
        vals = [c for x in cols if x.startswith("ev") for c in [cs[x]] if c is not None and fl(ms(c)) is not None and c[2] != "none"]
        best = min(vals, key=lambda c: fl(ms(c))) if vals else None
        vs = [verdict(cs[x]) for x in cols]
        if len(set(v for v in vs if v in ("true", "false"))) > 1: disagree.append(r)
        ev = cs.get("evalue")
        print("| %s | %s | %s | %s | %s | %s |" % (r, " | ".join(cells),
              ratio(cs.get("old"), ev) if ev is not None and ev[2] != "none" else "—",
              (ratio(cs.get("old"), best) + " (" + best[1] + ")") if best else "—", ROCQ.get(r, "—"), " / ".join(vs)))
    print("\nRows whose decided verdicts differ between sides: %s\n" % (", ".join(disagree) if disagree else "none"))
for f in sys.argv[1:]:
    table(f, f)
