#!/usr/bin/env python3
"""PROTOTYPE (WP-V1): the RESULTS-value.md tables from run.sh TSVs.
Usage: summarize_value.py DEFAULT.tsv ROCQGC.tsv"""
import sys
SIDES = ["old", "eold", "elazy", "evalue", "evalue-eager", "evproto", "evproto-eager"]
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
    print("| row | old | eold | elazy | **evalue** (load / cmp) | evalue-eager | evproto | evproto-eager | old/evalue | old/best value | Rocq lazy | verdicts old/eold/elazy/ev/eve/evp/evpe |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|")
    disagree = []
    for r in order:
        cs = {s: d.get((r, s)) for s in SIDES}
        ev = cs["evalue"]
        evs = ms(ev)
        if ev is not None and ev[2] not in ("timeout","error"):
            evs = "%s (%s / %s)" % (ev[4], ev[8], ev[9])
        vals = [c for s in ("evalue","evalue-eager","evproto","evproto-eager") for c in [cs[s]] if c is not None and fl(ms(c)) is not None and c[2] != "none"]
        best = min(vals, key=lambda c: fl(ms(c))) if vals else None
        vs = [verdict(cs[s]) for s in SIDES]
        dec = set(v for v in vs if v in ("true","false"))
        if len(dec) > 1: disagree.append(r)
        print("| %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |" % (r, ms(cs["old"]), ms(cs["eold"]), ms(cs["elazy"]), evs,
              ms(cs["evalue-eager"]), ms(cs["evproto"]), ms(cs["evproto-eager"]), ratio(cs["old"], ev),
              ratio(cs["old"], best) if best else "—", ROCQ.get(r, "—"), " / ".join(vs)))
    print("\nRows whose decided verdicts differ between sides: %s\n" % (", ".join(disagree) if disagree else "none"))
table(sys.argv[1], "OCaml's default GC (B2's setting)")
if len(sys.argv) > 2: table(sys.argv[2], "Rocq's GC policy (ROCQGC=1: 32 Mword minor heap, space_overhead 120)")
