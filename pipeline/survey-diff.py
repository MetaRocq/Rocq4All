#!/usr/bin/env python3
"""Diff two survey TSVs (checker.exe --survey), e.g. a baseline run and a
natlit run over the same export:

  survey-diff.py BASE.tsv NEW.tsv [--base-err ERR] [--new-err ERR]
                 [--examples N] [--top N]

Rows are joined on (name, kind); (name, kind) is unique within a run (an
import row has the Lean name, a check row the kernel name).  Reports:
completeness (rows in one file only, truncated last line, whether the
stderr summary reached "== end =="), verdict transitions per phase in both
directions with examples, the top decline/reject reasons before and after,
time (total per phase, and p50/p99 of the per-declaration ratio new/base
over rows ok in both), peak RSS and times from `/usr/bin/time -v` in the
stderr logs, and, if the NEW file has the natlit columns ops/caps, the
literal kinds and op/cap hits of the changed declarations.

The columns are found through the header, so a 7-column baseline joins a
9-column (ops, caps) natlit run."""
import argparse
import collections
import re
import sys

VERDICTS = ["ok", "reject", "decline", "timeout", "dep-missing"]


def load(path):
    """-> (header, rows dict key -> row dict, info dict)."""
    with open(path, "rb") as f:
        data = f.read()
    info = {"path": path, "truncated": False, "bad": 0, "dups": 0}
    if data and not data.endswith(b"\n"):
        info["truncated"] = True
    lines = data.decode("utf-8", "replace").split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    header = lines[0].split("\t")
    col = {h: i for i, h in enumerate(header)}
    for need in ("name", "kind", "phase", "verdict", "reason", "ms"):
        if need not in col:
            sys.exit(f"{path}: no column {need} in header {header}")
    rows = collections.OrderedDict()
    for n, line in enumerate(lines[1:], 2):
        parts = line.split("\t")
        if len(parts) != len(header):
            info["bad"] += 1
            if n == len(lines):
                info["truncated"] = True
            continue
        r = {h: parts[i] for h, i in col.items()}
        try:
            r["ms"] = int(r["ms"])
        except ValueError:
            info["bad"] += 1
            continue
        for c in ("ops", "caps"):
            if c in r:
                r[c] = int(r[c])
        key = (r["name"], r["kind"])
        if key in rows:
            info["dups"] += 1
        rows[key] = r
    info["rows"] = len(rows)
    info["natlit"] = "ops" in col
    return header, rows, info


TIME_V = {
    "Maximum resident set size (kbytes)": "maxrss_kb",
    "User time (seconds)": "user_s",
    "System time (seconds)": "sys_s",
    "Elapsed (wall clock) time (h:mm:ss or m:ss)": "wall",
    "Exit status": "exit",
}


def load_err(path):
    info = {"end": False, "summary": [], "time_v": {}}
    if not path:
        return info
    try:
        text = open(path, encoding="utf-8", errors="replace").read()
    except OSError as e:
        info["error"] = str(e)
        return info
    in_sum = False
    for line in text.splitlines():
        s = line.strip()
        if s == "== survey summary ==":
            in_sum = True
        if in_sum:
            info["summary"].append(line)
        if s == "== end ==":
            info["end"] = True
            in_sum = False
        if ":" in s:
            k, _, v = s.rpartition(": ")
            if k in TIME_V:
                info["time_v"][TIME_V[k]] = v
        if s.startswith("Command terminated by signal"):
            info["time_v"]["signal"] = s
    return info


def pct(xs, p):
    if not xs:
        return float("nan")
    xs = sorted(xs)
    i = min(len(xs) - 1, max(0, int(round(p / 100 * (len(xs) - 1)))))
    return xs[i]


def short(s, n=110):
    return s if len(s) <= n else s[: n - 3] + "..."


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("base")
    ap.add_argument("new")
    ap.add_argument("--base-err")
    ap.add_argument("--new-err")
    ap.add_argument("--examples", type=int, default=20)
    ap.add_argument("--top", type=int, default=15)
    ap.add_argument("--slowest", type=int, default=20)
    ap.add_argument("--min-ms", type=int, default=10,
                    help="ratio statistics only over rows with base ms >= this (default 10)")
    a = ap.parse_args()

    _, B, bi = load(a.base)
    _, N, ni = load(a.new)
    be, ne = load_err(a.base_err), load_err(a.new_err)
    out = print

    out("== completeness ==")
    for tag, i, e in (("base", bi, be), ("new", ni, ne)):
        out(f"{tag}: {i['path']}: {i['rows']} rows, natlit columns: {'yes' if i['natlit'] else 'no'}, "
            f"truncated last line: {'YES' if i['truncated'] else 'no'}, malformed lines: {i['bad']}, "
            f"duplicate keys: {i['dups']}, summary '== end ==': "
            f"{'yes' if e['end'] else ('NO' if (a.base_err if tag == 'base' else a.new_err) else 'n/a')}")
    only_b = [k for k in B if k not in N]
    only_n = [k for k in N if k not in B]
    out(f"only in base: {len(only_b)}, only in new: {len(only_n)}, in both: {len(B) - len(only_b)}")
    for tag, ks, R in (("only in base", only_b, B), ("only in new", only_n, N)):
        by = collections.Counter((R[k]["phase"], R[k]["verdict"]) for k in ks)
        if by:
            out(f"  {tag} by phase/verdict: " + ", ".join(f"{p}/{v} {c}" for (p, v), c in sorted(by.items())))
        for k in ks[: min(5, a.examples)]:
            out(f"    {k[0]} ({k[1]}, {R[k]['phase']} {R[k]['verdict']})")

    both = [k for k in B if k in N]
    phases = sorted({B[k]["phase"] for k in both} | {N[k]["phase"] for k in both})

    out("\n== verdict counts (all rows of each file) ==")
    cb = collections.Counter((r["phase"], r["verdict"]) for r in B.values())
    cn = collections.Counter((r["phase"], r["verdict"]) for r in N.values())
    out("phase\tverdict\tbase\tnew\tdelta")
    for k in sorted(set(cb) | set(cn)):
        out(f"{k[0]}\t{k[1]}\t{cb[k]}\t{cn[k]}\t{cn[k] - cb[k]:+d}")

    out("\n== transitions (rows in both; base -> new) ==")
    tr = collections.defaultdict(list)
    phase_change = []
    for k in both:
        b, n = B[k], N[k]
        if b["phase"] != n["phase"]:
            phase_change.append(k)
        tr[(n["phase"], b["verdict"], n["verdict"])].append(k)
    for ph in phases:
        vs = sorted({v for (p, v1, v2) in tr if p == ph for v in (v1, v2)},
                    key=lambda v: VERDICTS.index(v) if v in VERDICTS else 99)
        out(f"phase {ph}: rows base verdict, columns new verdict")
        out("base\\new\t" + "\t".join(vs))
        for v1 in vs:
            out(v1 + "\t" + "\t".join(str(len(tr.get((ph, v1, v2), []))) for v2 in vs))
    if phase_change:
        out(f"rows whose phase differs: {len(phase_change)}")
    changed = {t: ks for t, ks in tr.items() if t[1] != t[2]}
    out("\nchanged (phase base -> new: count):")
    for t in sorted(changed, key=lambda t: -len(changed[t])):
        tag = ""
        if t[1] == "dep-missing" and t[2] == "ok":
            tag = "   [dep-missing -> ok]"
        if t[1] == "ok":
            tag = "   [REGRESSION candidate]"
        out(f"  {t[0]}: {t[1]} -> {t[2]}: {len(changed[t])}{tag}")
    dmo = sum(len(ks) for t, ks in changed.items() if t[1] == "dep-missing" and t[2] == "ok")
    out(f"dep-missing -> ok (all phases): {dmo}")
    out(f"ok -> non-ok (all phases): {sum(len(ks) for t, ks in changed.items() if t[1] == 'ok')}")
    out(f"non-ok -> ok (all phases): {sum(len(ks) for t, ks in changed.items() if t[2] == 'ok')}")

    out("\n== transition examples ==")
    for t in sorted(changed, key=lambda t: (t[1] != "ok", -len(changed[t]))):
        out(f"-- {t[0]}: {t[1]} -> {t[2]} ({len(changed[t])}, first {min(a.examples, len(changed[t]))})")
        for k in changed[t][: a.examples]:
            b, n = B[k], N[k]
            extra = ""
            if ni["natlit"]:
                extra = f" ops={n['ops']} caps={n['caps']}"
            out(f"  {k[0]} ({k[1]}) lits={n.get('lits', '?')}{extra} ms {b['ms']}->{n['ms']}")
            if b["reason"]:
                out(f"      base: {short(b['reason'])}")
            if n["reason"]:
                out(f"      new:  {short(n['reason'])}")

    out("\n== top reasons (decline/reject/timeout), base vs new ==")
    for tag, R in (("base", B), ("new", N)):
        c = collections.Counter((r["phase"], r["verdict"], r["reason"]) for r in R.values()
                                if r["verdict"] in ("decline", "reject", "timeout"))
        out(f"{tag}: {sum(c.values())} rows, {len(c)} distinct")
        for (p, v, rs), n in c.most_common(a.top):
            out(f"  {n}\t{p}\t{v}\t{short(rs)}")
        dm = collections.Counter(r["reason"] for r in R.values() if r["verdict"] == "dep-missing")
        out(f"  dep-missing: {sum(dm.values())} rows; top: " +
            "; ".join(f"{short(rs, 60)} {n}" for rs, n in dm.most_common(5)))

    out("\n== time ==")
    for ph in phases:
        tb = sum(r["ms"] for r in B.values() if r["phase"] == ph)
        tn = sum(r["ms"] for r in N.values() if r["phase"] == ph)
        bb = sum(B[k]["ms"] for k in both if B[k]["phase"] == ph)
        nb = sum(N[k]["ms"] for k in both if N[k]["phase"] == ph)
        out(f"phase {ph}: total ms base {tb}, new {tn}; over rows in both: base {bb}, new {nb}"
            + (f" (ratio {nb / bb:.3f})" if bb else ""))
        okk = [k for k in both if B[k]["phase"] == ph and B[k]["verdict"] == "ok" and N[k]["verdict"] == "ok"]
        rat = [N[k]["ms"] / B[k]["ms"] for k in okk if B[k]["ms"] >= a.min_ms]
        ob = sum(B[k]["ms"] for k in okk)
        on = sum(N[k]["ms"] for k in okk)
        out(f"  ok in both: {len(okk)} rows, ms base {ob}, new {on}"
            + (f" (ratio {on / ob:.3f})" if ob else ""))
        if rat:
            out(f"  per-declaration ratio new/base over {len(rat)} rows with base ms >= {a.min_ms}: "
                f"p50 {pct(rat, 50):.3f}, p90 {pct(rat, 90):.3f}, p99 {pct(rat, 99):.3f}, max {max(rat):.2f}")
            slow = sorted((k for k in okk if B[k]["ms"] >= a.min_ms),
                          key=lambda k: N[k]["ms"] - B[k]["ms"], reverse=True)[:5]
            for k in slow:
                out(f"    slower: {k[0]} ms {B[k]['ms']} -> {N[k]['ms']}")
    out("\n== throughput, slowest rows, timeout share (per run) ==")
    for tag, R in (("base", B), ("new", N)):
        for ph in sorted({r["phase"] for r in R.values()}):
            rs = [r for r in R.values() if r["phase"] == ph]
            tot = sum(r["ms"] for r in rs)
            to = sum(r["ms"] for r in rs if r["verdict"] == "timeout")
            out(f"{tag} {ph}: {len(rs)} rows, {tot / 1000:.0f} s summed"
                + (f" ({len(rs) / (tot / 60000):.1f} rows/min of summed time)" if tot else "")
                + f", timeouts {sum(1 for r in rs if r['verdict'] == 'timeout')} rows = {to / 1000:.0f} s"
                + (f" ({100 * to / tot:.1f}% of the phase)" if tot else ""))
        out(f"{tag} slowest {a.slowest}:")
        for r in sorted(R.values(), key=lambda r: -r["ms"])[: a.slowest]:
            out(f"  {r['ms']}\t{r['phase']} {r['verdict']}\t{r['name']} ({r['kind']})")
    for tag, e in (("base", be), ("new", ne)):
        tv = e["time_v"]
        if tv:
            rss = tv.get("maxrss_kb")
            out(f"{tag} /usr/bin/time -v: user {tv.get('user_s')} s, sys {tv.get('sys_s')} s, "
                f"wall {tv.get('wall')}, max RSS "
                + (f"{int(rss) / 1048576:.2f} GiB ({rss} kB)" if rss else "?")
                + f", exit {tv.get('exit')}" + (f", {tv['signal']}" if "signal" in tv else ""))
        for line in e["summary"]:
            if line.startswith(("time:", "peak RSS", "natlit:", "trust:")):
                out(f"{tag} summary: {short(line, 300)}")

    if ni["natlit"]:
        out("\n== natlit counters (new) ==")
        ops = [(N[k]["ops"], k) for k in N if N[k]["ops"] > 0]
        caps = [(N[k]["caps"], k) for k in N if N[k]["caps"] > 0]
        out(f"op_hits: {sum(o for o, _ in ops)} on {len(ops)} rows; "
            f"cap_hits: {sum(c for c, _ in caps)} on {len(caps)} rows")
        byv = collections.Counter((N[k]["phase"], N[k]["verdict"]) for _, k in ops)
        out("rows with op hits by phase/verdict: " + ", ".join(f"{p}/{v} {c}" for (p, v), c in sorted(byv.items())))
        for o, k in sorted(ops, reverse=True)[: a.examples]:
            out(f"  ops {o}\t{k[0]} ({N[k]['phase']} {N[k]['verdict']})")
        byv = collections.Counter((N[k]["phase"], N[k]["verdict"]) for _, k in caps)
        out("rows with cap hits by phase/verdict: " + ", ".join(f"{p}/{v} {c}" for (p, v), c in sorted(byv.items())))
        for c, k in sorted(caps, reverse=True)[: max(a.examples, 50)]:
            out(f"  caps {c}\t{k[0]} ({N[k]['phase']} {N[k]['verdict']}) {short(N[k]['reason'], 70)}")

    if "lits" in next(iter(N.values()), {}):
        out("\n== literal kinds of changed declarations (new lits column) ==")
        c = collections.Counter((t[0], t[1], t[2], N[k]["lits"]) for t, ks in changed.items() for k in ks)
        out("phase\tbase\tnew\tlits\tcount" + ("\twith ops>0\twith caps>0" if ni["natlit"] else ""))
        for (p, v1, v2, l), n in sorted(c.items(), key=lambda x: -x[1]):
            line = f"{p}\t{v1}\t{v2}\t{l}\t{n}"
            if ni["natlit"]:
                ks = changed[(p, v1, v2)]
                line += (f"\t{sum(1 for k in ks if N[k]['lits'] == l and N[k]['ops'] > 0)}"
                         f"\t{sum(1 for k in ks if N[k]['lits'] == l and N[k]['caps'] > 0)}")
            out(line)


if __name__ == "__main__":
    main()
