#!/usr/bin/env python3
"""PROTOTYPE (lazy port, WP-B2): turns run.sh's TSV (and run_rocq.sh's log)
into the markdown tables of RESULTS.md.

  summarize.py results/harness.tsv [results/rocq.log]
"""
import re
import statistics
import sys

COLS = ["row", "side", "verdict", "n", "med", "min", "max", "calls", "front", "run", "rb",
        "declined", "bot", "alloc", "rss", "expect", "leaves", "closure", "goal"]


def load(path):
    rows, order = {}, []
    for line in open(path):
        if line.startswith("#") or not line.strip():
            continue
        f = line.rstrip("\n").split("\t")
        row, side = f[0], f[1]
        if row not in rows:
            rows[row] = {}
            order.append(row)
        if len(f) >= len(COLS):
            rows[row][side] = dict(zip(COLS, f))
        else:
            rows[row][side] = {"verdict": f[2] if len(f) > 2 else "?", "status": f[2] if len(f) > 2 else "?"}
    return rows, order


def load_rocq(path):
    """[time "LAZY row"] / [time "VM side row"] lines: medians in ms; VERDICT lines.
    Rocq wraps long messages over lines, so the log is read as one text."""
    times, verdicts = {}, {}
    text = re.sub(r"\s+", " ", open(path).read())
    for m in re.finditer(r'Tactic call ((?:LAZY|VM) \S+(?: \S+)?) ran for ([0-9.e-]+) secs', text):
        times.setdefault(m.group(1), []).append(float(m.group(2)) * 1000)
    for m in re.finditer(r'VERDICT (\S+) (\S+) (\(Some \w+\)|None|true|false)', text):
        verdicts[(m.group(1), m.group(2))] = m.group(3)
    return {k: (statistics.median(v), len(v)) for k, v in times.items()}, verdicts


def ms(d, key="med"):
    if d is None:
        return "—"
    if "med" not in d:
        return d.get("status", "?")
    x = float(d[key])
    return f"{x:.3f}" if x < 1 else (f"{x:.2f}" if x < 100 else f"{x:.0f}")


def split(d):
    if d is None or "med" not in d or int(d["calls"]) == 0:
        return ""
    return f" ({float(d['front']):.1f} / {float(d['run']):.1f} / {float(d['rb']):.1f})"


def verdict_of(d):
    if d is None:
        return None
    return d.get("verdict")


def ratio(a, b):
    try:
        x, y = float(a["med"]), float(b["med"])
        if y == 0 or x == 0:
            return "—"
        r = x / y
        return f"{r:.2f}x"
    except (KeyError, TypeError, ValueError):
        return "—"


def main():
    rows, order = load(sys.argv[1])
    rocq, rverd = ({}, {})
    if len(sys.argv) > 2:
        rocq, rverd = load_rocq(sys.argv[2])
    print("| row | old ms | eold ms | elazy ms (front / run / readback) | old/elazy | elazyskip ms (front / run / readback) | old/elazyskip | calls lazy / skip | alloc MB old / lazy | peak RSS MB old / lazy | Rocq lazy ms | verdict old / eold / elazy / skip | expected |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    disagree = []
    for r in order:
        s = rows[r]
        o, eo, el, sk = s.get("old"), s.get("eold"), s.get("elazy"), s.get("elazyskip")
        vs = [verdict_of(x) for x in (o, eo, el, sk)]
        decided = [v for v in vs if v in ("true", "false", "none")]
        if len(set(decided)) > 1:
            disagree.append(r)
        exp = next((x["expect"] for x in (o, eo, el, sk) if x and "expect" in x), "?")
        lz = rocq.get(f"LAZY {r}")
        lzs = (f"{lz[0]:.0f}" if lz[0] >= 1 else "<1") if lz else "—"
        calls = f"{el['calls'] if el and 'calls' in el else '—'} / {sk['calls'] if sk and 'calls' in sk else '—'}"
        alloc = f"{o['alloc'] if o and 'alloc' in o else '—'} / {el['alloc'] if el and 'alloc' in el else '—'}"
        rss = f"{o['rss'] if o and 'rss' in o else '—'} / {el['rss'] if el and 'rss' in el else '—'}"
        print(f"| {r} | {ms(o)} | {ms(eo)} | {ms(el)}{split(el)} | {ratio(o, el)} | {ms(sk)}{split(sk)} | {ratio(o, sk)} | {calls} | {alloc} | {rss} | {lzs} | {' / '.join(v or '—' for v in vs)} | {exp} |")
    print()
    print(f"Rows whose decided verdicts differ between sides: {', '.join(disagree) if disagree else 'none'}.")
    if rocq:
        print()
        print("| in Rocq (vm_compute) | median ms | n | verdict |")
        print("|---|---|---|---|")
        for k, (v, n) in sorted(rocq.items()):
            if k.startswith("VM "):
                _, side, name = k.split(" ", 2)
                print(f"| {side} {name} | {v:.2f} | {n} | {rverd.get((side, name), '—')} |")


if __name__ == "__main__":
    main()
