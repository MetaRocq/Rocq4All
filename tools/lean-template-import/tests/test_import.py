#!/usr/bin/env python3
"""Run checked-in Lean exports and adversarial mutations without invoking Rocq."""
import argparse
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("executable", type=Path)
parser.add_argument("--tutorial", type=Path, help="Also report the arena tutorial results")
args = parser.parse_args()
executable = args.executable.resolve()
records = [json.loads(line) for line in (HERE / "DirectImport.ndjson").read_text().splitlines()]


def run(path):
    result = subprocess.run(
        [str(executable), "--bisect", str(path)], capture_output=True, text=True,
        timeout=30, env={**os.environ, "METALEAN_CONVERSION": "both"},
    )
    if result.returncode not in (0, 1, 2):
        raise AssertionError(f"checker crashed on {path}: {result.stderr}")
    if "MetaLean conversion" in result.stdout:
        assert "0 disagreements" in result.stdout, result.stdout
    return result


def check(label, data, accepted):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input.ndjson"
        path.write_text("".join(json.dumps(record) + "\n" for record in data))
        result = run(path)
        assert (result.returncode == 0) == accepted, (
            f"{label}: unexpected verdict {result.returncode}\n{result.stdout}{result.stderr}"
        )
    print(f"PASS {label}")


check("original Lean proofs: unit/record eta, recursion, SProp elimination, indices", records, True)

bad = copy.deepcopy(records)
last_theorem = next(r["thm"] for r in reversed(bad) if "thm" in r)
prop = next(r["ie"] for r in bad if r.get("sort") == 0)
last_theorem["value"] = prop
check("a wrong proof body is rejected", bad, False)

bad = copy.deepcopy(records)
last_theorem = next(r["thm"] for r in reversed(bad) if "thm" in r)
last_theorem["type"] = prop
check("theorem metadata cannot turn a type into a proposition", bad, False)

bad = copy.deepcopy(records)
bad.append(next(r for r in reversed(bad) if "thm" in r))
check("duplicate declaration", bad, False)

bad = copy.deepcopy(records)
rec = next(r["inductive"]["recs"][0] for r in bad if "inductive" in r)
rec["name"] = next(r["thm"]["name"] for r in reversed(bad) if "thm" in r)
check("recursor names cannot reserve an unrelated constant", bad, False)

bad = copy.deepcopy(records)
rec = next(r["inductive"]["recs"][0] for r in bad if "inductive" in r)
rec["numMotives"] = 0
rec["type"] = prop
check("forged recursor metadata", bad, False)

bad = copy.deepcopy(records)
rec = next(r["inductive"]["recs"][0] for r in bad if "inductive" in r)
rec["rules"][0]["rhs"] = prop
check("a recursor computation rule must typecheck", bad, False)

bad = copy.deepcopy(records)
decl = next(r["thm"] for r in reversed(bad) if "thm" in r)
decl["levelParams"] = [next(r["in"] for r in bad if "in" in r)] * 2
check("duplicate universe parameters", bad, False)

# Distinct Lean names can print alike. Sparse ids and strings containing dots
# must also survive import without going through Rocq identifier sanitisation.
names = [
    records[0],
    {"in": 101, "str": {"pre": 0, "str": "7"}},
    {"in": 502, "num": {"pre": 0, "i": 7}},
    {"in": 607, "str": {"pre": 0, "str": "A.B"}},
    {"in": 608, "str": {"pre": 0, "str": "A"}},
    {"in": 609, "str": {"pre": 608, "str": "B"}},
    {"il": 99, "succ": 0},
    {"ie": 11, "sort": 0},
    {"ie": 27, "sort": 99},
]
for name in (101, 502, 607, 609):
    names.append({"def": {"name": name, "levelParams": [], "type": 27,
                          "value": 11, "hints": "opaque", "safety": "safe", "all": [name]}})
check("sparse ids, numeric names, and name component boundaries", names, True)

if args.tutorial:
    results = []
    for path in sorted(args.tutorial.glob("*/*.ndjson")):
        result = run(path)
        expected = 0 if path.parent.name == "good" else 1
        results.append((path.stem, path.parent.name, result.returncode, expected))
        if result.returncode != expected:
            detail = next((line for line in result.stderr.splitlines() if line.startswith("verdict:")), "")
            print(f"tutorial difference: {path.stem}: {result.returncode}, {detail}")
    print(f"Tutorial: {sum(r[2] == r[3] for r in results)}/{len(results)} agree with Lean's verdicts")
    print(f"Tutorial: {sum(r[1] == 'bad' and r[2] == 0 for r in results)} bad inputs accepted")
