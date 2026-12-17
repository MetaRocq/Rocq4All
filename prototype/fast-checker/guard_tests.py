"""Check guard dispatch, recursor translation and open computation equations."""
import csv
import json
import os
import tempfile
from pathlib import Path
import re
import subprocess
import sys


def check_list_mode(fixture, stderr, names):
    plans = re.search(r"^list-elimination plans=(\d+)$", stderr, re.MULTILINE)
    steps = re.search(r"^list-elimination steps=(\d+)$", stderr, re.MULTILINE)
    if not plans or not steps:
        sys.exit(f"{fixture}: missing list diagnostics")
    lowered, authorized = int(plans[1]), int(steps[1])
    if fixture in ("ClosedCertificates", "NestedCases", "NestedThunk"):
        if lowered or authorized:
            sys.exit(f"{fixture}: unexpected list lowering")
        return
    if not lowered or not authorized:
        sys.exit(f"{fixture}: list elimination path was not exercised")
    expected = []
    if fixture == "NestedMutual":
        expected = [f'LeanDirect.Rec.["NestedTree","rec_{i}"]@0' for i in (1, 2, 3)]
        expected += [f'LeanDirect.["{eq}"]@0' for eq in (
            "treeCount_node", "forestCount_trees", "arrayCount_mk",
            "listTreeCount_cons", "listForestCount_cons")]
    if fixture == "ListFold":
        # The driver omits the insensitive element universe from the mask.
        # Bit zero distinguishes the Type and Prop motives.
        expected = [f'LeanDirect.Rec.["List","rec"]@{i}' for i in (0, 1)]
        expected += [f'LeanDirect.Rec.["Rose","rec_1"]@{i}' for i in (0, 1)]
        expected += [f'LeanDirect.["{eq}"]@0' for eq in (
            "byLeaf", "byNode", "byNil", "byCons", "allRose")]
    if expected and (lowered != 2 or not set(expected).issubset(names)):
        sys.exit(f"{fixture}: {lowered} list plans, missing {set(expected) - names}")
    print(f"{fixture}: {lowered} list plans, {authorized} head provenance checks")


def incorrect_cons(checker, source, tmp):
    # Replace sizeTree x + sizeList xs by sizeTree x + sizeTree x, retaining
    # the original rfl proof and a well-scoped, well-typed statement.
    rows = [json.loads(line) for line in source.read_text().splitlines()]
    expr = {r["ie"]: r for r in rows if "ie" in r}
    name = next(r["in"] for r in rows if r.get("str", {}).get("str") == "byCons")
    thm = next(r["thm"] for r in rows if r.get("thm", {}).get("name") == name)
    eq = expr[expr[expr[thm["type"]]["forallE"]["body"]]["forallE"]["body"]]
    addition = expr[eq["app"]["arg"]]["app"]
    addition["arg"] = expr[addition["fn"]]["app"]["arg"]
    bad = tmp / "bad.ndjson"
    bad.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows))
    log = tmp / "bad.tsv"
    result = subprocess.run([checker, "--lean", "--template-first", bad],
                            env=dict(os.environ, ROCQ4ALL_FAST_LOG=str(log)),
                            capture_output=True, text=True)
    if result.returncode != 1 or result.stdout.strip() != "REJECT" or "byCons" not in log.read_text().splitlines()[-1]:
        sys.exit(f"Changed cons equation failed control\n{result.stdout}{result.stderr}")


def main(checker, contracted, lists, tmp):
    repo = Path(__file__).resolve().parents[2]
    root = repo / "tools/lean-template-import/tests"
    fixtures = [root / "ClosedCertificates.ndjson", root / "NestedMutual.ndjson"]
    if lists:
        fixtures.extend([root / "NestedRecordRecursors.ndjson", root / "ListFold.ndjson",
                         root / "NestedCases.ndjson", root / "NestedThunk.ndjson",
                         repo / "pipeline/fixtures/lean/NestedPipeline.ndjson"])
        incorrect_cons(checker, root / "ListFold.ndjson", tmp)
    for source in fixtures:
        fixture = source.stem
        log = tmp / (fixture + ".tsv")
        result = subprocess.run([checker, "--lean", "--template-first", source],
                                env=dict(os.environ, ROCQ4ALL_FAST_LOG=str(log)),
                                capture_output=True, text=True)
        counts = re.search(
            r"^(?:structural-guard|mixed-guard mode=enforce) calls=(\d+) direct=(\d+)(?: case=(\d+) list=(\d+)| nested=(\d+)) rejected=(\d+)(?: pending=\d+ unsupported=\d+)?$",
            result.stderr, re.MULTILINE)
        if not counts:
            sys.exit(f"{fixture}: guard run failed\n{result.stdout}{result.stderr}")
        calls, direct, cases, folds, nested, rejected = map(int, counts.groups("0"))
        if lists != (counts[3] is not None):
            sys.exit(f"{fixture}: unexpected dispatcher {counts.group()}")
        if not calls or calls != direct + cases + folds + nested + rejected:
            sys.exit(f"{fixture}: inconsistent guard counts {counts.group()}")
        with log.open() as trace:
            rows = list(csv.reader(trace, delimiter="\t", escapechar="\\"))
        names = {row[1] for row in rows if row[2] == "fast" and row[-1] == "true"}
        if fixture == "ClosedCertificates":
            acc = 'LeanDirect.Rec.["Acc","rec"]@0'
            if not contracted:
                # The nested guard cannot justify Acc's applied functional field.
                if (result.returncode != 1 or result.stdout.strip() != "REJECT"
                        or rejected != 1 or not rows or rows[-1][1:3] != [acc, "fast check: guard"]
                        or rows[-1][-1] != "false"):
                    sys.exit(f"{fixture}: expected guard rejection at {acc}\n{result.stderr}")
                print(f"{fixture}: uncontracted {acc} rejected by the guard")
                continue
            if acc not in names:
                sys.exit(f"{fixture}: missing contracted {acc}")
        if result.returncode or result.stdout.strip() != "ACCEPT" or rejected:
            sys.exit(f"{fixture}: guard run failed\n{result.stdout}{result.stderr}")
        if contracted and not direct:
            sys.exit(f"{fixture}: no contracted rule passed the direct check")
        if fixture == "NestedMutual" and not lists and not nested:
            sys.exit("Expected the nested check to handle mutual recursion")
        if lists:
            if fixture in ("ListFold", "NestedMutual") and (folds != 2 or nested):
                sys.exit(f"{fixture}: expected two direct list checks and no nested fallback")
            if fixture == "NestedCases":
                expected = {f'LeanDirect.["{name}"]@0' for name in
                            ("byNone", "bySome", "byError", "byOk")}
                if cases != 2 or folds or nested or not expected.issubset(names):
                    sys.exit(f"{fixture}: expected two case checks, missing {expected - names}")
            if fixture == "NestedThunk":
                expected = {'LeanDirect.["byLeaf"]@0', 'LeanDirect.["byDelay"]@0'}
                if cases != 1 or folds or not expected.issubset(names):
                    sys.exit(f"{fixture}: expected one thunk check, missing {expected - names}")
            check_list_mode(fixture, result.stderr, names)
        print(f"{fixture}: {counts.group()}")

    # An unguarded entry point must not masquerade as a guarded run.
    other = subprocess.run([checker, "--lean", "--incremental", "--ln", source],
                           capture_output=True, text=True)
    if other.returncode != 2 or "structural guard requires --template-first" not in other.stderr:
        sys.exit(f"Unexpected incremental verdict\n{other.stdout}{other.stderr}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        main(sys.argv[1], sys.argv[2] == "1", sys.argv[3:] == ["1"], Path(work))
