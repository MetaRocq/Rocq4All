#!/usr/bin/env python3
"""Exercise the same Lean guard through automatic and explicit dialect selection."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def nat_rec(loop):
    """Use the Nat block from the ordinary recursor/read-back fixture."""
    rows = []
    for line in (HERE / "fixtures/lean/crafted/recursors.ndjson").read_text().splitlines():
        row = json.loads(line)
        rows.append(row)
        if "inductive" in row:
            break
    expr = {r["ie"]: r for r in rows if "ie" in r}
    if loop:
        # In the successor rule replace step n (rec ... n) by rec ... (succ n).
        # Both have type motive (succ n). Only the former decreases.
        assert rows[-1]["inductive"]["recs"][0]["rules"][1]["rhs"] == 52
        assert expr[29]["const"]["name"] == rows[-1]["inductive"]["ctors"][1]["name"]
        assert expr[42]["app"] == {"arg": 4, "fn": 10} and expr[4]["bvar"] == 0
        assert expr[47]["app"] == {"arg": 4, "fn": 46} and expr[49]["lam"]["body"] == 48
        expr[42]["app"]["fn"] = 29
        expr[47]["app"]["arg"] = 42
        expr[49]["lam"]["body"] = 47
    return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)


def independent_application():
    """Pass Bool.true to a lambda in the leaf rule of the nested Tree recursor."""
    rows = []
    for line in (HERE / "fixtures/lean/NestedPipeline.ndjson").read_text().splitlines():
        row = json.loads(line)
        if "inductive" in row and row["inductive"]["types"][0]["numNested"]:
            break
        rows.append(row)
    else:
        raise AssertionError("Missing nested Tree recursor")
    expr = {r["ie"]: r for r in rows if "ie" in r}
    leaf = row["inductive"]["recs"][1]["rules"][0]
    assert leaf["rhs"] == 133 and expr[129]["lam"]["body"] == 13
    assert expr[43]["const"]["name"] == 15 and expr[47]["const"]["name"] == 17
    # Under the additional binder, lift the reference to the leaf method by one.
    lifted = next(i for i, e in expr.items() if e.get("bvar") == expr[13]["bvar"] + 1)
    n = max(expr) + 1
    rows.append({"ie": n, "lam": {"binderInfo": "default", "body": lifted, "name": 13, "type": 43}})
    rows.append({"ie": n + 1, "app": {"fn": n, "arg": 47}})
    n += 1
    # Rebuild the five rule binders around (fun (_ : Bool) => leaf) true.
    for i in range(129, 134):
        rows.append({"ie": n + 1, "lam": dict(expr[i]["lam"], body=n)})
        n += 1
    leaf["rhs"] = n
    rows.append(row)
    return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)


def expect(checker, flags, source, accept, output=None):
    cmd = [checker, *flags, source]
    if output:
        cmd.append(output)
    result = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    wanted = (0, "ACCEPT") if accept else (1, "REJECT")
    if (result.returncode, result.stdout.strip()) != wanted:
        raise SystemExit(f"{cmd} expected {wanted}, got {result.returncode}\n"
                         f"{result.stdout}{result.stderr}")
    if "--bisect" in flags and 'LeanDirect.Rec.["Nat","rec"]@0' not in result.stderr:
        raise SystemExit(f"{cmd} did not identify the looping recursor\n{result.stderr}")
    if output and output.exists() != accept:
        raise SystemExit(f"{cmd} unexpected output file state")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--template-first-only", action="store_true")
    args = parser.parse_args()
    checker = args.checker.resolve()
    modes = [("--template-first",)]
    if not args.template_first_only:
        modes.extend([(), ("--incremental",), ("--incremental", "--ln")])
    with tempfile.TemporaryDirectory() as work:
        good, bad = (Path(work) / name for name in ("valid.ndjson", "loop.ndjson"))
        independent = Path(work) / "independent.ndjson"
        independent.write_text(independent_application())
        good.write_text(nat_rec(False))
        bad.write_text(nat_rec(True))
        for mode in modes:
            for dialect in ((), ("--lean",), ("--prop",)):
                flags = [*dialect, *mode]
                expect(checker, flags, good, True)
                expect(checker, flags, bad, False)
            if mode in ((), ("--incremental",)):
                expect(checker, mode, bad, False, Path(work) / "rejected.ndjson")
            expect(checker, mode, HERE / "fixtures/lean/NestedPipeline.ndjson", True)
            expect(checker, mode, independent, True)
            # Acc.rec passes its functional constructor field to a rule binder.
            expect(checker, mode, HERE.parent / "tools/lean-template-import/tests/ClosedCertificates.ndjson", True)
        if not args.template_first_only:
            expect(checker, ("--bisect",), bad, False)
            expect(checker, ("--explain",), bad, False)
    print(f"PASS Lean structural guard in {len(modes)} mode(s) for {checker}")


if __name__ == "__main__":
    main()
