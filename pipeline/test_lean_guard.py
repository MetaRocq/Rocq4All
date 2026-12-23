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


def tree_rule():
    """Read the prefix and first nested Tree block with its expression table."""
    rows = []
    for line in (HERE / "fixtures/lean/NestedPipeline.ndjson").read_text().splitlines():
        row = json.loads(line)
        if "inductive" in row and row["inductive"]["types"][0]["numNested"]:
            break
        rows.append(row)
    else:
        raise AssertionError("Missing nested Tree recursor")
    expr = {r["ie"]: r for r in rows if "ie" in r}
    return rows, row, expr


def recursive_application(*, method_kind="identity", loop=False):
    """Pass the recursive result to a typed identity in the Tree node rule."""
    rows, row, expr = tree_rule()
    node = row["inductive"]["recs"][1]["rules"][1]
    assert node["rhs"] == 147 and expr[142]["lam"]["body"] == 141
    assert expr[141]["app"] == {"fn": 73, "arg": 140}
    # The recursive result has type motive_2 children in the rule context.
    assert expr[95]["app"] == {"fn": 26, "arg": 1}
    assert expr[26]["bvar"] == 4 and expr[1]["bvar"] == 0

    next_id = max(expr) + 1

    def emit(**fields):
        nonlocal next_id
        rows.append({"ie": next_id, **fields})
        next_id += 1
        return next_id - 1

    assert expr[108]["bvar"] == 5 and expr[2]["bvar"] == 1
    if loop:
        # Rebuild the node, then call this same recursor on it. Its result
        # already has the required branch type, so no node step is needed.
        assert expr[107]["const"]["name"] == row["inductive"]["recs"][1]["name"]
        assert expr[90]["const"]["name"] == node["ctor"]
        assert expr[114]["app"] == {"fn": 113, "arg": 1}
        assert expr[91]["app"] == {"fn": 90, "arg": 2}
        rebuilt = emit(app={"fn": 90, "arg": 1})
        actual = emit(app={"fn": 113, "arg": rebuilt})
        domain = emit(app={"fn": 108, "arg": rebuilt})
        lifted_motive, lifted_arg = emit(bvar=6), 91
    else:
        actual, domain = 140, 95
        lifted_motive, lifted_arg = 108, 2

    binder = {"binderInfo": "default", "body": 1, "name": 37}
    method = emit(lam=dict(binder, type=domain))
    if method_kind != "identity":
        # The codomain T of the method type T -> T is under one more binder.
        lifted = emit(app={"fn": lifted_motive, "arg": lifted_arg})
        arrow = emit(forallE=dict(binder, type=domain, body=lifted))
        if method_kind == "returned":
            higher = emit(lam=dict(binder, type=arrow))
            method = emit(app={"fn": higher, "arg": method})
        elif method_kind == "let":
            method = emit(letE={"name": 37, "type": arrow, "value": method,
                                "body": 1, "nondep": False})
        else:
            raise ValueError(method_kind)
    result = emit(app={"fn": method, "arg": actual})
    body = result if loop else emit(app={"fn": 73, "arg": result})
    for i in range(142, 148):
        body = emit(lam=dict(expr[i]["lam"], body=body))
    node["rhs"] = body
    rows.append(row)
    return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)


def independent_application():
    """Pass Bool.true to a lambda in the leaf rule of the nested Tree recursor."""
    rows, row, expr = tree_rule()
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
        applications = []
        for kind in ("identity", "returned", "let"):
            for loop in (False, True):
                path = Path(work) / f"{kind}-{'loop' if loop else 'decreasing'}.ndjson"
                path.write_text(recursive_application(method_kind=kind, loop=loop))
                applications.append((path, not loop))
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
            for source, accept in applications:
                expect(checker, mode, source, accept)
            # Acc.rec passes its functional constructor field to a rule binder.
            expect(checker, mode, HERE.parent / "tools/lean-template-import/tests/ClosedCertificates.ndjson", True)
        if not args.template_first_only:
            expect(checker, ("--bisect",), bad, False)
            expect(checker, ("--explain",), bad, False)
    print(f"PASS Lean structural guard in {len(modes)} mode(s) for {checker}")


if __name__ == "__main__":
    main()
