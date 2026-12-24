#!/usr/bin/env bash
# Exercise the CLI, including output and error handling.
set -euo pipefail
ulimit -s unlimited 2>/dev/null || true
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
./export_tests.exe "$work" >/dev/null

expect() {
  local code=$1 word=$2 actual status=0
  shift 2
  actual=$(./checker.exe --readback "$@") || status=$?
  if [[ $code != "$status" || $word != "$actual" ]]; then
    printf 'expected %s (%s), got %s (%s) for %s\n' "$word" "$code" "$actual" "$status" "$*" >&2
    exit 1
  fi
}
roundtrip() {
  expect 0 ACCEPT "$@" "$work/first"
  # Preserve the universe mode when reparsing the Rocq export.
  local mode=--sprop
  if [[ $1 == --prop ]]; then mode=--prop; fi
  expect 0 ACCEPT "$mode" --rocq "$work/first" "$work/second"
  cmp "$work/first" "$work/second"
}
roundtrip --sprop --rocq "$work/add.ndjson"
roundtrip --lean fixtures/lean/QuotProp32.ndjson
expect 0 ACCEPT "$work/fix_shape.ndjson"
expect 0 ACCEPT "$work/native_fix_zero.ndjson"
expect 0 ACCEPT "$work/native_fix_succ.ndjson"
expect 0 ACCEPT --prop "$work/nat_prop.ndjson"
expect 0 ACCEPT "$work/nat_prop.ndjson" --prop
expect 2 DECLINED --lean "$work/add.ndjson"
expect 2 DECLINED --rocq fixtures/lean/QuotProp32.ndjson
printf 'invalid\n' > "$work/invalid"
expect 2 'PARSE ERROR' "$work/invalid"

# Replace the predecessor with the original argument under the successor
# binder. The type stays the same, but the recursive call no longer descends.
sed 's/"bvar":0,"ie":19/"bvar":2,"ie":19/' "$work/add.ndjson" > "$work/loop"
if cmp -s "$work/add.ndjson" "$work/loop"; then
  echo "could not locate the recursive argument in the addition fixture" >&2
  exit 1
fi
expect 1 REJECT "$work/loop" "$work/rejected"
test ! -e "$work/rejected"
# Exercise imported method wrappers, indexed motives, irrelevant induction
# hypotheses and recursion through records, lists and local helpers.
roundtrip --lean fixtures/lean/DirectImport.ndjson
roundtrip --lean fixtures/lean/PropRec32.ndjson
expect 0 ACCEPT --lean fixtures/lean/MutualProp32.ndjson
expect 0 ACCEPT --lean fixtures/lean/VerifiedDivisionWorkers.ndjson
expect 1 REJECT --lean fixtures/lean/Features.ndjson
expect 0 ACCEPT --prop "$work/le_trans.ndjson"
roundtrip --prop "$work/natural_induction.ndjson"
roundtrip --prop "$work/positive_induction.ndjson"
roundtrip --sprop --rocq "$work/cofix.ndjson"
roundtrip --prop --rocq "$work/recursive_aliases.ndjson"
expect 1 REJECT --sprop "$work/cofix_finite.ndjson"

# Remove the enclosing constructor from zeros and from repeat n.
# Both variants still type-check with the ordinary Rocq checker.
python3 - "$work" <<'PY'
import json, pathlib, sys
work = pathlib.Path(sys.argv[1])
for name, cofix, body, bare in [
    ("cofix", 22, 21, 20),
    ("recursive_aliases", 467, 466, 464),
]:
    with (work / (name + ".ndjson")).open() as source:
        rows = [json.loads(line) for line in source]
    expr = {row["ie"]: row for row in rows if "ie" in row}
    member = expr[cofix]["cofix"]["defs"][0]
    assert member["body"] == body
    if "lam" in expr[body]:
        lam = expr[body]["lam"]
        assert expr[lam["body"]]["app"]["arg"] == bare
        lam["body"] = bare
    else:
        assert expr[body]["app"]["arg"] == bare
        member["body"] = bare
    with (work / (name + "-loop")).open("w") as target:
        for row in rows:
            print(json.dumps(row, separators=(",", ":")), file=target)
            if row.get("rconst", {}).get("body") == cofix:
                break
        else:
            raise AssertionError("cofixpoint declaration missing")
PY
for name in cofix recursive_aliases; do
  mode=--sprop
  if [[ $name == recursive_aliases ]]; then mode=--prop; fi
  test "$(timeout 20 ./checker.exe "$mode" --rocq "$work/$name-loop")" = ACCEPT
  expect 1 REJECT "$mode" --rocq "$work/$name-loop" "$work/rejected"
  test ! -e "$work/rejected"
done

# Give the alias the original predicate and methods. Every branch
# returns P p by applying the alias to p itself, even under a field binder.
python3 - "$work/positive_induction.ndjson" "$work/binary-loop" <<'PY'
import json, sys

with open(sys.argv[1]) as source:
    rows = [json.loads(line) for line in source]
expr = {row["ie"]: row for row in rows if "ie" in row}
assert expr[154]["fix"]["defs"][0]["rarg"] == 3
assert expr[149]["letE"]["value"] == 119 and expr[149]["letE"]["body"] == 148
def replace(i, **term):
    expr[i].clear()
    expr[i].update(ie=i, **term)
# rec P z s : forall q, P q
for slot, index in [(112,4), (113,3), (115,2), (117,1)]:
    replace(slot, bvar=index)
for slot in [114,116,118]:
    replace(slot, app={"fn": slot-2, "arg": slot-1})
expr[149]["letE"]["value"] = 118
replace(127, bvar=4)
# The motive ignores the scrutinee and returns P p.
replace(132, bvar=2)
for i, branch in zip([137,140,143], expr[148]["case"]["branches"]):
    branch["body"] = i
    depth = len(branch["names"])
    replace(i-2, bvar=depth)
    replace(i-1, bvar=depth+1)
    replace(i, app={"fn": i-2, "arg": i-1})
with open(sys.argv[2], "w") as target:
    for row in rows:
        print(json.dumps(row, separators=(",", ":"), sort_keys=True), file=target)
        if row.get("rconst", {}).get("body") == 154:
            break
PY
timeout 20 ./checker.exe --prop --rocq "$work/binary-loop" >/dev/null
expect 1 REJECT --prop --rocq "$work/binary-loop" "$work/rejected"
test ! -e "$work/rejected"

roundtrip --lean fixtures/lean/NestedPipeline.ndjson

# Replace the body after the six lambdas of Tree.rec by an application
# of the same recursor to the six unchanged arguments. Reuse the thirteen
# slots of the old method application to keep all later references valid.
python3 - "$work/first" "$work/tree-loop" <<'PY'
import json, sys

with open(sys.argv[1]) as source:
    rows = [json.loads(line) for line in source]
expr = {row["ie"]: row for row in rows if "ie" in row}
assert expr[505]["fix"]["defs"][0]["rarg"] == 5
assert expr[499]["lam"]["body"] == 498 and "case" in expr[498]
def replace(i, **term):
    expr[i].clear()
    expr[i].update(ie=i, **term)
replace(485, bvar=6)
for i in range(6):
    slot = 486 + 2*i
    replace(slot, bvar=5-i)
    replace(slot+1, app={"fn": slot-1, "arg": slot})
expr[499]["lam"]["body"] = 497
with open(sys.argv[2], "w") as target:
    for row in rows:
        print(json.dumps(row, separators=(",", ":"), sort_keys=True), file=target)
        if row.get("rconst", {}).get("body") == 505:
            break  # Later declarations can try to evaluate the looping definition.
PY
# The ordinary Rocq path checks typing without checking descent.
timeout 20 ./checker.exe --rocq "$work/tree-loop" >/dev/null
expect 1 REJECT --rocq "$work/tree-loop" "$work/rejected"
test ! -e "$work/rejected"
echo 'Readback CLI tests passed'
