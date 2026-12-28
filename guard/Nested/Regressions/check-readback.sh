#!/usr/bin/env bash
# Run after building the guard, with the arena extraction plugin on Rocq's path.
set -euo pipefail
cd "$(dirname "$0")/../../../setmodel"
make Makefile.tests
make -f Makefile.tests ../guard/Nested/Regressions/ReadbackEnvironmentTests.vo \
  ../guard/Nested/Regressions/RoseReadback.vo

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
paths=()
while read -r -a line; do
  paths+=("${line[@]}")
done < <(grep '^-[RQ] ' _RocqTests)
if [[ -n ${ROCQ_EXTRACTION_FINDLIB:-} ]]; then
  paths+=(-I "$ROCQ_EXTRACTION_FINDLIB")
fi

cat > "$work/SmokeExtraction.v" <<EOF_V
From MetaRocq.Common Require Import config.
From MetaRocq.SetModel Require Import ReadbackEnvironmentTests ReadbackPipeline RoseReadback.
From Stdlib Require Import ExtrOcamlBasic ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString ExtrOCamlPArray.
Set Warnings "-extraction-opaque-accessed,-extraction-logical-axiom,-extraction-reserved-identifier".
Extraction Language OCaml.
Set Extraction Output Directory "$work".
Separate Extraction EnvironmentTests.run EnvironmentTests.duplicate EnvironmentTests.forward_reference
  EnvironmentTests.variable_run EnvironmentTests.method_run EnvironmentTests.mismatch_run
  EnvironmentTests.nested_run EnvironmentTests.let_run EnvironmentTests.two_run
  EnvironmentTests.alias_run EnvironmentTests.product_run EnvironmentTests.indexed_run EnvironmentTests.record_run
  EnvironmentTests.helper_run EnvironmentTests.missing_helper
  ReadbackPipeline.reconstructed sprop_checker_flags RoseInput.tree_input.
EOF_V
rocq c "${paths[@]}" "$work/SmokeExtraction.v"
cd "$work"
echo '(lang dune 3.10)' > dune-project
cat > dune <<'EOF_DUNE'
(executable
 (name smoke)
 (modes byte)
 (flags (:standard -rectypes -w -a -warn-error -a))
 (libraries rocq-runtime.kernel unix))
EOF_DUNE
cat > smoke.ml <<'EOF_ML'
open Datatypes
module E = ReadbackEnvironmentTests.EnvironmentTests
let test label computation expected =
  let ok = Stdlib.Option.is_some (computation.Partial.value (Obj.repr ())) in
  Printf.printf "%s: %s\n%!" label (if ok then "ACCEPT" else "REJECT");
  if ok <> expected then failwith label
let () =
  test "nested rose reconstruction"
    (ReadbackPipeline.ReadbackPipeline.reconstructed Config.sprop_checker_flags
       RoseReadback.RoseInput.tree_input) true;
  test "descending fix" (E.run O) true;
  test "non-decreasing fix" (E.run (S (S O))) false;
  test "captured variable" (E.variable_run O) true;
  test "captured let binding" (E.let_run O) true;
  test "capture under two binders" (E.two_run O) true;
  test "captured function" (E.method_run O) true;
  test "captured function after nested matches" (E.nested_run O) true;
  test "incorrect captured type" (E.mismatch_run O) false;
  test "non-decreasing open fix" (E.variable_run (S O)) false;
  test "non-decreasing nested open fix" (E.nested_run (S (S O))) false;
  test "duplicate declaration" (E.duplicate O) false;
  test "captured type alias" (E.alias_run O) true;
  test "alias in captured method type" (E.product_run O) true;
  test "indexed family" (E.indexed_run O) true;
  test "non-decreasing indexed capture" (E.indexed_run (S O)) false;
  test "record projection" (E.record_run O) true;
  test "invalid projection" (E.record_run (S O)) false;
  test "recursive constant from the prefix" (E.helper_run O) true;
  test "missing recursive constant" (E.missing_helper O) false;
  test "forward reference" (E.forward_reference O) false
EOF_ML
dune exec --root . -j 4 ./smoke.bc
