#!/bin/bash
# Load/run split of the conversion calls of the instrumented checker
# (build_instr_checker.sh) on the pipeline inputs and the Lean fixtures.
#   pipe_split.sh OUTDIR [ENGINES]
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); top=$(cd "$here/../../.." && pwd)
C=$top/_build/lp/pipe/checker.exe; P=$top/pipeline
OUT=${1:?outdir}; ENGINES=${2:-"lazy eager"}; mkdir -p "$OUT"
ulimit -s unlimited
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
[ -f "$P/tests/stdlib_nat.ndjson" ] || "$P/export_tests.exe" "$P/tests" > /dev/null
INPUTS="stdlib_nat --prop $P/tests/stdlib_nat.ndjson
synthetic_500 --sprop $P/tests/synthetic_500.ndjson
synthetic_2000 --sprop $P/tests/synthetic_2000.ndjson
DirectImport --sprop $P/fixtures/lean/DirectImport.ndjson
QuotImport --sprop $P/fixtures/lean/QuotImport.ndjson
QuotNoSound --sprop $P/fixtures/lean/QuotNoSound.ndjson"
for t in $P/tests/*.ndjson; do n=$(basename $t .ndjson); case $n in stdlib_nat|synthetic_*) continue;; esac
  fl=$(awk -v n=$n '$1==n{print $2}' $P/tests/manifest); INPUTS="$INPUTS
$n --${fl:-sprop} $t"; done
while read -r name flag file; do
  for e in $ENGINES; do
    for e2 in old; do :; done
    /usr/bin/time -f "%e %M" -o "$W/t" env LP_LOG="$OUT/$name.$e.calls.tsv" "$C" --engine=$e $flag "$file" > "$W/o" 2> "$W/err"
    lp=$(grep "^LP " "$W/err" | tr "\n" " ")
    /usr/bin/time -f "%e %M" -o "$W/t2" "$P/checker.exe" --engine=old $flag "$file" > /dev/null 2>&1
    printf '%s\t%s\t%s\t%s\twall %s\told_wall %s\t%s\n' "$name" "$flag" "$e" "$(tail -1 $W/o)" "$(tail -1 $W/t)" "$(tail -1 $W/t2)" "$lp"
  done
done <<< "$INPUTS"
