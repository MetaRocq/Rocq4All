#!/bin/bash
# WP-U5: the pipeline table of lazy/gates/PR-DESCRIPTION.md section
# Performance, on pipeline/checker.exe with its --engine flag (WP-U4).
#   ./run_pipeline.sh OUT.tsv [RUNS] [ENGINES]
# Run after `make -C pipeline` at the top (it needs pipeline/checker.exe and
# pipeline/export_tests.exe).  PIPELINE=<dir> takes both from another tree.
# For each input (6 rows: stdlib_nat --prop / --sprop, synthetic_500,
# synthetic_2000, the Lean exports DirectImport, QuotImport, plus
# QuotNoSound), RUNS rounds (default 3), each round the ENGINES (default
# "old lazy eager") interleaved; one line per run:
#   input  flag  engine  round  verdict  wall_s maxrss_KB
# from /usr/bin/time; `uptime` is logged before each input.
# summarize_pipeline.py OUT.tsv prints the medians as a markdown table.
#
# Linkage (as pipeline/run_tests.sh): if pipeline/extracted/Driver.ml's
# lazy_engine / eager_engine is still WP-U4 phase 1's placeholder
# (old_engine), the header says so and every --engine=lazy|eager number is
# the old engine's; REQUIRE_ENGINES=1 makes that an error.
set -uo pipefail
cd "$(dirname "$0")"
OUT=${1:?output file}
RUNS=${2:-3}
ENGINES=${3:-"old lazy eager"}
P=$(cd "${PIPELINE:-../../pipeline}" && pwd)
[ -x "$P/checker.exe" ] && [ -x "$P/export_tests.exe" ] || { echo "no $P/checker.exe / export_tests.exe (make -C pipeline)"; exit 3; }
ulimit -s unlimited
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
"$P/export_tests.exe" "$W" > /dev/null || exit 3
: > "$OUT"
echo "# $(date -Is) host=$(hostname) runs=$RUNS engines=$ENGINES checker=$P/checker.exe" >> "$OUT"
echo "# commit $(git -C "$P" rev-parse --short HEAD) $(git -C "$P" status --porcelain | wc -l) dirty" >> "$OUT"
for e in lazy eager; do
  body=$(sed -n "/^let ${e}_engine /,/^\$/p" "$P/extracted/Driver.ml" 2>/dev/null)
  case "$body" in
    *ValueDirectModel.${e}_engine*) echo "# linkage: ${e}_engine = ValueDirectModel.${e}_engine" >> "$OUT" ;;
    *old_engine*) echo "# linkage: ${e}_engine is the PLACEHOLDER old_engine (WP-U4 phase 1)" >> "$OUT"
      if [ "${REQUIRE_ENGINES:-0}" = 1 ]; then echo "placeholder engine ${e}"; exit 3; fi ;;
    "") echo "# linkage: no ${e}_engine in extracted/Driver.ml" >> "$OUT"
      if [ "${REQUIRE_ENGINES:-0}" = 1 ]; then echo "no engine ${e}"; exit 3; fi ;;
    *) echo "# linkage: ${e}_engine is neither the placeholder nor ValueDirectModel's" >> "$OUT" ;;
  esac
done
INPUTS="stdlib_nat:--prop:$W/stdlib_nat.ndjson
stdlib_nat:--sprop:$W/stdlib_nat.ndjson
synthetic_500:--sprop:$W/synthetic_500.ndjson
synthetic_2000:--sprop:$W/synthetic_2000.ndjson
DirectImport:--sprop:$P/fixtures/lean/DirectImport.ndjson
QuotImport:--sprop:$P/fixtures/lean/QuotImport.ndjson
QuotNoSound:--sprop:$P/fixtures/lean/QuotNoSound.ndjson"
while IFS=: read -r name flag file; do
  [ -f "$file" ] || { echo "$name	$flag	-	-	MISSING	$file" >> "$OUT"; continue; }
  echo "# uptime $name $flag: $(uptime)" >> "$OUT"
  for r in $(seq 1 "$RUNS"); do
    for e in $ENGINES; do
      v=$(/usr/bin/time -f "%e %M" -o "$W/time" timeout "${R4A_TIMEOUT:-300}" \
            "$P/checker.exe" "--engine=$e" "$flag" "$file" "$W/out.ndjson" < /dev/null 2> /dev/null)
      rc=$?
      if [ $rc -eq 124 ]; then v=TIMEOUT; elif [ -z "$v" ]; then v="CRASH($rc)"; fi
      printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$name" "$flag" "$e" "$r" "$(echo "$v" | head -1 | cut -d' ' -f1)" "$(tail -1 "$W/time")" | tee -a "$OUT"
    done
  done
done <<< "$INPUTS"
