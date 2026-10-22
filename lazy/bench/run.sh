#!/bin/bash
# PROTOTYPE (lazy port, WP-B2): runs the harness over every row and side.
#   ./run.sh OUT.tsv [REPS] [TIMEOUT_S] [SIDES]      (after ./build_harness.sh)
# One process per (row, side), under `timeout`; a row that does not finish
# is logged as "timeout".  `uptime` is logged before every row.  ROWS='a|b'
# keeps only those rows.  GC: the harness runs under Rocq's GC policy by
# default (WP-KP item 0); ROCQGC=0 gives OCaml's defaults, the setting of
# every results/*.tsv written before WP-KP.  The header records which.
set -uo pipefail
cd "$(dirname "$0")"
OUT=${1:?output file}
REPS=${2:-7}
TO=${3:-300}
SIDES=${4:-"old eold elazy elazyskip elazy0"}
# HARNESS=_build-unary/harness: the unary build (WP-V7 step 6b)
H=${HARNESS:-./_build/harness}
ulimit -s unlimited
: > "$OUT"
echo "# $(date -Is) host=$(hostname) reps=$REPS timeout=${TO}s sides=$SIDES" >> "$OUT"
echo "# commit $(git rev-parse --short HEAD) $(git status --porcelain | wc -l) dirty" >> "$OUT"
if [ "${ROCQGC:-}" = 0 ]; then echo "# gc: OCaml defaults (ROCQGC=0)" >> "$OUT"; else echo "# gc: Rocq's policy (32 Mword minor heap, space_overhead 120)" >> "$OUT"; fi
for row in $($H list); do
  if [ -n "${ROWS:-}" ] && ! [[ "$row" =~ ^(${ROWS})$ ]]; then continue; fi
  echo "# uptime $row: $(uptime)" >> "$OUT"
  for side in $SIDES; do
    line=$(timeout "$TO" $H run "$row" "$side" "$REPS" 2>&1)
    rc=$?
    if [ $rc -eq 124 ]; then line="$row	$side	timeout"; elif [ $rc -ne 0 ]; then line="$row	$side	error	$(echo "$line" | tail -1)"; fi
    echo "$line" | tee -a "$OUT"
  done
done
