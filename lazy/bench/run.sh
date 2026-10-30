#!/bin/bash
# PROTOTYPE (lazy port, WP-B2): runs the harness over every row and side.
#   ./run.sh OUT.tsv [REPS] [TIMEOUT_S] [SIDES]      (after ./build_harness.sh)
# One process per (row, side), under `timeout`; a row that does not finish
# is logged as "timeout".  `uptime` is logged before every row.  ROWS='a|b'
# keeps only those rows.  NF-0: every line ends with maxrss_KB (/usr/bin/time -f %M; also
# for a row that timed out or was killed); MEMMAX=16G runs each process in a systemd user scope
# with MemoryMax=MEMMAX (no swap), a killed row is logged as "oom".  MEMMAX defaults to 12G
# (the uncapped fold_Nadd reached 58 GB and took the machine down; MEMMAX=none disables the cap).  GC: the harness runs under Rocq's GC policy by
# default (WP-KP item 0); ROCQGC=0 gives OCaml's defaults, the setting of
# every results/*.tsv written before WP-KP.  The header records which.
set -uo pipefail
cd "$(dirname "$0")"
OUT=${1:?output file}
REPS=${2:-7}
TO=${3:-300}
SIDES=${4:-"old fuelold vlazy veager"}
# WP-U5: the default is the unary build (`make unary`: numerals as Rocq's
# inductives, the cyclic infinite fuel, as pipeline/checker.exe);
# HARNESS=./_build/harness: the int-numeral build (`make harness-int`)
H=${HARNESS:-./_build-unary/harness}
ulimit -s unlimited
: > "$OUT"
echo "# $(date -Is) host=$(hostname) reps=$REPS timeout=${TO}s sides=$SIDES" >> "$OUT"
echo "# harness $H" >> "$OUT"
echo "# commit $(git rev-parse --short HEAD) $(git status --porcelain | wc -l) dirty" >> "$OUT"
if [ "${ROCQGC:-}" = 0 ]; then echo "# gc: OCaml defaults (ROCQGC=0)" >> "$OUT"; else echo "# gc: Rocq's policy (32 Mword minor heap, space_overhead 120)" >> "$OUT"; fi
for row in $($H list); do
  if [ -n "${ROWS:-}" ] && ! [[ "$row" =~ ^(${ROWS})$ ]]; then continue; fi
  echo "# uptime $row: $(uptime)" >> "$OUT"
  for side in $SIDES; do
    CAP=(); [ "${MEMMAX:=12G}" != none ] && CAP=(systemd-run --user --scope --quiet -p MemoryMax="$MEMMAX" -p MemorySwapMax=0)
    line=$(/usr/bin/time -f %M -o "$OUT.rss" "${CAP[@]}" timeout "$TO" $H run "$row" "$side" "$REPS" 2>&1)
    rc=$?
    rss=$(grep -E '^[0-9]+$' "$OUT.rss" 2>/dev/null | tail -1); rm -f "$OUT.rss"
    if [ $rc -eq 124 ]; then line="$row	$side	timeout"
    elif [ $rc -eq 137 ] || [ $rc -eq 9 ] || echo "$line" | grep -q 'Out of memory\|Out_of_memory\|Killed'; then line="$row	$side	oom"
    elif [ $rc -ne 0 ]; then line="$row	$side	error	$(echo "$line" | tail -1)"; fi
    printf '%s\t%s\n' "$(echo "$line" | grep -v 'Command exited with\|Command terminated by' | tail -1)" "${rss:-?}" | tee -a "$OUT"
  done
done
