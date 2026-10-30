#!/bin/bash
# E0 (design E, RESULTS-load.md §8): the load guard, on the plain unary harness
# (_build-unary/harness, `make harness`; the checker's numerals).
#   load_guard.sh OUT [ROWS] [PADROWS] [PADS]
# writes OUT-eslot.tsv (harness eslot ROW vlazy 5, every row: load/run, slots,
# forced slots, their translation) and OUT-pad.tsv (harness padload ROW vlazy K
# head|tail 7 on PADROWS x PADS).  Compare two runs: summarize_guard.py.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); top=$(cd "$here/../.." && pwd)
H=${HARNESS:-$here/_build-unary/harness}
OUT=${1:?out prefix}
ulimit -s unlimited
ROWS=${2:-$("$H" list)}
PADROWS=${3:-"beta_8 add200 map200 C1_gcd_wf mr_string_of_kername"}
PADS=${4:-"0 1000 4000 16000"}
hdr="# $(date -Is) $(hostname) $(git -C "$top" rev-parse --short HEAD) $(uptime)"
echo "$hdr" > "$OUT-eslot.tsv"
for r in $ROWS; do
  case $r in fold_Nadd) continue;; esac   # vlazy times out (RESULTS-kernel)
  timeout 300 "$H" eslot "$r" vlazy 5 | tee -a "$OUT-eslot.tsv"
done
echo "$hdr" > "$OUT-pad.tsv"
for r in $PADROWS; do for k in $PADS; do for h in head tail; do
  [ "$k" = 0 ] && [ "$h" = tail ] && continue
  timeout 300 "$H" padload "$r" vlazy "$k" "$h" 7 | tee -a "$OUT-pad.tsv"
done; done; done
