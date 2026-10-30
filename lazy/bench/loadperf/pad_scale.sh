#!/bin/bash
# Environment-size scaling: load and run (medians of N, after Gc.full_major)
# with K extra declarations before (head) or after (tail) the row's own
# environment.  pad_scale.sh OUT.tsv [ROWS] [PADS] [BUILDS]
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); top=$(cd "$here/../../.." && pwd)
OUT=${1:?out}; ROWS=${2:-"beta_8 add200 map200 C1_gcd_wf mr_string_of_kername"}
PADS=${3:-"0 1000 4000 16000"}; BUILDS=${4:-"u i"}
ulimit -s unlimited
echo "# $(date -Is) $(hostname) $(git -C "$top" rev-parse --short HEAD) $(uptime)" > "$OUT"
echo "# PAD row side env head pad load_ms run_ms build" >> "$OUT"
for b in $BUILDS; do for r in $ROWS; do for k in $PADS; do for h in head tail; do
  [ "$k" = 0 ] && [ "$h" = tail ] && continue
  l=$(timeout 300 "$top/_build/lp/harness-$b/harness" padload "$r" vlazy "$k" "$h" 7)
  echo "$l	$b" | tee -a "$OUT"
done; done; done; done
