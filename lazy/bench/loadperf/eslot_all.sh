#!/bin/bash
# E sizing per row: ESLOT row side load_ms run_ms nslots nforced
# trans_all_ms trans_forced_ms refs_all refs_forced (medians of 5; the
# instrumented harness, per-slot timers on).   eslot_all.sh OUT.tsv [BUILD]
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); top=$(cd "$here/../../.." && pwd)
OUT=${1:?out}; b=${2:-u}
ulimit -s unlimited
echo "# $(date -Is) $(hostname) $(git -C "$top" rev-parse --short HEAD) build=$b $(uptime)" > "$OUT"
for r in $("$top/lazy/bench/_build-unary/harness" list); do
  case $r in fold_Nadd) continue;; esac   # vlazy times out (RESULTS-kernel)
  timeout 300 "$top/_build/lp/harness-$b/harness" eslot "$r" vlazy 5 | tee -a "$OUT"
done
