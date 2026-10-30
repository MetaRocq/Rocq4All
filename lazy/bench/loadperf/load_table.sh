#!/bin/bash
# Per row and build (u = unary, the checker's; i = int numerals): the plain
# harness's split (run ROW vlazy 7: median wall / load / run) and the
# instrumented harness's stage split (profload, timers on; per load), and
# padload 0 (|env|).  One TSV line per row and build:
#   row build env wall load run  stage=ms ... (stage calls in brackets)
#   load_table.sh OUT.tsv [ROWS]
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); bench=$(cd "$here/.." && pwd); top=$(cd "$bench/../.." && pwd)
OUT=${1:?out}; ROWS=${2:-$(ulimit -s unlimited; "$bench/_build-unary/harness" list)}
ulimit -s unlimited
echo "# $(date -Is) $(hostname) $(git -C "$top" rev-parse --short HEAD) $(uptime)" > "$OUT"
for r in $ROWS; do
  for b in u i; do
    case $b in u) H=$bench/_build-unary/harness;; i) H=$bench/_build/harness;; esac
    I=$top/_build/lp/harness-$b/harness
    plain=$(timeout 120 "$H" run "$r" vlazy 7 | awk -F'\t' '{print $3"\t"$5"\t"$9"\t"$10}')
    env=$(timeout 120 "$I" padload "$r" vlazy 0 head 1 | awk -F'\t' '{print $4}')
    load=$(echo "$plain" | cut -f3)
    # about 0.3 s of loads, at least 3, at most 2000
    n=$(python3 -c "import sys; l=float(sys.argv[1] or 1); print(max(3, min(2000, int(300/max(l,0.001)))))" "${load:-1}")
    st=$(timeout 300 "$I" profload "$r" vlazy "$n" | awk -F'\t' '/^LPH/{split($3,a," "); split($4,c," "); printf "%s=%s[%s] ", $2, a[1], c[1]}')
    printf '%s\t%s\t%s\t%s\t%s\n' "$r" "$b" "$env" "$plain" "$st" | tee -a "$OUT"
  done
done
