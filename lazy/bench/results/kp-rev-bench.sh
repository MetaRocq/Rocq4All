#!/bin/bash
# interleaved before/after; one process per measurement (harness run ROW SIDE 1); harness default GC
S=/tmp/claude-1000/-home-yannick-research-computation-proof-lazy-vm-compute/39bbca10-ee52-44b3-b3f5-73abb8afc0bb/scratchpad/rv
ulimit -s unlimited
OUT=$1; REPS=$2; shift 2
echo "# $(date -Is) reps=$REPS bins: before=lv-INT 3be80e92f (3fc854ee0's harness), fix1=3.1 only (scratch build), after=7aa971db2 (per-field incl. de_decl), after3=final (3.1 + 3.4, de_decl plain); harness default GC" > $OUT
for row in "$@"; do
  echo "# uptime $row: $(uptime)" >> $OUT
  for r in $(seq 1 $REPS); do
    for b in $BINS; do
      for side in vlazy veager; do
        l=$(timeout 120 $S/harness_$b run $row $side 1 2>&1); rc=$?
        [ $rc -eq 124 ] && l="$row	$side	timeout"
        echo "$b	$r	$l" >> $OUT
      done
    done
  done
done
