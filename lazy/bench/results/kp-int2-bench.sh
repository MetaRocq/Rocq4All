#!/bin/bash
# interleaved: rows x reps x binaries x sides; one process per measurement (harness run ROW SIDE 1)
S=/tmp/claude-1000/-home-yannick-research-computation-proof-lazy-vm-compute/39bbca10-ee52-44b3-b3f5-73abb8afc0bb/scratchpad/int
ulimit -s unlimited
export ROCQGC=1
OUT=$1; REPS=$2; shift 2
echo "# $(date -Is) reps=$REPS bins: v67=lv-V67 ac36bf976, int1=lv-INT 1270a34b4, A=lv-INT 3fc854ee0; GC Rocq's (ROCQGC=1, A's default)" > $OUT
for row in "$@"; do
  echo "# uptime $row: $(uptime)" >> $OUT
  for r in $(seq 1 $REPS); do
    for b in v67 int1 A; do
      for side in vlazy veager evalue-on; do
        l=$(timeout 60 $S/harness_$b run $row $side 1 2>&1); rc=$?
        [ $rc -eq 124 ] && l="$row	$side	timeout"
        echo "$b	$r	$l" >> $OUT
      done
    done
  done
done
