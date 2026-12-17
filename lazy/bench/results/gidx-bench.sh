#!/bin/bash
# WP-GIDX: interleaved int/unary, vlazy/veager, `run ROW SIDE 9` (median of 9), ROUNDS rounds.
# usage: gidx-bench.sh OUT_PREFIX LABEL INT_BIN UNARY_BIN ROUNDS ROW...
ulimit -s unlimited
OUTP=$1; LABEL=$2; BI=$3; BU=$4; ROUNDS=$5; shift 5
for k in int unary; do echo "# $(date -Is) $LABEL $k; run ROW SIDE 9, rounds=$ROUNDS interleaved int/unary; GC Rocq's" > $OUTP-$k.tsv; done
for r in $(seq 1 $ROUNDS); do
  for row in "$@"; do
    for k in int unary; do echo "# uptime r$r $row: $(uptime)" >> $OUTP-$k.tsv; done
    for side in vlazy veager; do
      for k in int unary; do
        if [ $k = int ]; then B=$BI; else B=$BU; fi
        l=$(timeout 600 $B run $row $side 9 2>&1); rc=$?
        [ $rc -eq 124 ] && l="$row	$side	timeout"
        echo "$r	$l" >> $OUTP-$k.tsv
      done
    done
  done
done
