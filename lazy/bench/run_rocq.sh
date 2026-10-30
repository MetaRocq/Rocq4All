#!/bin/bash
# PROTOTYPE (lazy port, WP-B2): the in-Rocq reference timings.
#   ./run_rocq.sh OUTDIR
# (1) BenchRocq.v: Rocq's lazy on each quoted row; the drivers by vm_compute
#     on the families and the big-environment rows;
# (2) Rocq4All's own PCUIC benchmark, safechecker/benchmarks/ConversionBenchmarks.v,
#     unchanged (plan section 6, item 5: the sanity point against README.md).
set -uo pipefail
ulimit -s unlimited
cd "$(dirname "$0")"
OUT=${1:?output dir}
mkdir -p "$OUT"
export OCAMLPATH=$(realpath ../../template-rocq)${OCAMLPATH:+:$OCAMLPATH}
ARGS=$(grep -v '^#\|^$\|\.v$\|^-arg' _RocqProject.in | tr '\n' ' ')
echo "# $(date -Is) $(uptime)" > "$OUT/rocq.log"
python3 gen_rows.py rocq > BenchRocq.v
/usr/bin/time -f "# BenchRocq.v %e s %M KB" rocq c -q $ARGS BenchRocq.v >> "$OUT/rocq.log" 2>&1
echo "# $(date -Is) $(uptime)" > "$OUT/pcuic.log"
(cd ../../safechecker && /usr/bin/time -f "# ConversionBenchmarks.v %e s %M KB" make -f benchmarks/Makefile) >> "$OUT/pcuic.log" 2>&1
