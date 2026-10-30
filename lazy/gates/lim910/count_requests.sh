#!/bin/bash
# WP-urp-lim910: per-input request counts of the value engines (engine answers and split-step
# fallbacks per kind: conversion, types, head; the WP-urp-u7h §3 /
# urp-u8staged method, made repeatable).
#   count_requests.sh PIPELINE_DIR BUILD_DIR OUT.tsv
# PIPELINE_DIR: a built pipeline/ (checker.exe, export_tests.exe, fixtures/); BUILD_DIR: a scratch
# directory for the instrumented copy (instrument.py on PIPELINE_DIR/extracted).  Builds
# BUILD_DIR/checker-instr.exe (the same ocamlfind recipe as pipeline/Makefile) and runs it with
# --engine=lazy and --engine=eager on: every manifest input of pipeline/Inputs.v (export_tests.exe),
# the derived staged_bad, every fixtures/lean/*.ndjson and every crafted fixture (its manifest's
# flags).  One TSV row per (input, engine): input, flags, engine, verdict, reference verdict
# (the uninstrumented checker.exe, same engine), then the DECLCOUNT fields (site=count ...);
# NF-0: split:* = executions of the old split body's arms (compare_step, neutral_step, whnf_step,
# infer_step, sort_step) and the local step's requests of the old conversion (split:import_*).
set -uo pipefail
P=$(cd "${1:?pipeline dir}" && pwd); B=$(mkdir -p "${2:?build dir}" && cd "$2" && pwd); OUT=${3:?output tsv}
H=$(cd "$(dirname "$0")" && pwd)
ulimit -s unlimited
PKGS=rocq-runtime.kernel
if [ ! -x "$B/checker-instr.exe" ]; then
  python3 "$H/instrument.py" "$P/extracted" "$P" "$B" || exit 3
  ( cd "$B" && ocamlfind ocamlopt -w -a -package $PKGS -c $(ocamlfind ocamldep -sort *.mli *.ml) \
    && ocamlfind ocamlopt -package $PKGS -linkpkg $(ocamlfind ocamldep -sort *.ml | tr ' ' '\n' | grep -v -e '^main.ml$' -e '^export_tests.ml$' -e '^$' | sed 's/\.ml$/.cmx/') main.cmx -o checker-instr.exe ) \
    > "$B/build.log" 2>&1 || { tail -20 "$B/build.log"; exit 3; }
fi
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
"$P/export_tests.exe" "$W" > /dev/null || exit 3
sed 's/^{"const":{"name":28,"us":\[\]},"ie":\(9\|11\)}$/{"forallE":{"binderInfo":"default","body":7,"name":0,"type":7},"ie":\1}/' \
  "$W/staged_delta.ndjson" > "$W/staged_bad.ndjson"
{ echo "# $(date -Is) instrumented copy of $P/extracted (git $(git -C "$P" rev-parse --short HEAD)); flags as the manifests; sites: $B/sites.tsv"
  printf 'input\tflags\tengine\tverdict\treference\tcounts\n'; } > "$OUT"
flags_of() { for w in $1; do printf ' --%s' "$w"; done; }
one() { # one NAME FLAGS FILE
  for e in lazy eager; do
    # shellcheck disable=SC2046
    v=$(timeout "${R4A_TIMEOUT:-600}" "$B/checker-instr.exe" --engine=$e $(flags_of "$2") "$3" "$W/out.ndjson" < /dev/null 2> "$W/err")
    [ $? -eq 124 ] && v=TIMEOUT
    ref=$(timeout "${R4A_TIMEOUT:-600}" "$P/checker.exe" --engine=$e $(flags_of "$2") "$3" "$W/out2.ndjson" < /dev/null 2> /dev/null)
    c=$(grep '^DECLCOUNT' "$W/err" | sed 's/^DECLCOUNT *//')
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$2" "$e" "$v" "$ref" "$c" | tee -a "$OUT"
  done
}
while read -r name flags verdict; do
  [ -f "$W/$name.ndjson" ] || continue
  one "$name" "$flags" "$W/$name.ndjson"
done < "$W/manifest"
one staged_bad sprop "$W/staged_bad.ndjson"
for f in "$P"/fixtures/lean/*.ndjson; do one "lean_$(basename "$f" .ndjson)" sprop "$f"; done
while read -r name verdict rest; do
  case "$name" in '#'*|'') continue ;; esac
  [ -f "$P/fixtures/lean/crafted/$name.ndjson" ] && one "crafted_$name" sprop "$P/fixtures/lean/crafted/$name.ndjson"
done < "$P/fixtures/lean/crafted/manifest"
echo "done: $OUT"
