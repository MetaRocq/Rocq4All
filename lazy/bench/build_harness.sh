#!/bin/bash
# PROTOTYPE (lazy port, WP-B2): builds the OCaml harness from extracted/.
# Run after `make` (which extracts) and share_literals.py.
set -euo pipefail
cd "$(dirname "$0")"
rm -rf _build; mkdir -p _build
cp extracted/*.ml extracted/*.mli harness.ml _build/
cd _build
# literals of the stubbed primitive types (BenchExtract.v): extraction prints
# them through the kernel's Float64/Uint63, here the OCaml values themselves
echo 'let of_float (x : float) = x' > float64.ml
echo 'let of_int (x : int) = x' > uint63.ml
# extraction writes [bytestring.ml]: OCaml's module name is Bytestring either way
FILES=$(ocamlfind ocamldep -sort *.ml *.mli)
FLAGS="-w -a"
if ocamlfind ocamlopt -config | grep -q '^flambda: true'; then FLAGS="$FLAGS -O3"; fi
ulimit -s unlimited
for f in $FILES; do
  case $f in
    *.mli) ocamlfind ocamlopt $FLAGS -package unix -c $f ;;
    *.ml)  ocamlfind ocamlopt $FLAGS -package unix -c $f ;;
  esac
done
CMX=$(for f in $FILES; do case $f in *.ml) echo ${f%.ml}.cmx;; esac; done)
ocamlfind ocamlopt $FLAGS -package unix -linkpkg $CMX -o harness
echo built _build/harness
