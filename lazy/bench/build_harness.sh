#!/bin/bash
# PROTOTYPE (lazy port, WP-B2): builds the OCaml harness from extracted/.
# Run after `make` (which extracts) and share_literals.py.
# UNARY=1 (WP-V7 step 6b): from extracted-unary/ (BenchExtractUnary.v, no
# numeral directives) into _build-unary/, on the cyclic fuel.
set -euo pipefail
cd "$(dirname "$0")"
if [ "${UNARY:-0}" = 1 ]; then SRC=extracted-unary; B=_build-unary; else SRC=extracted; B=_build; fi
rm -rf $B; mkdir -p $B
cp $SRC/*.ml $SRC/*.mli harness.ml $B/
cd $B
if [ "${UNARY:-0}" = 1 ]; then
  { echo 'let default = let rec f = Datatypes.S f in f'
    echo 'let rec nat k = if k = 0 then Datatypes.O else Datatypes.S (nat (k - 1))'; } > fuel.ml
else
  # WP-U5: no fixed fuel bound.  Numerals as int cannot hold the cyclic fuel;
  # max_int is never exhausted in practice (the fuel is consumed only by
  # matching, one step per peel).  This build is for comparison with the
  # pre-WP-U5 tables only; urp.tsv is measured on the unary build.
  { echo 'let default = max_int'; echo 'let nat (k : int) = k'; } > fuel.ml
fi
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
echo built $B/harness
