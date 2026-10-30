#!/bin/sh
# WP-U7g gate (4): the extracted engine code has no fuel.
#   sh lazy/gates/nofuel-grep.sh [EXTRACTED_DIR]   (default: pipeline/extracted)
# Exit 0 iff every check passes.  See LAZY_URP_NOFUEL.md §3 WP-U7g.
cd "$(dirname "$0")/../.." || exit 3
X=${1:-pipeline/extracted}
ALLOW=lazy/gates/nofuel-letrec.txt
MODS="PartialLazy.ml PartialLazyFuel.ml ValueCall.ml ILLazyTree.ml VGTree.ml ValueTree.ml ValueDriverTree.ml
ValueTreeLazy.ml ValueTreeEager.ml TemplateSyntacticShortcut.ml ValueDirectModel.ml"
rc=0
present=
for m in $MODS; do
  if [ -f "$X/$m" ]; then present="$present $m"; else echo "note: $m (plan list) not extracted"; fi
done
# every other extracted module whose source is in lazy/ is an engine module too
for f in "$X"/*.ml; do
  m=$(basename "$f"); b=${m%.ml}
  case " $present " in *" $m "*) continue ;; esac
  for d in lazy/theories lazy/il2 lazy/legacy; do
    if [ -f "$d/$b.v" ]; then present="$present $m"; break; fi
  done
done
echo "engine modules extracted ($(echo $present | wc -w)):$present"
cd "$X" || exit 3
# (a) no fuel / closure_iter / vloop in the engine modules
out=$(grep -nE "\bfuel\b|infinite_fuel|closure_iter|vloop\b" $present)
if [ -n "$out" ]; then echo "FAIL (a): fuel in engine modules:"; echo "$out"; rc=1; else echo "ok (a): no fuel/closure_iter/vloop in engine modules"; fi
# (a') no derived-fuel interpreter in the engine modules (F, urp-f1..F4: the fuelled block and
# machine are definitions over f_depth / f_depth_ext, sealed, proof-side only; the dispatcher
# kev_fuelled is deleted, its role is M.run)
out=$(grep -nwE "f_depth|f_depth_ext|f_fuel|f_top|rtab|interp|kev_fuelled" $present)
if [ -n "$out" ]; then echo "FAIL (a'): derived fuel in engine modules:"; echo "$out"; rc=1; else echo "ok (a'): no f_depth/f_depth_ext/f_fuel/interp/kev_fuelled in engine modules"; fi
# (b) the comparisons are partial fixpoints (the fuel-free comparisons value_compare_p_lazy/_eager
# live in ValueTreeEngine; ValueTreeLazy/ValueTreeEager hold only proofs and are not extracted)
for m in ValueTreeEngine.ml; do
  if grep -q "computational_pfix" "$m" 2>/dev/null; then echo "ok (b): computational_pfix in $m"
  else echo "FAIL (b): no computational_pfix in $m"; rc=1; fi
done
# (c) the let rec definitions of the engine modules = the allowlist (multiset of module, name;
# type definitions `and t =` excluded)
tmp=$(mktemp -d)
for m in $present; do
  grep -nE "(^|[^A-Za-z0-9_])let rec [a-z_]|^ *and [a-z_]" "$m" | grep -vE "^[0-9]+: *and [a-z_][A-Za-z0-9_']* =\s*$" |
    sed -E "s/^([0-9]+):.*(let rec|and) ([a-z_][A-Za-z0-9_']*).*/$m \3/"
done | sort > "$tmp/found"
grep -vE '^\s*(#|$)' "$OLDPWD/$ALLOW" | awk '{print $1" "$2}' | sort > "$tmp/allow"
if diff "$tmp/allow" "$tmp/found" > "$tmp/diff"; then echo "ok (c): let rec list = allowlist ($(wc -l < "$tmp/found") definitions)"
else echo "FAIL (c): let rec list differs from $ALLOW (< allowlist, > extracted):"; cat "$tmp/diff"; rc=1; fi
# (c') no nat recursion except the reviewed NAT-data entries; no unclassified entry
nd=$(grep -c "| NAT-data" "$OLDPWD/$ALLOW"); unk=$(grep -vE '^\s*(#|$)' "$OLDPWD/$ALLOW" | grep -cvE "\| (S-list|S-term|S-tvalue|S-positive|S-lorec|NAT-data|PFIX|ACC|BOILERPLATE)")
if [ "$unk" -eq 0 ]; then echo "ok (c'): every allowlist entry classified ($nd NAT-data entries, listed for review)"
else echo "FAIL (c'): $unk unclassified allowlist entries"; rc=1; fi
rm -rf "$tmp"
# (d) the fuelled modules are not extracted; if any is, no function with a fuel parameter is.
# "fuel" in all of extracted/: only upstream's import parsers
# (export/theories: ExportJson.parse_value, structural on the input string; LeanNorm.sort_fuel, on
# the list length; LeanTranslate.close_nested_rec, upstream's nested-eliminator translation, on
# S (length of the recursor list)), which are not engine code and also run under --engine=old.
UPSTREAM_FUEL="ExportJson.ml LeanNorm.ml LeanTranslate.ml"
n=$(ls | grep -c "^ILLazyMachine\|^ValueDriverBlock")
if [ "$n" -eq 0 ]; then echo "ok (d): ILLazyMachine/ValueDriverBlock not extracted"
else echo "note (d): extracted although named fuelled: $(ls | grep "^ILLazyMachine.*\.ml$\|^ValueDriverBlock.*\.ml$" | tr '\n' ' ')(data types and fuel-free helpers only, checked below)"; fi
out=$(grep -n "fuel" *.ml | grep -v "^\($(echo $UPSTREAM_FUEL | sed 's/ /\\|/g')\):")
if [ -n "$out" ]; then echo "FAIL (d): fuel in extracted code:"; echo "$out" | head -40; rc=1
else echo "ok (d): no 'fuel' in extracted code outside upstream's $UPSTREAM_FUEL ($(grep -c fuel $UPSTREAM_FUEL | tr '\n' ' '))"; fi
exit $rc
