#!/bin/bash
# Builds an instrumented copy of pipeline/checker.exe into _build/lp/pipe
# (top-level _build, git-ignored): pipeline/_build's extracted sources plus
# lp_instr.ml, with the engine entry points' computational_pfix_fast,
# LazyFront.closure_step and VGTree.mk_lazy_prog_of shadowed by timed
# wrappers (semantics unchanged).  Measurement only.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
top=$(cd "$here/../../.." && pwd)
B=$top/_build/lp/pipe
rm -rf "$B"; mkdir -p "$B"
cp "$top"/pipeline/extracted/*.ml "$top"/pipeline/extracted/*.mli "$top"/pipeline/{shell,main}.ml "$here/lp_instr.ml" "$B/"
cd "$B"
rm -f Inputs.ml Inputs.mli ExportTests.ml ExportTests.mli
shadow='let computational_pfix_fast f sel fast a = Lp_instr.wrap f sel fast a'
# ValueTreeEngine: before value_compare_pw; ValueTreeEntries: after the opens
python3 - "$shadow" <<'PY'
import sys,re
sh=sys.argv[1]
s=open('ValueTreeEngine.ml').read()
s=s.replace('(** val value_compare_pw :', sh+'\n\n(** val value_compare_pw :',1); open('ValueTreeEngine.ml','w').write(s)
s=open('ValueTreeEntries.ml').read()
s=s.replace('(** val hyp_goals', sh+'\n\n(** val hyp_goals',1); open('ValueTreeEntries.ml','w').write(s)
s=open('VGTree.ml').read()
s=s.replace('type evbody_t =','let closure_step a b c s = Lp_instr.timed_closure (fun () -> LazyFront.closure_step a b c s)\n\ntype evbody_t =',1)
s=s.replace('(** val closure_t :','let mk_lazy_prog_of c a b d t = Lp_instr.timed_mk (fun () -> mk_lazy_prog_of c a b d t)\n\n(** val closure_t :',1)
open('VGTree.ml','w').write(s)
s=open('ValueDriverDirect.ml').read()
s=s.replace('(** val closure_d :','let closure_step a b c s = Lp_instr.timed_closure (fun () -> LazyFront.closure_step a b c s)\n\n(** val closure_d :',1)
open('ValueDriverDirect.ml','w').write(s)
# entry counters (calls that reach the engine, including its syntactic shortcuts)
s=open('ValueTreeEntries.ml').read()
s=s.replace('(** val value_entries','let value_compare_pw d o decls u g a s t u0 = incr Lp_instr.n_entry_cmp; value_compare_pw d o decls u g a s t u0\nlet value_types_pw d o decls u g a b = incr Lp_instr.n_entry_ty; value_types_pw d o decls u g a b\nlet value_head_pw d o decls u g a = incr Lp_instr.n_entry_hd; value_head_pw d o decls u g a\n\n(** val value_entries',1)
open('ValueTreeEntries.ml','w').write(s)
PY
grep -c Lp_instr ValueTreeEngine.ml ValueTreeEntries.ml VGTree.ml ValueDriverDirect.ml
ulimit -s unlimited
FILES=$(ocamlfind ocamldep -sort *.mli *.ml)
for f in $FILES; do ocamlfind ocamlopt -g -w -a -package rocq-runtime.kernel,unix -c $f; done
CMX=$(for f in $FILES; do case $f in *.ml) echo ${f%.ml}.cmx;; esac; done)
ocamlfind ocamlopt -g -package rocq-runtime.kernel,unix -linkpkg $CMX -o checker.exe
echo built $B/checker.exe
