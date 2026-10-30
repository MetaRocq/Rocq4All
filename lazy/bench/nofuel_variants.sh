#!/bin/bash
# WP-U7i DIAGNOSIS ONLY (not a fix, not reviewed code): builds scratch variants
# of the unary harness whose extracted fuel-free engine is hand-patched, to
# attribute the fuel-free engines' overhead (RESULTS-urp-nofuel.md §Cause).
#   ./nofuel_variants.sh DIR      (after `make unary`; writes DIR/{tail,hyb,hybt}/_build-unary/harness)
# tail: PartialLazy.orec_inst runs a call whose continuation is the identity
#       (`o_rec x (fun x => o_ret x)`, a tail call of the fuelled code) as an
#       OCaml tail call (the identity continuations of ILLazyTree/VGTree/
#       ValueDriverTree replaced by one shared closure, compared physically).
# hyb:  ValueTreeEngine.ebody answers the evaluator calls Cev (Eeval/Eapply/
#       Emkthunk/Emkthunks) by the FUELLED direct-style machine
#       (ILLazyMachine.eval/apply/mkthunk/mkthunks on the cyclic fuel), i.e. a
#       stand-in for a direct-style evaluator (LAZY_URP_NOFUEL §1.4 follow-up);
#       the driver and ops stay lorec.  The fuelled machine is literally equal
#       to the tree evaluator (U7b), so verdicts are unchanged.
# hybt: hyb + tail.
set -euo pipefail
cd "$(dirname "$0")"
D=${1:?dir}
mk() { rm -rf "$D/$1"; mkdir -p "$D/$1"; cp -a extracted-unary harness.ml build_harness.sh "$D/$1/"; }
tail_patch() { python3 - "$1" <<'PY'
import sys
d = sys.argv[1] + '/extracted-unary/'
p = d + 'PartialLazy.ml'; s = open(p).read()
old = "  | Rocq_o_rec (x, k) -> orec_inst f a (k (r x __ __)) r"
assert old in s
s = s.replace("let rec orec_inst f a e r =", "let tail_k : Obj.t = Obj.repr (fun x -> Rocq_o_ret x)\n\nlet rec orec_inst f a e r =", 1)
s = s.replace(old, "  | Rocq_o_rec (x, k) -> if Obj.repr k == tail_k then Obj.magic (r x __ __) else orec_inst f a (k (r x __ __)) r")
open(p, 'w').write(s)
open(d + 'PartialLazy.mli', 'a').write('val tail_k : Obj.t\n')
for f in ['ILLazyTree.ml', 'VGTree.ml', 'ValueDriverTree.ml']:
    p = d + f; s = open(p).read()
    s = s.replace('(Obj.magic (fun x -> Rocq_o_ret x))', '(Obj.magic PartialLazy.tail_k)').replace('(fun x -> Rocq_o_ret x)', '(Obj.magic PartialLazy.tail_k)')
    open(p, 'w').write(s)
PY
}
hyb_patch() { python3 - "$1" <<'PY'
import sys
p = sys.argv[1] + '/extracted-unary/ValueTreeEngine.ml'; s = open(p).read()
old = "    | Cev (f, mr, e) -> ev_body f mr e\n"
assert old in s
s = s.replace(old, '''    | Cev (f, mr, e) ->
      (match e with
       | Eeval (g, t, env, args) -> Rocq_o_ret (Obj.magic (ILLazyMachine.eval f mr Fuel.default g t env args))
       | Eapply (g, v, args) -> Rocq_o_ret (Obj.magic (ILLazyMachine.apply f mr Fuel.default g v args))
       | Emkthunk (g, t, env) -> Rocq_o_ret (Obj.magic (ILLazyMachine.mkthunk f mr Fuel.default g t env))
       | Emkthunks (g, l, env) -> Rocq_o_ret (Obj.magic (ILLazyMachine.mkthunks f mr Fuel.default g l env))
       | _ -> ev_body f mr e)
''')
open(p, 'w').write(s)
PY
}
mk tail; tail_patch "$D/tail"
mk hyb; hyb_patch "$D/hyb"
mk hybt; tail_patch "$D/hybt"; hyb_patch "$D/hybt"
for v in tail hyb hybt; do (cd "$D/$v" && UNARY=1 ./build_harness.sh); done
