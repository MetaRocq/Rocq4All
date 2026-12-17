# R302 resume (set-model run 302) — stopped for context inside C4; tree clean
Landed (NestedListSem.v, end): C2 56d5c9d1c `lval`, `leaf_value`; C3 2716ebd18/22425bb5f `inner_nil_ok`,
`inner_cons_ok` (obligation context env γ0 separate from γ), `cons_term_local`; C4 parts 25582b4c9 `inner_hpi`,
`leaf_value_obl` (leaf call ≡ lval from inner obligations; hyps hF, hQv, hj explicit), c944d650e `benv`, `Ysel`,
`Ysel_at`, 65ede8358 `outer_step_agree` (outer case at f ≡ outer obligation term at y := Ysel .. f x).
NEXT (C4 rest): define, with `obt brs := tCase ci p (tRel 0) (map (fun br0 => {| bcontext := bcontext br0;
  bbody := repl_leaves (S #|bcontext br0|) (bbody br0) |}) brs)`:
  `Definition Hout g v γ (d : def sort term) ci p brs (t : fnode) (r : fnode -> ZFSet) : ZFSet :=
     interp g v (scons (pfst t.2) (ctx_env 1 [Ysel g v γ ci p brs (curn g v 1 d.(dtype) γ (fun e => r (0, e)))
       (pfst t.2)] γ)) (obt brs).`
  then `Hout_agree`: typed r, node (0,e) ⇒ Hout .. (0,e) r ≡ fstep g v γ [d] (fun _ => 1) (fun _ => tCase ci p
  (tRel 0) brs) (0,e) r (tenvn 1 E e = scons (pfst e) E definitionally) via outer_step_agree + leaf_value_obl.
  Still to locate: pfst e ∈ g_ind ⇒ x ≡ ctor_val idecl k bs (ctor_guard, case_sel_ctor at ModelSets.v:627),
  leaf field ∈ in_L, hF from r typed. Then hstep (lfold_ext + outer obligation_at), NF.fix_sol_nested; D after.
