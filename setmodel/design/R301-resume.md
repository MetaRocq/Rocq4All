# R301 resume (set-model run 301) — stopped for context after C1; tree clean
Landed (NestedListSem.v, end): A 3abb52976 `outer_okb_shape`, `outer_okb_inv`, `leaves_fix`,
`leaves_obligations`, `brs_leaves_okb_nth`, `leaves_okb_inv`, `nested_obligations_inner/outer`;
B a69ffb296 `cover_of_ind` (abstract), `nested_cover` (via nested_leaf_ind + genv_of_ind_block; `Module NF :=
ModelNestedFix Z` added, use `NF.determined`); C1 fb9944cb9 `nth_mapi_at`, `outer_case_agree`.
NEXT (C2): leaf value. Define
  `Definition lval g v (E : nat -> ZFSet) (F : nat) (u : term) (j : nat) : ZFSet :=
     match u with tFix [d'] _ => match d'.(BasicAst.dbody) with tLambda _ _ _ _ _ (tCase _ _ _ [bn; bc]) =>
       lfold (interp g v E bn.(bbody)) (fun a xs y => interp g v (ctx_env 4 [xs; a; y; app (E F) a] E)
         (rename (cons_ren F) (cons_body F bc.(bbody)))) (E j) | _ => ∅ end | _ => ∅ end.`
  (= lfold in_base in_step (γ j) of Section InnerFix), then
  `leaf_value`: under inner_fix_value's premises, `γ j ∈ in_L`, sB non-prop:
  `interp g v γ (tApp na sA sB A B (tFix [d] 0) (tRel j)) ≡ lval g v γ F (tFix [d] 0) j` (inner_fix_value + app_lam).
  Get inner_fix_value's explicit arg order first: scratch file `Module T (Z:IZFU) (C:ChoiceOp Z). Include
  NestedListSem.NestedListSemCore Z C. About inner_fix_value. End T.` compiled with
  `rocq c ${=FL}` (zsh: FL must be word-split) from setmodel/.
Then C3: cons/nil_ok from inner obligations via obligation_at (renamed cons term is closed in 4: tail irrelevant);
C4: H (0,e) r := interp g v (tenvn 1 (ctx_env 1 [Y (pfst e) r] γ) e) obterm, Y x r := case_sel x (mapi (fun k br =>
lval (ctx_env n (g_branch .. x) [x; curn 1 ..; γ]) (S n) leaf j) brs); agree = outer_case_agree + leaf_value;
hstep of nested_cover = lfold_ext on the leaf spine + obligation_at (outer); assemble with NF.fix_sol_nested.
