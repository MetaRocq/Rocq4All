(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICNestedListGuard
  PCUICNestedStructural PCUICNestedStructuralCorrect PCUICGuardCorrectProofs PCUICFixShape.
From MetaRocq.PCUIC Require Import PCUICRecursionSyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require ModelNoInductives.
From MetaRocq.SetModel Require Import GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import GuardInst PositivityInst NestedDirectConsistency NestedGuardDirect.
From MetaRocq.SetModel Require Import NestedListSem NestedFixedPoint.
Import NestedListGuard.

(** * The direct route under the guard for recursion through [list] (run 292)

    [list_nested_guard] ([PCUICNestedListGuard.v]) extends the structural guard
    by the decidable class [nested_listb].  Its structural part is solved
    by [structural_solution]; for the nested class the unique solution of
    the fixpoint equation in the model is the premise
    [nested_list_semantics], stated exactly as [guard_solutions] asks it,
    restricted to the accepted nested fixpoints ([list_nested_solutions]).
    With it, [env_model_wf_nestedc_guard] gives the model and the
    consistency of environments whose definitions are typed under
    [list_nested_guard] over inductive blocks checked by the direct route.

    Run 308: [nested_list_semantics] is proved ([nested_list_semantics_holds],
    from [nested_list_steps_nil] and the side conditions [outer_sideb]
    of [nested_listb]), and the guard theorems at the end of the module no
    longer take it as a premise: see [design/R308-nested-guard-done.md]. *)

Module NestedListGuardDirectCore (Import Z : IZFU) (Import C : ChoiceOp Z).
Include NestedListSem.NestedListSemCore Z C.
Import L.

(** The semantic premise of the nested class: every accepted nested
    fixpoint, typed under [list_nested_guard] over a model, has a unique
    solution of its equations. *)
Definition nested_list_semantics {cf : checker_flags} {gc : GuardChecker} : Type :=
  forall (Σ : global_env) φ, env_model Σ -> params_below Σ -> nested_blocks_mono Σ -> on_global_univs Σ.(universes) ->
  forall Γ mfix, nested_listb Σ mfix = true ->
    @fix_prems cf list_nested_guard (Σ, φ) (genv_of Σ.(declarations)) Γ mfix ->
    Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
      sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
      exS (list ZFSet) (uniqueS (fix_sol #|mfix|
        (fix_tys (genv_of Σ.(declarations)) v γ mfix) (fix_bods (genv_of Σ.(declarations)) v γ mfix)))).

(** ** Run 305: the semantics of an accepted list-nested fixpoint whose outer
    match is at the empty universe instance.  Remaining explicit premises:
    every constructor has a branch ([hbrs]), all leaves recurse on the same
    list type [tInd lst pu' [T]] ([hL1]), the parameters of the match read
    the same in the block and in the environment ([hpars]) and list
    closedness of the list instance ([hpuc], run 307, replacing list
    introduction).  Run 306 replaced the monotonicity witness by
    [nested_blocks_mono] (see [nested_blocks_mono_of_shape]) and derives the
    leaf instance lengths from the premises ([leaf_univs_of_prems]). *)

(** No field of a list-shaped block has the type [L' u' [I pi pars]]. *)
Lemma list_shape_field_ne Σ lst mdecl i idecl k cdecl j dcl lst' u' ind pi pars :
  list_shapedb Σ lst = true -> lookup_env Σ lst.(inductive_mind) = Some (InductiveDecl mdecl) ->
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error cdecl.(cstr_args) j = Some dcl -> dcl.(decl_type) = tInd lst' u' [tInd ind pi pars] -> False.
Proof.
  intros hsh hl hi hk hj ht. unfold list_shapedb in hsh. rw hl in hsh.
  move/andP: hsh => [_ hsh].
  destruct (ind_bodies mdecl) as [|b [|]] eqn:hbs; [discriminate| |discriminate].
  try rw hbs in hi. destruct i as [|[]]; cbn in hi; try discriminate. injection hi as <-.
  destruct (ind_ctors b) as [|cn [|cc [|]]] eqn:hcs; try discriminate. try rw hcs in hk.
  move/andP: hsh => [/andP [/andP [/andP [/andP [_ _] hn0] _] hca] _].
  destruct k as [|[|k]]; cbn in hk; [| |destruct k; discriminate]; injection hk as <-.
  - destruct (cstr_args cn) eqn:ha; [try rw ha in hj; destruct j; discriminate|discriminate].
  - unfold cons_argsb in hca. destruct (cstr_args cc) as [|dl [|da [|]]] eqn:ha; try discriminate. try rw ha in hj.
    move/andP: hca => [hta htl].
    destruct j as [|[|j]]; cbn in hj; [| |destruct j; discriminate]; injection hj as <-.
    + rw ht in htl. discriminate.
    + rw ht in hta. apply eqb_eq in hta. discriminate.
Qed.

(** A block with a field [L' u' [I pi pars]] on itself, [L'] list-shaped, is not plainly positive. *)
Lemma nested_not_plain Σ kn mdecl lst i idecl k cdecl j dcl u' ind pi pars :
  lookup_env Σ kn = Some (InductiveDecl mdecl) -> list_shapedb Σ lst = true ->
  ind.(inductive_mind) = kn ->
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error cdecl.(cstr_args) j = Some dcl -> dcl.(decl_body) = None ->
  dcl.(decl_type) = tInd lst u' [tInd ind pi pars] -> ~ plain_positivity kn mdecl.
Proof.
  intros hl hsh hkn hi hk hj hb ht [_ hp].
  have h1 := proj1 (Forall_forall _ _) hp _ (nth_error_In _ _ hi).
  have h2 := proj1 (Forall_forall _ _) h1 _ (nth_error_In _ _ hk).
  have h3 := proj1 (Forall_forall _ _) h2 _ (nth_error_In _ _ hj).
  destruct h3 as [_ h3]. have h4 := h3 hb. rw ht in h4. cbn in h4.
  rw hkn eqb_refl in h4. cbn in h4.
  move: h4. destruct (eqb_spec lst.(inductive_mind) kn) as [e|ne]; [intros _|intros h; rw andb_false_r in h; discriminate h].
  rw -e in hl. exact (list_shape_field_ne Σ lst mdecl i idecl k cdecl j dcl lst u' ind pi pars hsh hl hi hk hj ht).
Qed.

(** The guard premise of [nested_steps_leaves] from [nested_blocks_mono]. *)
Lemma nested_block_guard (Σ : global_env) φ (hu : on_global_univs Σ.(universes)) (hbm : nested_blocks_mono Σ)
    pre kn mdecl rest u :
  Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest -> ~ plain_positivity kn mdecl ->
  exists G, gclosed G /\ Box (ctor_mono_on (block_base (genv_of rest) kn mdecl) kn mdecl G) /\
    forall v, satisfies v (global_ext_constraints (Σ, φ)) -> G (PCUICUnivSubstitutionConv.subst_instance_valuation u v).
Proof.
  intros hd hnp. exists (mono_sat (global_constraints (mk_global_env Σ.(universes) rest Σ.(retroknowledge)))).
  split; [exact (mono_sat_closed _)|]. split; [exact (hbm _ _ _ _ hd hnp)|].
  intros v hv. apply (proj2 (mono_sat_closed _)). apply satisfies_union in hv as [_ hv].
  exact (mono_sat_of_univs _ _ hu hv).
Qed.



(** Both guard implementations discharge the same three premises.
    The types and bodies are interpreted at the signature used by the
    nested rule, which may have lost outer universe lifts. *)
Record nested_evidence {cf : checker_flags} (gc : GuardChecker) (Σ : global_env) φ Γ (d : def sort term) : Type := {
  ne_obligations : forall ob, In ob (nested_obligations [d]) ->
    on_obligation (Prop_local_conj (fun Δ t T => @typing cf gc (Σ, φ) Δ t T)
      (PtyX (Σ, φ) (genv_of Σ.(declarations)))) Γ ob;
  ne_head : forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
    headok (genv_of Σ.(declarations)) v γ d.(dtype);
  ne_body : forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
    forall l, #|l| = #|[d]| ->
    (forall k, k < #|[d]| -> nth k l ∅ ∈ interp (genv_of Σ.(declarations)) v γ (fdty [d] k)) ->
    forall k, k < #|[d]| ->
    interp (genv_of Σ.(declarations)) v (ctx_env #|[d]| (List.rev l) γ) (fdbody [d] k)
      ∈ interp (genv_of Σ.(declarations)) v γ (fdty [d] k);
  ne_dom : forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
    dom_ok (genv_of Σ.(declarations)) v γ [d]
}.
Arguments ne_obligations {_ _ _ _ _ _} _ _ _.
Arguments ne_head {_ _ _ _ _ _} _ _ _ _ _.
Arguments ne_body {_ _ _ _ _ _} _ _ _ _ _.
Arguments ne_dom {_ _ _ _ _ _} _ _ _ _ _.

(** The instance lengths at the leaves follow from the typing of the leaf
    domains: each inner obligation binds the leaf domain [L], which is the
    leaf's case-instance, so [inversion_tInd] gives a consistent instance. *)
Lemma leaf_univs_of_prems {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) φ {g : genv}
  (uniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m') Γ d na sT sP T P na' s1 s2 A B ci p brs :
  nested_listb Σ [d] = true ->
  (forall ob, In ob (nested_obligations [d]) ->
    on_obligation (Prop_local_conj (fun Δ t T => @typing cf gc (Σ, φ) Δ t T)
      (PtyX (Σ, φ) g)) Γ ob) ->
  d.(dtype) = tProd na sT sP T P ->
  d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs) ->
  leaf_univs (Σ, φ) brs.
Proof.
  intros hn hp hty hbd br k d' j hk hin ci' p' bn bc na2 s3 s4 A2 B2 hbd'.
  have hd : outer_okb Σ d = true by (have h0 := hn; move/andP: h0 => [h0 _]; exact h0).
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd) as (_ & _ & _ & _ & _ & _ & _ & _ & hbrs & _).
  have hbin : In br brs := nth_error_In _ _ hk.
  destruct (branch_okb_leaf _ _ _ _ _ _ _ (hbrs br hbin) hin) as [hok _].
  destruct (inner_okb_shape _ _ _ _ hok) as (na3 & sL & sQ & L & Q & na4 & s5 & s6 & A3 & B3 & ci3 & p3 & bn3 & bc3 & hty3 & hbd3).
  rw hbd' in hbd3. injection hbd3 as <- <- <- <- <- <- <- <- <-.
  destruct (inner_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok hty3 hbd') as (_ & _ & _ & _ & _ & _ & hL & hls & _).
  have hob : exists t, In (mk_fix_obligation [ob_bind sL L; ob_bind sT T; ob_bind sQ Q; ob_bind sP P] t Q sQ) (nested_obligations [d]).
  { eexists. apply (nested_obligations_inner d na sT sP T P na' s1 s2 A B ci p brs br d' j hty hbd hbin hin).
    unfold inner_obligations. rw hty3 hbd'. right. left. reflexivity. }
  destruct hob as [t hob].
  destruct (hp _ hob) as [_ [ht _]].
  cbn in ht.
  destruct (PCUICAlphaAdmissible.inversion_tProd ht) as [_ ht1].
  destruct (PCUICAlphaAdmissible.inversion_tProd ht1) as [_ ht2].
  destruct (PCUICAlphaAdmissible.inversion_tProd ht2) as [_ ht3].
  destruct (PCUICAlphaAdmissible.inversion_tProd ht3) as [hj _].
  pose proof (unlift_TypUniv hj) as hLt. rw hL in hLt.
  destruct (PCUICAlphaAdmissible.inversion_tInd hLt) as [mdecl [idecl [_ [[hdm _] [hc _]]]]].
  unfold list_shapedb in hls.
  destruct (lookup_env Σ (inductive_mind ci')) as [[cb|ml]|] eqn:hl; try (cbn in hls; discriminate hls).
  exists ml. split; [exact hl|].
  rw (uniq _ _ _ (lookup_global_In' _ _ _ hl) hdm). exact (consistent_instance_length hc).
Qed.

(** Run 307: the leaf field of an actual node lies in [⟦tInd lst pu' [T]⟧],
    read off [ctor_fits] at the least fixed point; the list instance [pu']
    is assumed to read alike at the block valuation and at [v]. *)
Lemma node_field_in {cf : checker_flags} {gc : GuardChecker} Σ (m : env_model Σ) pre rest kn mdecl
    (hg0 : genv_ok (block_base (genv_of rest) kn mdecl))
    (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params))
    (hpar : forall R R' w, tagree (gV (block_base (genv_of rest) kn mdecl) kn mdecl R) w
              (gV (block_base (genv_of rest) kn mdecl) kn mdecl R') w (ptel mdecl))
    (G : valuation -> Prop) (hGc : gclosed G) (hmG : ctor_mono_on (block_base (genv_of rest) kn mdecl) kn mdecl G)
    ind idecl pi pars lst pu' u v A0 k cdecl bs j dcl :
  Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
  ~ In kn (map fst pre) ->
  ind.(inductive_mind) = kn -> block_noocc kn mdecl = false ->
  nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  G (PCUICUnivSubstitutionConv.subst_instance_valuation u v) ->
  vagree (PCUICUnivSubstitutionConv.subst_instance_valuation pi (PCUICUnivSubstitutionConv.subst_instance_valuation u v))
         (PCUICUnivSubstitutionConv.subst_instance_valuation u v) ->
  (forall R, map (interp (gV (block_base (genv_of rest) kn mdecl) kn mdecl R)
                    (PCUICUnivSubstitutionConv.subst_instance_valuation u v) (fun _ => ∅)) pars = A0) ->
  closedn 0 (tInd lst pu' [tInd ind pi pars]) ->
  list_shapedb Σ lst = true ->
  inst_agree pu' pu' (PCUICUnivSubstitutionConv.subst_instance_valuation u v) v ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> no_letsb cdecl.(cstr_args) = true ->
  nth_error cdecl.(cstr_args) j = Some dcl ->
  dcl.(decl_type) = tInd lst pu' [tInd ind pi pars] ->
  ctor_val idecl k bs ∈ (genv_of Σ.(declarations)).(g_ind) ind u v A0 ->
  nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈
    (genv_of Σ.(declarations)).(g_ind) lst pu' v [(genv_of Σ.(declarations)).(g_ind) ind u v A0].
Proof.
  intros hd hpre hkn hb hi hnp hG hv hpars hcl hls hia hk hnl hj ht hx.
  rw (genv_of_ind_block Σ pre rest kn mdecl ind u v A0 hd hpre hkn hb) in hx |- *.
  set w := PCUICUnivSubstitutionConv.subst_instance_valuation u v in hx hG hv hpars hia |- *.
  set g0 := block_base (genv_of rest) kn mdecl in hx hg0 hpar hmG hpars |- *.
  have hx' := fstS (ZFincomp _ _ _) hx.
  have hΨ := block_lfp_unfold_on g0 kn mdecl hg0 hnpars hpar G hGc hmG w _ _ _ hG (sndS hx').
  unfold blockΨ in hΨ. rw hi in hΨ. destruct hΨ as [_ [_ [hsem _]]].
  unfold ind_sem_v in hsem. destruct (sndS (fstS (ZFincomp _ _ _) hsem)) as [k' [bs' [hxv hf]]].
  destruct (ctor_val_inj_all idecl k k' bs bs' hnp hxv) as [hkk [hbs]]. destruct hkk.
  have hf' := transpS (fun z => ctor_fits _ w mdecl idecl _ _ k z) (sym hbs) hf.
  have hfl := ctor_fits_field _ w mdecl idecl _ _ k bs cdecl dcl j hk hnl hj ltac:(rw ht; exact hcl) hf'.
  rw ht in hfl.
  change (nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈ (gV g0 kn mdecl (block_lfp g0 kn mdecl)).(g_ind) lst pu' w
    [(gV g0 kn mdecl (block_lfp g0 kn mdecl)).(g_ind) ind pi w (map (interp (gV g0 kn mdecl (block_lfp g0 kn mdecl)) w (fun _ => ∅)) pars)]) in hfl.
  rw hpars in hfl.
  assert (eX : (gV g0 kn mdecl (block_lfp g0 kn mdecl)).(g_ind) ind pi w A0 ≡
      fib (bbnd mdecl w) (block_lfp g0 kn mdecl w) ind.(inductive_ind) A0).
  { unfold gV. cbn [g_ind]. rw hkn eqb_refl. apply fib_vagree; [apply block_lfp_inv|exact hv]. }
  have hfl' := transpS (fun X => nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈
    (gV g0 kn mdecl (block_lfp g0 kn mdecl)).(g_ind) lst pu' w [X]) eX hfl.
  clear hfl eX.
  set Y := fib (bbnd mdecl w) (block_lfp g0 kn mdecl w) ind.(inductive_ind) A0 in hfl' |- *.
  destruct (eqb_spec lst.(inductive_mind) kn) as [ekn|nkn].
  - exfalso.
    have hl : lookup_env Σ lst.(inductive_mind) = Some (InductiveDecl mdecl).
    { unfold lookup_env. rw hd ekn. exact (lookup_global_app_notin _ _ _ _ hpre). }
    exact (list_shape_field_ne Σ lst mdecl _ idecl k cdecl j dcl lst pu' ind pi pars hls hl hi hk hj ht).
  - have e : (gV g0 kn mdecl (block_lfp g0 kn mdecl)).(g_ind) lst pu' w [Y] = (genv_of rest).(g_ind) lst pu' w [Y].
    { unfold gV. cbn [g_ind]. destruct (eqb_spec lst.(inductive_mind) kn); [contradiction|reflexivity]. }
    rw e in hfl'. clear e.
    have hfv := transpS (fun z => nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈ z)
      (fstS (sndS (genv_of_ok rest)) lst pu' pu' w v [Y] hia) hfl'.
    have hsd : single_declb Σ lst.(inductive_mind) = true.
    { unfold list_shapedb in hls. destruct (lookup_env Σ lst.(inductive_mind)) as [[|ml]|]; try discriminate.
      move/andP: hls => [_ hm].
      destruct (ind_bodies ml) as [|b [|b' bs0]]; try (cbn in hm; discriminate).
      destruct (ind_ctors b) as [|cn [|cc [|cc' cs]]]; try (cbn in hm; discriminate).
      move/andP: hm => [_ hm]. unfold plain_blockb in hm. move/andP: hm => [hm _]. exact hm. }
    destruct (in_dec Kername.eq_dec lst.(inductive_mind) (map fst pre)) as [hin|hnin].
    + exfalso. unfold single_declb in hsd. rw hd in hsd. apply eqb_eq in hsd.
      have hr := single_decl_notin pre _ rest _ hsd hin.
      rw (genv_of_ind_notin rest lst pu' v [Y] hr) in hfv. destruct (ZFinempty _ hfv).
    + rw hd genv_of_ind_app //. cbn [genv_of g_ind]. unfold ind_of.
      destruct (eqb_spec lst.(inductive_mind) kn); [contradiction|exact hfv].
Qed.

Theorem nested_list_steps_nil {cf : checker_flags} {base : GuardChecker} {gc : GuardChecker} (Σ : global_env) φ
  (m : env_model (gc:=base) Σ) (hpb : params_below Σ) (hu : on_global_univs Σ.(universes)) (hbm : nested_blocks_mono Σ) Γ d na sT sP T P na' s1 s2 A B ci p brs lst pu'
  (hn : nested_listb Σ [d] = true)
  (hp : forall ob, In ob (nested_obligations [d]) ->
    on_obligation (Prop_local_conj (fun Δ t T => @typing cf gc (Σ, φ) Δ t T)
      (PtyX (Σ, φ) (genv_of Σ.(declarations)))) Γ ob)
  (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hpu0 : p.(puinst) = [])
  (hbrs : forall mdecl idecl, lookup_env Σ ci.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl) ->
     nth_error mdecl.(ind_bodies) ci.(ci_ind).(inductive_ind) = Some idecl ->
     forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> exists br, nth_error brs k = Some br)
  (hL1 : forall br k (d' : def sort term) j na sL sQ L Q, nth_error brs k = Some br ->
     In (tFix [d'] 0, j) (leaves br.(bbody)) -> d'.(dtype) = tProd na sL sQ L Q -> L = tInd lst pu' [T])
  (hpars : forall pre rest mdecl, Σ.(declarations) = pre ++ (ci.(ci_ind).(inductive_mind), InductiveDecl mdecl) :: rest ->
     forall v γ, satisfies v (global_ext_constraints (Σ, φ)) -> sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
     forall R, map (interp (gV (block_base (genv_of rest) ci.(ci_ind).(inductive_mind) mdecl) ci.(ci_ind).(inductive_mind) mdecl R)
                    (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v) (fun _ => ∅)) p.(pparams)
                  = map (interp (genv_of Σ.(declarations)) v γ) p.(pparams))
  (hpuc : closedu_instance 0 pu') :
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) -> sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
    list_steps (genv_of Σ.(declarations)) v γ d).
Proof.
  have hlu := leaf_univs_of_prems Σ φ (em_uniq Σ m) Γ d na sT sP T P na' s1 s2 A B ci p brs hn hp hty hbd.
  have hd : outer_okb Σ d = true by (have h0 := hn; move/andP: h0 => [h0 _]; exact h0).
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (_ & hcT & hcP & _ & hsP & hplain & hpr & hT & hbr & sQ & Q & hcod & hlv).
  destruct (nested_block_data Σ m _ hplain)
    as (pre & rest & mdecl & idecl & hdecl & hnotin & hlk & hidecl & hnp & hlets & hnpars & hfr).
  have hg0 := block_base_ok _ ci.(ci_ind).(inductive_mind) mdecl (genv_of_ok rest).
  have hpar := @block_hpar cf Σ.(universes) Σ.(retroknowledge) _ mdecl rest hfr (hpb pre _ mdecl rest hdecl).
  destruct (outer_first_leaf Σ d na sT sP T P na' s1 s2 A B ci p brs sQ Q hd hty hbd hcod)
    as (k0 & br0 & d0 & j0 & na1 & sL & ci' & p' & bn & bc & na3 & s3 & s4 & A' & B' & args & dcl0
        & hbk0 & hin0 & hty0 & hbd0 & hls0 & hcl0 & hargs & hdcl0 & hdt0).
  have e := hL1 br0 k0 d0 j0 na1 sL sQ _ Q hbk0 hin0 hty0. injection e as hlst hpu'.
  unfold ctor_args_of in hargs. rw hlk hidecl in hargs. cbn in hargs.
  destruct (nth_error idecl.(ind_ctors) k0) as [cdecl0|] eqn:hk0; [|discriminate].
  injection hargs as hargs. subst args.
  have hnoocc := block_noocc_leaf _ mdecl idecl cdecl0 dcl0 _ k0 j0 _ _ ci.(ci_ind) p.(puinst) p.(pparams)
    hidecl hk0 hdcl0 ltac:(rw hdt0 hT; reflexivity) eq_refl.
  have hclo : closedn 0 (tInd lst pu' [tInd ci.(ci_ind) p.(puinst) p.(pparams)]) by (rw -hlst -hpu' -hT; exact hcl0).
  have hlsh : list_shapedb Σ lst = true by (rw -hlst; exact hls0).
  have hdt : dcl0.(decl_type) = tInd lst pu' [tInd ci.(ci_ind) p.(puinst) p.(pparams)] by (rw hdt0 hlst hpu' hT; reflexivity).
  have hb0 : dcl0.(decl_body) = None.
  { have hl := hlets k0 cdecl0 hk0. unfold no_letsb in hl. move/forallb_forall: hl => hl.
    move: (hl dcl0 (nth_error_In _ _ hdcl0)). destruct (decl_body dcl0); [discriminate|reflexivity]. }
  have hnpl := nested_not_plain Σ _ mdecl lst _ idecl k0 cdecl0 j0 dcl0 pu' ci.(ci_ind) p.(puinst) p.(pparams)
    hlk hlsh eq_refl hidecl hk0 hdcl0 hb0 hdt.
  destruct (nested_block_guard Σ φ hu hbm pre _ mdecl rest p.(puinst) hdecl hnpl) as (G & hGc & [hmG] & hG).
  have hpu : forall ml, lookup_env Σ lst.(inductive_mind) = Some (InductiveDecl ml) ->
      #|pu'| = #|abstract_instance ml.(ind_universes)|.
  { intros ml hml. destruct (hlu br0 k0 d0 j0 hbk0 hin0 ci' p' bn bc na3 s3 s4 A' B' hbd0) as (ml0 & hml0 & hlen).
    rw hlst hml in hml0. injection hml0 as <-. rw -hpu'. exact hlen. }
  have hvag : forall v, vagree (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst)
                   (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v))
                 (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v)
    by (intros v; rw hpu0; exact (vagree_inst_nil v)).
  constructor. intros v γ hv hγ.
  refine (nested_steps_leaves (Σ, φ) m (fun Δ t T => @typing cf gc (Σ, φ) Δ t T) Γ v γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q pre rest _ mdecl idecl lst pu'
    hg0 hnpars hpar G hGc hmG hd hty hbd hcod hp hv hγ hlu hdecl hnotin hlk eq_refl hidecl hnp hlets
    (hbrs mdecl idecl hlk hidecl) hL1 hnoocc (hG v hv) (hvag v) (hpars pre rest mdecl hdecl v γ hv hγ) hclo hlsh hpu
    _).
  intros k cdecl bs j dcl hk hx hj ht.
  subst T.
  assert (hia : inst_agree pu' pu' (PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v) v).
  { have hc := vagree_closedu_instance pu' p.(puinst) v hpuc. split; [intros s; reflexivity|]. intros i. exact (proj2 hc i). }
  exact (node_field_in Σ m pre rest _ mdecl hg0 hnpars hpar G hGc hmG ci.(ci_ind) idecl p.(puinst) p.(pparams) lst pu'
    p.(puinst) v _ k cdecl bs j dcl hdecl hnotin eq_refl hnoocc hidecl hnp (hG v hv) (hvag v) (hpars pre rest mdecl hdecl v γ hv hγ)
    hclo hlsh hia hk (hlets k cdecl hk) hj ht hx).
Qed.


(** * Run 308: the side conditions [outer_sideb] and [nested_list_semantics] *)
Lemma outer_sideb_inv Σ d na' s1 s2 A B ci p brs :
  outer_sideb Σ d = true -> d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs) ->
  p.(puinst) = [] /\ p.(pparams) = [] /\ ctors_countb Σ ci.(ci_ind) #|brs| = true /\
  exists L Ls, leaf_doms brs = L :: Ls /\ (forall L', In L' Ls -> L' = L) /\ closed_inst_domb L = true.
Proof.
  unfold outer_sideb. intros h hbd. rw hbd in h.
  move/andP: h => [h hl]. move/andP: h => [h hc]. move/andP: h => [h0 h1].
  split; [destruct (puinst p); [reflexivity|discriminate]|].
  split; [destruct (pparams p); [reflexivity|discriminate]|].
  split; [exact hc|].
  destruct (leaf_doms brs) as [|L Ls]; [discriminate|].
  move/andP: hl => [hf hcl]. exists L, Ls. split; [reflexivity|]. split; [|exact hcl].
  intros L' hin. move/forallb_forall: hf => hf. apply eqb_eq. exact (hf L' hin).
Qed.

Lemma ctors_countb_inv Σ ind n mdecl idecl : ctors_countb Σ ind n = true ->
  lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mdecl) ->
  nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl -> #|idecl.(ind_ctors)| = n.
Proof.
  unfold ctors_countb. intros h hl hi. rw hl hi in h. move/andP: h => [_ h]. apply eqb_eq. exact h.
Qed.

Lemma leaf_doms_in brs k br x : nth_error brs k = Some br -> In x (leaves br.(bbody)) ->
  In (fix_dom x.1) (leaf_doms brs).
Proof.
  intros hk hx. unfold leaf_doms. apply (in_map (fun l : term × nat => fix_dom l.1)). apply in_concat. exists (leaves br.(bbody)).
  split; [|exact hx]. apply (in_map (fun br : branch term => leaves br.(bbody))). exact (nth_error_In _ _ hk).
Qed.


(** In a general guard environment, induction on encoded pairs provides
    the spine and nested descent facts normally obtained from block
    least fixed points. No spine induction is requested of the guard. *)
Definition component_lists {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) Σ g) (ind : Fold.pair_induction) v
    (hv : satisfies v (global_ext_constraints Σ)) : list_facts Σ g v.
Proof.
  constructor.
  - intros i md u X x shape lk sz.
    exact (Fold.list_by_components ind Σ g env i md u v X x shape lk sz hv).
  - intros i k md b u pv iv cv. exact (ge_branch _ _ env i k md b u v pv iv cv).
Defined.

Lemma all_in_components (P Q : ZFSet -> SProp) l :
  all_in P l -> all_in Q l -> all_in (fun a => P a ∧ Q a) l.
Proof.
  induction l; cbn; [constructor|]. intros [hp hps] [hq hqs].
  exact (mkAndS (mkAndS hp hq) (IHl hps hqs)).
Qed.

Theorem component_steps_nil {cf : checker_flags} {base : GuardChecker} {gc : GuardChecker} (Σ : global_env) φ
  g (env : guard_environment (cf:=cf) (Σ, φ) g) (ind : Fold.pair_induction) Γ d na sT sP T P na' s1 s2 A B ci p brs lst pu'
  (hn : nested_listb Σ [d] = true)
  (hp : forall ob, In ob (nested_obligations [d]) ->
    on_obligation (Prop_local_conj (fun Δ t T => @typing cf gc (Σ, φ) Δ t T)
      (PtyX (Σ, φ) g)) Γ ob)
  (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hpu0 : p.(puinst) = [])
  (hbrs : forall mdecl idecl, lookup_env Σ ci.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl) ->
     nth_error mdecl.(ind_bodies) ci.(ci_ind).(inductive_ind) = Some idecl ->
     forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> exists br, nth_error brs k = Some br)
  (hL1 : forall br k (d' : def sort term) j na sL sQ L Q, nth_error brs k = Some br ->
     In (tFix [d'] 0, j) (leaves br.(bbody)) -> d'.(dtype) = tProd na sL sQ L Q -> L = tInd lst pu' [T])
  (hpp : p.(pparams) = [])
  (hpuc : closedu_instance 0 pu') :
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) -> sat_ctx g v γ Γ ->
    list_steps g v γ d).
Proof.
  have hlu := leaf_univs_of_prems Σ φ (ge_uniq _ _ env) Γ d na sT sP T P na' s1 s2 A B ci p brs hn hp hty hbd.
  have hd : outer_okb Σ d = true by (have h0 := hn; move/andP: h0 => [h0 _]; exact h0).
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (_ & hcT & hcP & _ & hsP & hplain & hpr & hT & hbr & sQ & Q & hcod & hlv).
  destruct (plain_blockb_inv Σ _ hplain) as (mdecl & idecl & hlk & hidecl & hnp & hlets).
  destruct (outer_first_leaf Σ d na sT sP T P na' s1 s2 A B ci p brs sQ Q hd hty hbd hcod)
    as (k0 & br0 & d0 & j0 & na1 & sL & ci' & p' & bn & bc & na3 & s3 & s4 & A' & B' & args & dcl0
        & hbk0 & hin0 & hty0 & hbd0 & hls0 & hcl0 & hargs & hdcl0 & hdt0).
  have e := hL1 br0 k0 d0 j0 na1 sL sQ _ Q hbk0 hin0 hty0. injection e as hlst hpu'.
  unfold ctor_args_of in hargs. rw hlk hidecl in hargs. cbn in hargs.
  destruct (nth_error idecl.(ind_ctors) k0) as [cdecl0|] eqn:hk0; [|discriminate].
  injection hargs as hargs. subst args.
  have info : ind_informative idecl.
  { left. intro h. rw h in hk0. destruct k0; discriminate. }
  subst lst pu'.
  destruct (hlu br0 k0 d0 j0 hbk0 hin0 ci' p' bn bc na3 s3 s4 A' B' hbd0) as (ml & hml & hsize).
  constructor. intros v γ hv hΓ.
  pose (m := component_lists (Σ, φ) g env ind v hv).
  pose (w := PCUICUnivSubstitutionConv.subst_instance_valuation p.(puinst) v).
  assert (node : forall x, x ∈ interp g v γ T -> is_ctor_val g w mdecl idecl [] [] x).
  { intros x hx. rw hT hpp in hx.
    destruct (ge_ind_sub _ _ env ci.(ci_ind) mdecl idecl p.(puinst) v [] x
      (conj (lookup_global_In' _ _ _ hlk) hidecl) info hv hx) as [_ [sem _]].
    unfold ind_sem in sem. rw firstn_nil skipn_nil in sem.
    exact (sndS (fstS (ZFincomp _ _ _) sem)). }
  assert (fits : forall k bs, ctor_val idecl k bs ∈ interp g v γ T ->
      ctor_fits g w mdecl idecl [] [] k bs).
  { intros k bs hx. destruct (node _ hx) as [k' [bs' [ex hf]]].
    destruct (ctor_val_inj_all idecl k k' bs bs' hnp ex) as [e1 [e2]]. destruct e1.
    exact (transpS (fun z => ctor_fits g w mdecl idecl [] [] k z) (sym e2) hf). }
  assert (hlen : forall k cdecl bs, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp g v γ T -> #|bs| = #|cdecl.(cstr_args)|).
  { intros k cd bs hk hx. have hf := fits k bs hx. unfold ctor_fits in hf. rw hk in hf.
    rw -(ctx_ass_len _ (hlets _ _ hk)). exact (eqS_nat _ _ (fstS hf)). }
  assert (hfld : forall k cdecl bs j dcl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     ctor_val idecl k bs ∈ interp g v γ T ->
     nth_error cdecl.(cstr_args) j = Some dcl -> dcl.(decl_type) = tInd ci'.(ci_ind) p'.(puinst) [T] ->
     nth (#|cdecl.(cstr_args)| - S j) bs ∅ ∈ interp g v γ (tInd ci'.(ci_ind) p'.(puinst) [T])).
  { intros k cd bs j dd hk hx hj ht.
    have fld := ctor_fits_field _ w mdecl idecl [] [] k bs cd dd j hk (hlets _ _ hk) hj
      ltac:(rw ht; exact hcl0) (fits k bs hx).
    rw ht hT hpp in fld. rw hT hpp.
    assert (hia : inst_agree p'.(puinst) p'.(puinst) w v).
    { have hc := vagree_closedu_instance p'.(puinst) p.(puinst) v hpuc.
      split; [intros s; reflexivity|]. intros i. exact (proj2 hc i). }
    have ok := fstS (sndS (ge_ok _ _ env)).
    assert (same : inst_agree p.(puinst) p.(puinst) w v).
    { unfold w. rw hpu0. split; [reflexivity|intros [|i]; reflexivity]. }
    refine (transpS (fun X => nth (#|cd.(cstr_args)| - S j) bs ∅ ∈
      g.(g_ind) ci'.(ci_ind) p'.(puinst) v [X]) (ok ci.(ci_ind) _ _ _ _ [] same) _).
    exact (transpS (fun z => nth (#|cd.(cstr_args)| - S j) bs ∅ ∈ z)
      (ok ci'.(ci_ind) _ _ _ _ [g.(g_ind) ci.(ci_ind) p.(puinst) w []] hia) fld). }
  assert (hxT : forall e, fnodes g v γ [d] (fun _ => 1) (0, e) -> pfst e ∈ interp g v γ T).
  { intros e hDe. destruct (fnodes_inv _ _ _ _ _ _ hDe) as [_ [he]].
    unfold fdty in he. cbn [fst snd nth_error] in he. rw hty in he.
    destruct (in_dsetn_prod g v 0 na sT sP T P γ e hsP) as [h1 _].
    destruct (h1 he) as [a [ha [e' [_ heq]]]].
    exact (transpS (fun z => z ∈ _) (sym (trans (fequal pfst heq) (pfst_pair _ _))) ha). }
  assert (hnode : forall x, x ∈ interp g v γ T ->
     exS nat (fun k => exS (list ZFSet) (fun bs => x ≡ ctor_val idecl k bs ∧
       match nth_error idecl.(ind_ctors) k with Some _ => TrueS | None => FalseS end))).
  { intros x hx. destruct (node _ hx) as [k [bs [ex hf]]].
    exists k, bs. split; [exact ex|]. unfold ctor_fits in hf.
    destruct (nth_error (ind_ctors idecl) k); [constructor|destruct hf]. }
  specialize (hbrs _ _ hlk hidecl).
  pose (D := fnodes g v γ [d] (fun _ => 1)).
  pose (Bs := fconcl g v γ [d] (fun _ => 1)).
  pose (H := fun t r => Hout g v γ d ci p brs t r).
  have agree := Hout_agree_all_leaves (Σ, φ) g (fun Δ t T => @typing cf gc (Σ, φ) Δ t T) Γ v m γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q _ mdecl idecl ci'.(ci_ind) p'.(puinst)
               hd hty hbd hcod hp hv hΓ hlu hlk eq_refl hidecl hnp hlets hbrs hL1 hlen hfld hnode.
  assert (hD1 : forall n e, D (S n, e) -> FalseS).
  { intros n e hDe. unfold D, fnodes in hDe. cbn in hDe. destruct hDe. }
  have step := Hout_step_leaves (Σ, φ) g (fun Δ t T => @typing cf gc (Σ, φ) Δ t T)
    Γ v m γ d na sT sP T P na' s1 s2 A B ci p brs sQ Q _ mdecl idecl ci'.(ci_ind) p'.(puinst)
    hd hty hbd hcod hp hv hΓ hlu hlk eq_refl hidecl hnp hlets hbrs hL1 hlen hfld.
  assert (cover : nested_le D (nested_lfp (NF.determined D Bs H))).
  { intros [[|n] e] he; [|destruct (hD1 n e he)].
    refine (ind (fun x => x ∈ interp g v γ T -> forall e, D (0,e) -> pfst e ≡ x ->
       nested_lfp (NF.determined D Bs H) (0,e)) _ (pfst e) (hxT _ he) e he (eqS_refl _)).
    intros x ih hx e' he' sel.
    destruct (node _ hx) as [k [bs [ex hf]]]. unfold ctor_fits in hf.
    destruct (nth_error idecl.(ind_ctors) k) as [cd|] eqn:hk; [|destruct hf].
    have mem := transpS (fun a => a ∈ interp g v γ T) ex hx.
    apply (nested_lfp_closed _ (NF.determined_mono D Bs H)).
    refine (step _ x k cd bs hk ex _ e' he' sel).
    intros j dd hj ht. rw -hT in ht.
    destruct (fstS (lf_shape _ _ _ m _ _ _ (interp g v γ T) _ hls0 hml hsize
      (hfld _ _ _ _ _ hk mem hj ht))) as [l [el al]].
    exists l. split; [exact el|].
    refine (all_in_impl _ _ l _ (all_in_components _ (fun a => Fold.component a (spine l))
      _ al (Fold.component_spine _ l (fun a ha => ha)))).
    intros a [ha sub]. split; [now rw hT in ha|]. refine (ih a _ ha).
    refine (Fold.component_trans _ _ _ (transpS (Fold.component a) (sym el) sub) _).
    refine (transpS (Fold.component _) (sym ex) _). unfold ctor_val. rw hnp.
    refine (Fold.component_trans _ _ _ (Fold.component_enc bs _ _) (Fold.component_right _ _)).
    rw (hlen _ _ _ hk mem). apply nth_error_Some_length in hj. lia. }
  intros K finish. refine (finish na' s1 s2 A B ci p brs H hbd _ hpr _ cover agree).
  - rw hty. cbn. now rw hsP.
  - intros [ [|n] e] ht goal next; [|destruct (hD1 n e ht)].
    destruct (hnode _ (hxT e ht)) as [k [bs [hx hvk]]].
    destruct (nth_error (ind_ctors idecl) k) as [cd|] eqn:hk; [|destruct hvk].
    destruct (hbrs _ _ hk) as [br hb].
    apply nth_error_Some_length in hb.
    exact (next k hb (ctor_val_guard _ _ _ _ hnp hx)).
Qed.

(** A successful check and the original obligation judgments suffice
    for coverage, even when the kernel typed a different body. *)
Lemma nested_obligation_steps_with {cf : checker_flags} {base : GuardChecker} {gc : GuardChecker}
    (Σ : global_env) φ {g : genv}
    (solve : forall Γ d na sT sP T P na' s1 s2 A B ci p brs lst pu'
  (hn : nested_listb Σ [d] = true)
  (hp : forall ob, In ob (nested_obligations [d]) ->
    on_obligation (Prop_local_conj (fun Δ t T => @typing cf gc (Σ, φ) Δ t T)
      (PtyX (Σ, φ) g)) Γ ob)
  (hty : d.(dtype) = tProd na sT sP T P)
  (hbd : d.(BasicAst.dbody) = tLambda na' s1 s2 A B (tCase ci p (tRel 0) brs))
  (hpu0 : p.(puinst) = [])
  (hbrs : forall mdecl idecl, lookup_env Σ ci.(ci_ind).(inductive_mind) = Some (InductiveDecl mdecl) ->
     nth_error mdecl.(ind_bodies) ci.(ci_ind).(inductive_ind) = Some idecl ->
     forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl -> exists br, nth_error brs k = Some br)
  (hL1 : forall br k (d' : def sort term) j na sL sQ L Q, nth_error brs k = Some br ->
     In (tFix [d'] 0, j) (leaves br.(bbody)) -> d'.(dtype) = tProd na sL sQ L Q -> L = tInd lst pu' [T])
  (hpp : p.(pparams) = [])
  (hpuc : closedu_instance 0 pu'),
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) -> sat_ctx g v γ Γ ->
    list_steps g v γ d)) Γ d
    (hn : nested_listb Σ [d] = true) (hp : forall ob, In ob (nested_obligations [d]) ->
    on_obligation (Prop_local_conj (fun Δ t T => @typing cf gc (Σ, φ) Δ t T)
      (PtyX (Σ, φ) g)) Γ ob) :
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx g v γ Γ ->
    list_steps g v γ d).
Proof.
  destruct (nested_listb_shape Σ [d] hn)
    as (d' & na & sT & sP & T & P & na' & s1 & s2 & A & B & ci & p & brs & eq & hd & hty & hbd).
  injection eq as <-.
  have hs : outer_sideb Σ d = true by (have h0 := hn; move/andP: h0 => [_ h0]; exact h0).
  destruct (outer_sideb_inv Σ d na' s1 s2 A B ci p brs hs hbd) as (hpu0 & hpp & hcc & L0 & Ls & hld & hLs & hcl).
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hty hbd)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & sQ & Q & hcod & _).
  destruct (outer_first_leaf Σ d na sT sP T P na' s1 s2 A B ci p brs sQ Q hd hty hbd hcod)
    as (k0 & br0 & d0 & j0 & na1 & sL & ci' & p' & bn & bc & na3 & s3 & s4 & A' & B' & args & dcl0 & hbk0 & hin0 & hty0 & _).
  have hall : forall x, In x (leaf_doms brs) -> x = L0.
  { rw hld. intros x [<-|hx]; [reflexivity|exact (hLs x hx)]. }
  have hL0 : L0 = tInd ci'.(ci_ind) p'.(puinst) [T].
  { rw -(hall _ (leaf_doms_in brs k0 br0 _ hbk0 hin0)). cbn [fst fix_dom]. rw hty0. reflexivity. }
  refine (solve Γ d na sT sP T P na' s1 s2 A B ci p brs
    ci'.(ci_ind) p'.(puinst) hn hp hty hbd hpu0 _ _ _ _).
  - intros mdecl idecl hl hi k cdecl hk.
    have hn' := ctors_countb_inv Σ ci.(ci_ind) #|brs| mdecl idecl hcc hl hi.
    destruct (nth_error brs k) as [br|] eqn:e; [exists br; reflexivity|].
    apply nth_error_None in e.
    have hk' : k < #|ind_ctors idecl| by (apply nth_error_Some; rw hk; discriminate).
    lia.
  - intros br k d' j na2 sL2 sQ2 L Q2 hk hin hty'.
    rw -hL0 -(hall _ (leaf_doms_in brs k br _ hk hin)). cbn [fst fix_dom]. rw hty'. reflexivity.
  - exact hpp.
  - rw hL0 in hcl. exact hcl.
Qed.

Lemma nested_obligation_steps {cf : checker_flags} {base : GuardChecker} {gc : GuardChecker}
    (Σ : global_env) φ (hm : env_model (gc:=base) Σ) (hpb : params_below Σ)
    (hbm : nested_blocks_mono Σ) (hu : on_global_univs Σ.(universes)) Γ d
    (hn : nested_listb Σ [d] = true) (hp : forall ob, In ob (nested_obligations [d]) ->
    on_obligation (Prop_local_conj (fun Δ t T => @typing cf gc (Σ, φ) Δ t T)
      (PtyX (Σ, φ) (genv_of Σ.(declarations)))) Γ ob) :
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
    list_steps (genv_of Σ.(declarations)) v γ d).
Proof.
  refine (nested_obligation_steps_with Σ φ _ Γ d hn hp).
  intros Δ f na sT sP T P na' s1 s2 A B ci p brs lst pu' ok obs ty bd pu branches leaves pp closed.
  refine (nested_list_steps_nil Σ φ hm hpb hu hbm Δ f na sT sP T P na' s1 s2 A B ci p brs
    lst pu' ok obs ty bd pu branches leaves _ closed).
  intros. rw pp. reflexivity.
Qed.

Lemma nested_evidence_solution {cf : checker_flags} {base : GuardChecker} {gc : GuardChecker}
    (Σ : global_env) φ (hm : env_model (gc:=base) Σ) (hpb : params_below Σ)
    (hbm : nested_blocks_mono Σ) (hu : on_global_univs Σ.(universes)) Γ d
    (hn : nested_listb Σ [d] = true) (hp : @nested_evidence cf gc Σ φ Γ d) :
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|[d]| (fix_tys (genv_of Σ.(declarations)) v γ [d])
      (fix_bods (genv_of Σ.(declarations)) v γ [d])))).
Proof.
  destruct (nested_obligation_steps Σ φ hm hpb hbm hu Γ d hn (ne_obligations hp)) as [steps].
  constructor. intros v γ hv hγ. exact (list_steps_solution _ _ _ _ (steps v γ hv hγ)
    (ne_head hp v γ hv hγ) (ne_dom hp v γ hv hγ) (ne_body hp v γ hv hγ)).
Qed.

Theorem nested_list_semantics_holds {cf : checker_flags} {gc : GuardChecker} : nested_list_semantics.
Proof.
  intros Σ φ hm hpb hbm hu Γ mf hn hp.
  destruct mf as [|d [|]]; try discriminate.
  exact (nested_evidence_solution Σ φ hm hpb hbm hu Γ d hn
    {| ne_obligations := nested_prems_obs Σ φ Γ [d] hn hp;
       ne_head := nested_prems_headok Σ φ Γ d hp;
       ne_body := nested_prems_bodies Σ φ Γ d hp;
       ne_dom := fun v γ hv hγ => typed_fix_dom_ok (gc:=list_nested_guard) (Σ, φ) _ Γ [d] (fun d => le_n _)
         hp.2.2.2.2.2.2 v γ hv hγ |}).
Qed.

(** * Run 308: the guard theorems without the premise [nested_list_semantics]
    (discharged by [nested_list_semantics_holds]); moved here from run 292. *)

Section StructuralExtension.
Import NestedStructural ClosedBlock.

Lemma nested_signature g v γ t :
  interp g v γ (RecursionSyntax.strip_up t) ≡ interp g v γ t.
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma nested_signature_head g v γ t :
  headok g v γ t -> headok g v γ (RecursionSyntax.strip_up t).
Proof. induction t; try (intros h; exact h). exact IHt. Qed.

Lemma nested_signature_at g v γ d k :
  interp g v γ (fdty [canonical_def d] k) ≡ interp g v γ (fdty [d] k).
Proof.
  destruct k as [|[|]]; try reflexivity.
  cbn [fdty nth_error canonical_def dtype]. rw RecursionSyntax.strip_up_s_fst.
  apply nested_signature.
Qed.

Lemma dom_ok_canonical g v γ d : dom_ok g v γ [d] -> dom_ok g v γ [canonical_def d].
Proof.
  intros h l hl mem k m inner hk hstrip hrel.
  destruct k as [|k]; [|cbn in hk; lia].
  cbn [fdty fdbody nth_error canonical_def dtype dbody] in hstrip, hrel |- *.
  rw RecursionSyntax.strip_up_s_fst in hrel. rw RecursionSyntax.strip_up_s_fst.
  have hrel' : FixShape.relprods m d.(dtype) = true.
  { destruct m; [reflexivity|]. cbn [FixShape.relprods RecursionSyntax.relprods] in hrel |- *.
    now rw strip_up_idem in hrel. }
  have r := h l hl (fun j hj => transpS (fun X => _ ∈ X) (nested_signature_at _ _ _ d j) (mem j hj))
    0 m inner hk hstrip hrel'.
  cbn [fdty fdbody nth_error] in r. cbn [length] in r |- *.
  destruct m; [exact ttS|]. cbn [dom_sem] in r |- *. now rw strip_up_idem.
Qed.

Lemma nested_structural_evidence {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) φ Γ d
    (hp : @fix_prems cf gc (Σ, φ) (genv_of Σ.(declarations)) Γ [d])
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc (Σ, φ) d)
    (eq : @guard_obligations gc (Σ, φ) [d] = nested_obligations [canonical_def d]) :
  @nested_evidence cf gc Σ φ Γ (canonical_def d).
Proof.
  constructor.
  - intros ob hin. destruct hp as (_ & _ & _ & _ & _ & obs).
    rw -eq in hin. exact (All_In_ob _ _ obs.1 ob hin).
  - intros v γ hv hγ. cbn [canonical_def dtype]. rw RecursionSyntax.strip_up_s_fst.
    apply nested_signature_head. exact (nested_prems_headok Σ φ Γ d hp v γ hv hγ).
  - intros v γ hv hγ l len mem k hk.
    have old := nested_prems_bodies Σ φ Γ d hp v γ hv hγ.
    have same : fdbody [canonical_def d] k = fdbody [d] k by now destruct k as [|[|]].
    rw same. refine (transpS (fun X => _ ∈ X) (sym (nested_signature_at _ _ _ _ k))
      (old l len _ k hk)).
    intros j hj. exact (transpS (fun X => _ ∈ X) (nested_signature_at _ _ _ _ j) (mem j hj)).
  - intros v γ hv hγ. apply dom_ok_canonical.
    exact (typed_fix_dom_ok (Σ, φ) _ Γ [d] hdepth hp.2.2.2.2.2.2 v γ hv hγ).
Qed.

Lemma nested_structural_solution_for {cf : checker_flags} {base : GuardChecker} {gc : GuardChecker}
    (Σ : global_env) φ (hm : env_model (gc:=base) Σ) (hpb : params_below Σ)
    (hbm : nested_blocks_mono Σ) (hu : on_global_univs Σ.(universes))
    (nd : NoDup (map fst Σ.(declarations))) Γ mf
    (hp : @fix_prems cf gc (Σ, φ) (genv_of Σ.(declarations)) Γ mf)
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc (Σ, φ) d)
    (steps : @guard_obligations gc (Σ, φ) mf = obligations Σ mf) :
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys (genv_of Σ.(declarations)) v γ mf)
      (fix_bods (genv_of Σ.(declarations)) v γ mf)))).
Proof.
  destruct (FixShape.skeleton_accepted Σ mf) eqn:route.
  - refine (@structural_solution cf base ModelNoInductives.no_positivity ModelNoInductives.no_positivity_stable Σ φ
      (mk_global_env Σ.(universes) [] Retroknowledge.empty) hm
      (wf_univs (cf:=cf) (gc:=base) (pc:=ModelNoInductives.no_positivity) _ _ hu)
      eq_refl gc Γ mf hdepth _).
    destruct hp as (ctx & gd & ty & bd & wff & obs & dobs).
    refine (ctx, (gd, (ty, (bd, (wff, (_, dobs)))))).
    rw steps in obs. unfold obligations in obs. now rw route in obs.
  - destruct (annotated Σ mf) as [obs|] eqn:a.
    2: { destruct hp as (_ & _ & _ & _ & _ & bad & _).
         rw steps in bad. unfold obligations in bad.
         rw route a in bad. inversion bad as [|? ? [[ill _] _]].
         exact (False_rect _ (typing_annotation_mismatch ill)). }
    destruct (NestedLookup.annotated_sound _ _ _ nd a) as [ok eq].
    destruct mf as [|d [|]]; try discriminate.
    have ev := nested_structural_evidence Σ φ Γ d hp hdepth
      (ltac:(rw steps; unfold obligations; now rw route a eq)).
    destruct (nested_evidence_solution Σ φ hm hpb hbm hu Γ (canonical_def d) ok ev) as [sol].
    constructor. intros v γ hv hγ.
    destruct (sol v γ hv hγ) as [l [hl uniq]]. exists l.
    assert (et : fix_tys (genv_of Σ.(declarations)) v γ [canonical_def d] ≡
              fix_tys (genv_of Σ.(declarations)) v γ [d]).
    { cbn [fix_tys map]. apply (fequal (fun x => [x])). exact (nested_signature_at _ _ _ d 0). }
    split.
    + exact (fix_sol_ext _ _ _ _ _ _ et (fun k vals => ltac:(reflexivity)) hl).
    + intros l' hl'. apply uniq. exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => ltac:(reflexivity)) hl').
Qed.
Theorem nested_structural_solutions {cf : checker_flags} {gc : GuardChecker} : guard_solutions_at checker.
Proof.
  intros Σ φ hm hpb hbm hu nd Γ mf hp.
  exact (nested_structural_solution_for Σ φ hm hpb hbm hu nd Γ mf hp (fun d => le_n _) eq_refl).
Qed.
End StructuralExtension.

(** The guard facts of [list_nested_guard]: structural off the nested class. *)
Theorem list_nested_solutions {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gsh : GuardShape} :
  guard_solutions_at list_nested_guard.
Proof.
  intros Σ φ hm hpb hbm hu _ Γ mfix hp.
  destruct (nested_listb Σ mfix) eqn:e; [exact (nested_list_semantics_holds Σ φ hm hpb hbm hu Γ mfix e hp)|].
  refine (structural_solution Σ φ (mk_global_env Σ.(universes) [] Retroknowledge.empty) hm
    (wf_univs (cf:=cf) (gc:=gc) (pc:=pc) _ _ hu) eq_refl list_nested_guard Γ mfix (fun d => le_n _) _).
  destruct hp as (ctx & gd & ty & bd & wff & obs & dobs).
  refine (ctx, (gd, (ty, (bd, (wff, (_, dobs)))))).
  rw (list_nested_obligations (Σ, φ) mfix e) in obs. exact obs.
Qed.

(** [env_model_wf_nestedc_guard] at [list_nested_guard]. *)
Theorem env_model_list_nested {cf : checker_flags} {base : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gsh : GuardShape} {psh : PositivityShape}
    (P : global_declarations -> term -> Prop) univs retro top bottom :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro bottom ->
  nested_env_okcb (snd univs) bottom ->
  axioms_ok P bottom ->
  Forall is_definition top ->
  on_global_decls (lift_typing (@typing cf list_nested_guard)) univs retro (top ++ bottom) ->
  env_model (mk_global_env univs (top ++ bottom) retro).
Proof.
  intros hretro hval hu hbot hn hax hdef htop.
  exact (@env_model_wf_nestedc_guard list_nested_guard cf base pc pst gsh psh P univs retro top bottom
    hretro hval hu hbot hn hax hdef htop list_nested_rejects_cofix (fun _ d => le_n _)
    (@list_nested_solutions cf base pc pst gsh)).
Qed.

(** The parameters of the blocks of such an environment are closed below them. *)
Lemma direct_params_below {cf : checker_flags} (Σ : global_env_ext) top bottom :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  Σ.1.(declarations) = top ++ bottom ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker
    (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  axiom_free (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  direct_okb (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) = true ->
  Forall is_definition top ->
  params_below Σ.1.
Proof.
  destruct Σ as [[univs decls retro] φ]; cbn. intros hretro -> [[hu] hbot] haf hok hdef.
  have hn := hok. rw direct_okb_spec in hn.
  apply (params_below_defs univs retro top bottom hdef).
  refine (params_below_nestedc (base:=structural_guard_checker) (fun _ _ => False) univs retro bottom
    hretro _ hu hbot hn (axiom_free_axioms_ok _ _ haf)).
  intros ????? _ [].
Qed.

Lemma direct_blocks_mono {cf : checker_flags} (Σ : global_env_ext) top bottom :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  Σ.1.(declarations) = top ++ bottom ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker
    (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  axiom_free (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  direct_okb (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) = true ->
  Forall is_definition top ->
  nested_blocks_mono Σ.1.
Proof.
  destruct Σ as [[univs decls retro] φ]; cbn. intros hretro -> [[hu] hbot] haf hok hdef.
  have hn := hok. rw direct_okb_spec in hn.
  apply (nested_blocks_mono_defs univs retro top bottom hdef).
  apply (nested_blocks_mono_of_shape univs retro bottom (shape_env_autoc univs retro bottom
    (SupportedTyped.on_decls_supported _ _ _ hbot) (Fresh.cont_okbA_typed _ _ _ _ _ hu hbot (Fresh.valtC_wfm _)) hn)).
  refine (env_model_wf_nestedc_suffixes (base:=structural_guard_checker) (fun _ _ => False) univs retro bottom
    hretro _ hu hbot hn (axiom_free_axioms_ok _ _ haf)).
  intros ????? _ [].
Qed.

Section DirectGuard.
Context {cf : checker_flags} (other : GuardChecker)
  (reject : forall Σ Γ defs, @cofix_guard other Σ Γ defs -> False)
  (depth : forall (Σ : global_env_ext) d, PCUICGuardDepth.def_depth d <= @guard_depth other Σ d)
  (solve : guard_solutions_at (base:=structural_guard_checker) other).

(** The model of a checked environment: inductive blocks and axioms in
    [bottom], checked by the direct route under the structural guard;
    definitions in [top], typed under [other]. *)
Theorem direct_model_for (Σ : global_env_ext) top bottom :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  Σ.1.(declarations) = top ++ bottom ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker
    (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  axiom_free (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  direct_okb (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) = true ->
  Forall is_definition top ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf other Σ ->
  env_model (gc:=structural_guard_checker) Σ.1.
Proof.
  destruct Σ as [[univs decls retro] φ]; cbn. intros hretro -> [[hu] hbot] haf hok hdef [[_ htop] _].
  have hn := hok. rw direct_okb_spec in hn.
  refine (env_model_wf_nestedc_guard other (base:=structural_guard_checker) (fun _ _ => False) univs retro top bottom
     hretro _ hu hbot hn (axiom_free_axioms_ok _ _ haf) hdef htop reject depth solve).
  intros ????? _ [].
Qed.

Theorem direct_consistency_for (Σ : global_env_ext) top bottom na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  Σ.1.(declarations) = top ++ bottom ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker
    (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  axiom_free (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  direct_okb (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) = true ->
  Forall is_definition top ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf other Σ ->
  Sort.is_propositional s = true ->
  @typing cf other Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hdecls hbot haf hok hdef hwfe hs ht.
  pose proof (direct_model_for Σ top bottom  hretro hdecls hbot haf hok hdef hwfe) as hm.
  pose proof (direct_params_below Σ top bottom hretro hdecls hbot haf hok hdef) as hpb.
  pose proof (direct_blocks_mono Σ top bottom hretro hdecls hbot haf hok hdef) as hbm.
  destruct Σ as [Σ1 φ]. destruct hwfe as [[hu decls] hud]. destruct hu as [hu]. cbn in *.
  destruct (@sound_in_guard cf structural_guard_checker _ _ Σ1 φ
    (mk_global_env Σ1.(universes) [] Retroknowledge.empty) hm
    (wf_univs (cf:=cf) (gc:=structural_guard_checker) (pc:=@pcuic_positivity_criterion cf structural_guard_checker) _ _ hu)
    eq_refl other (reject _)
    (solve Σ1 φ hm hpb hbm hu (NoDup_on_global_decls _ _ _ _ decls))) as [_ snd].
  destruct (snd [] _ _ ht) as [[_ [hsem']] _].
  destruct hud as [[_ [_ [v hv]]]].
  pose proof (hsem' v (fun _ => ∅) hv ttS) as h. cbn in h. rw hs in h.
  assert (hempty : ∅ ∈ interp_sort v s).
  { rw interp_sort_prop; [exact hs|]. apply empty_in_power. }
  pose proof (propPi_app _ _ _ ∅ h hempty) as hcontra. cbn in hcontra.
  destruct (ZFinempty _ hcontra).
Qed.

Theorem direct_empty_for (Σ : global_env_ext) top bottom ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  Σ.1.(declarations) = top ++ bottom ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker
    (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  axiom_free (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  direct_okb (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) = true ->
  Forall is_definition top ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf other Σ ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf other Σ [] t (tInd ind u args) -> False.
Proof.
  intros hretro hdecls hbot haf hok hdef hwfe hd hc ht.
  pose proof (direct_model_for Σ top bottom  hretro hdecls hbot haf hok hdef hwfe) as hm.
  pose proof (direct_params_below Σ top bottom hretro hdecls hbot haf hok hdef) as hpb.
  pose proof (direct_blocks_mono Σ top bottom hretro hdecls hbot haf hok hdef) as hbm.
  destruct Σ as [Σ1 φ]. destruct hwfe as [[hu decls] hud]. destruct hu as [hu]. cbn in *.
  destruct (@sound_in_guard cf structural_guard_checker _ _ Σ1 φ
    (mk_global_env Σ1.(universes) [] Retroknowledge.empty) hm
    (wf_univs (cf:=cf) (gc:=structural_guard_checker) (pc:=@pcuic_positivity_criterion cf structural_guard_checker) _ _ hu)
    eq_refl other (reject _)
    (solve Σ1 φ hm hpb hbm hu (NoDup_on_global_decls _ _ _ _ decls))) as [_ snd].
  destruct (snd [] _ _ ht) as [[_ [hsem']] _].
  destruct hud as [[_ [_ [v hv]]]].
  enough (hF : FalseS) by destruct hF.
  pose proof (hsem' v (fun _ => ∅) hv ttS) as h. cbn in h.
  destruct (em_noctors _ hm ind mdecl idecl u v _ _ hd hc h) as [hF]. exact hF.
Qed.

End DirectGuard.

Definition direct_model_guard {cf : checker_flags} :=
  @direct_model_for cf list_nested_guard list_nested_rejects_cofix (fun _ d => le_n _)
    (@list_nested_solutions cf structural_guard_checker _ _ _).
Definition direct_consistency_guard_gen {cf : checker_flags} :=
  @direct_consistency_for cf list_nested_guard list_nested_rejects_cofix (fun _ d => le_n _)
    (@list_nested_solutions cf structural_guard_checker _ _ _).
Definition direct_empty_inductive_guard {cf : checker_flags} :=
  @direct_empty_for cf list_nested_guard list_nested_rejects_cofix (fun _ d => le_n _)
    (@list_nested_solutions cf structural_guard_checker _ _ _).

Definition nested_structural_model {cf : checker_flags} :=
  @direct_model_for cf NestedStructural.checker (fun _ _ _ h => h) (fun _ d => le_n _) nested_structural_solutions.
Definition nested_structural_consistency {cf : checker_flags} :=
  @direct_consistency_for cf NestedStructural.checker (fun _ _ _ h => h) (fun _ d => le_n _) nested_structural_solutions.
Definition nested_structural_empty {cf : checker_flags} :=
  @direct_empty_for cf NestedStructural.checker (fun _ _ _ h => h) (fun _ d => le_n _) nested_structural_solutions.

End NestedListGuardDirectCore.

(** The public statements, in any model [Z] of [IZFU]. *)
Module NestedListGuardDirect (Z : IZFU).
Module ZC := NoChoice Z.
Module Import N := NestedListGuardDirectCore Z ZC.

Definition direct_sprop_consistency_guard Σ top bottom na t hretro hdecls hbot haf hok hdef hwf ht :=
  @direct_consistency_guard_gen sprop_checker_flags Σ top bottom na sSProp t hretro hdecls hbot haf hok hdef hwf eq_refl ht.
Definition direct_prop_consistency_guard Σ top bottom na t hretro hdecls hbot haf hok hdef hwf ht :=
  @direct_consistency_guard_gen prop_checker_flags Σ top bottom na sProp t hretro hdecls hbot haf hok hdef hwf eq_refl ht.
Definition direct_empty_inductive_guard {cf : checker_flags} Σ top bottom ind u args t mdecl idecl :=
  @N.direct_empty_inductive_guard cf Σ top bottom ind u args t mdecl idecl.
End NestedListGuardDirect.
