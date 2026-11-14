(* Distributed under the terms of the MIT license. *)
(** The match push of a covariant coercion: typing of the pushed match (TO_REVIEW
    note 179). *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalForms PCUICNormalFormEquality
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable
  PCUICProductChains PCUICIndCommutation PCUICIndMovable PCUICErasedRaise PCUICErasedArgsChain PCUICErasedEntryChain PCUICTowerNormal PCUICFieldRetyping.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedBeta PCUICUnivSubst PCUICLiftSubst.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation.

From MetaRocq.Common Require Import uGraph.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasedFieldRetyping.
From MetaRocq.PCUIC.Conversion Require PCUICAlphaCase.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICNormalComparisonSteps
  PCUICNormalSoundVariance PCUICRenameConv.
From MetaRocq.PCUIC Require Import PCUICSigmaCalculus.

From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantPush.
From MetaRocq.PCUIC.Conversion Require PCUICWeakeningConv.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver.

Import Universe.NES.
Import Universes.
Import PCUICUnivSubstitutionConv.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

(** Substitution algebra for pushing a coercion through a branch: the
    coerced scrutinee variable of [case_down_predicate], lifted under a
    branch context and instantiated by the branch's spine, is the coercion
    of the branch's constructor. *)
Lemma subst_push_lift (P U c : term) (τt : list term) q :
  subst0 (c :: τt) (lift q (S #|τt|) (subst [U] 0 (lift 1 1 P))) =
  subst0 (subst0 (c :: τt) (lift q (S #|τt|) U) :: τt) (lift q (S #|τt|) P).
Proof.
  rewrite !subst0_inst !lift_rename !rename_inst !inst_assoc.
  apply inst_ext. intros k. unfold "∘s", ren. cbn [inst].
  destruct k as [|k].
  - reflexivity.
  - change (([U] ⋅n ids) (lift_renaming 1 1 (S k))) with (tRel (S k)). cbn [inst].
    unfold lift_renaming. destruct (S #|τt| <=? S k).
    + rewrite Nat.add_succ_r. reflexivity.
    + reflexivity.
Qed.
Lemma nth_error_rev' {A} (l : list A) i : i < #|l| ->
  nth_error (List.rev l) i = nth_error l (#|l| - S i).
Proof.
  intros h. assert (h' : i < #|List.rev l|) by (rewrite List.length_rev; exact h).
  rewrite (nth_error_rev _ _ h') List.rev_involutive List.length_rev. reflexivity.
Qed.

Lemma rels_subst_rev (c : term) (I : list term) :
  List.map (subst0 (c :: List.rev I)) (List.rev (List.map tRel (seq 1 #|I|))) = I.
Proof.
  apply List.nth_error_ext. intros n.
  destruct (Nat.ltb_spec n #|I|) as [h|h].
  - assert (h1 : n < #|List.map tRel (seq 1 #|I|)|) by (rewrite length_map length_seq; lia).
    rewrite nth_error_map (nth_error_rev' _ _ h1) length_map length_seq nth_error_map.
    assert (h2 : (#|I| - S n) < #|seq 1 #|I| |) by (rewrite length_seq; lia).
    rewrite (nth_error_nth' _ 0 h2). rewrite seq_nth; [lia|]. cbn.
    replace (1 + (#|I| - S n))%nat with (S (#|I| - S n)) by lia.
    assert (h3 : (#|I| - S n) < #|I|) by lia.
    rewrite Nat.sub_0_r. cbn [nth_error]. rewrite (nth_error_rev' _ _ h3).
    replace (#|I| - S (#|I| - S n))%nat with n by lia.
    destruct (nth_error I n) eqn:e; [|apply nth_error_None in e; lia].
    cbn. now rewrite lift0_id.
  - rewrite nth_error_map.
    assert (e : nth_error (List.rev (List.map tRel (seq 1 #|I|))) n = None)
      by (apply nth_error_None; rewrite List.length_rev length_map length_seq; lia).
    rewrite e. cbn.
    symmetry. apply nth_error_None. lia.
Qed.
Lemma subst_coercion_var i u u' (pars I : list term) c q :
  subst0 (c :: List.rev I) (lift q (S #|I|) (tUpI i u u'
    (List.map (lift0 (S #|I|)) pars ++ List.rev (List.map tRel (seq 1 #|I|))) (tRel 0)))
  = tUpI i u u' (List.map (lift0 q) pars ++ I) c.
Proof.
  cbn [lift subst]. rewrite !List.map_app !List.map_map. f_equal; [f_equal|].
  - apply List.map_ext. intros x.
    rewrite !subst0_inst !lift_rename !rename_inst !inst_assoc.
    apply inst_ext. intros k. unfold "∘s", ren. cbn [inst].
    unfold lift_renaming. cbn [Nat.leb]. cbn [Nat.add].
    replace (#|I| <=? #|I| + k) with true by (symmetry; apply Nat.leb_le; lia).
    rewrite subst_consn_ge; [cbn; rewrite List.length_rev; lia|].
    cbn. rewrite List.length_rev. unfold ids. f_equal. lia.
  - transitivity (List.map (subst0 (c :: List.rev I)) (List.rev (List.map tRel (seq 1 #|I|)))); [|exact (rels_subst_rev c I)].
    apply List.map_ext_in. intros x hx.
    apply List.in_rev, List.in_map_iff in hx. destruct hx as [j [<- hj]].
    apply in_seq in hj. cbn [lift].
    replace (S #|I| <=? j) with false by (symmetry; apply Nat.leb_gt; lia). reflexivity.
  - simpl. apply lift0_id.
Qed.
Section DSide.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ).

Definition pred_reindex (p : predicate term) (J : list term) : predicate term :=
  {| pparams := p.(pparams); pindices := J; puinst := p.(puinst);
     pcontext := p.(pcontext); psort := p.(psort); preturn := p.(preturn) |}.

Lemma side_reindex {Γ ci p ps md id indices J} :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p) ->
  ctx_inst (typing Σ) Γ (p.(pparams) ++ J) (List.rev (ind_telescope md id p.(puinst))) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci (pred_reindex p J) ps md id J
    (case_predicate_context ci.(ci_ind) md id (pred_reindex p J)).
Proof.
  intros [a b c0 d e f g h i j k l] hJ. constructor; try assumption; reflexivity.
Qed.

Lemma case_type_lift_beta {Γ Δ ci pd ps md id I c} :
  declared_inductive Σ ci.(ci_ind) md id ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci pd ps md id pd.(pindices)
    (case_predicate_context ci.(ci_ind) md id pd) ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) md id pd |- pd.(preturn) : tSort ps ->
  wf_local Σ (Γ ,,, Δ) ->
  #|pd.(pcontext)| = S #|I| ->
  Σ ;;; Γ ,,, Δ |- c : tInd ci.(ci_ind) pd.(puinst) (List.map (lift0 #|Δ|) pd.(pparams) ++ I) ->
  convSpec0 typing Σ (Γ ,,, Δ)
    (mkApps (lift0 #|Δ| (case_motive (case_predicate_context ci.(ci_ind) md id pd) pd))
       (app_spine (lift_context #|Δ| 0 (case_predicate_context ci.(ci_ind) md id pd))
          (Sort.super ps) (tSort ps) (I ++ [c])))
    (subst0 (c :: List.rev I) (lift #|Δ| #|pd.(pcontext)| pd.(preturn))) (tSort ps).
Proof.
  intros hd hs hret wfΔ hlI hc.
  pose proof hs as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps].
  set (f := lift_renaming #|Δ| 0).
  set (p1 := pred_reindex (rename_predicate f pd) I).
  assert (eP1 : case_predicate_context ci.(ci_ind) md id p1
                = lift_context #|Δ| 0 (case_predicate_context ci.(ci_ind) md id pd)).
  { rewrite -PCUICWeakeningConv.rename_context_lift_context. symmetry.
    exact (PCUICRenameTyp.rename_case_predicate_context (wfΣ := wfΣ) hd wpred). }
  assert (epar : pparams p1 = List.map (lift0 #|Δ|) pd.(pparams)).
  { cbn. apply List.map_ext. intros x. now rewrite lift_rename. }
  assert (hlP : #|case_predicate_context ci.(ci_ind) md id pd| = #|pd.(pcontext)|)
    by exact (case_predicate_context_length (ci := ci) wpred).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sc tc].
  destruct (PCUICAlphaAdmissible.inversion_tInd tc) as (md1 & id1 & _ & hd1 & _ & hJ).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  assert (wf1 : wf_local Σ (Γ ,,, Δ ,,, case_predicate_context ci.(ci_ind) md id p1)).
  { rewrite eP1. exact (weakening_wf_local (wfΣ := wfΣ) wfP wfΔ). }
  assert (hs1 : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ (Γ ,,, Δ) ci p1 ps md id I
                  (case_predicate_context ci.(ci_ind) md id p1)).
  { constructor; try assumption; try reflexivity.
    - exact (PCUICRenameConv.rename_wf_predicate _ _ _ _ wpred).
    - rewrite epar. exact hJ. }
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := case_predicate_context ci.(ci_ind) md id pd)
    (Γ'' := Δ) wfΔ hret) as tw.
  rewrite hlP -eP1 in tw. cbn [lift] in tw.
  assert (er : preturn p1 = lift #|Δ| #|pd.(pcontext)| pd.(preturn)).
  { cbn. rewrite lift_rename. apply rename_ext. intros k. subst f.
    rewrite shiftn_lift_renaming Nat.add_0_r. reflexivity. }
  rewrite -er in tw.
  rewrite -epar in hc.
  assert (hi : ctx_inst (typing Σ) (Γ ,,, Δ) (I ++ [c]) (List.rev (case_predicate_context ci.(ci_ind) md id p1))).
  { refine (predicate_ctx_inst (ci := ci) (p := p1) (c := c) (indices := I)
      wfΔ hd (PCUICRenameConv.rename_wf_predicate _ _ _ _ wpred) cup wf1 hpc _ hc). rewrite epar. exact hJ. }
  assert (hτ : context_subst (case_predicate_context ci.(ci_ind) md id p1) (I ++ [c]) (c :: List.rev I)).
  { pose proof (ctx_inst_length hi) as hn. rewrite context_assumptions_rev in hn.
    assert (hlD : #|case_predicate_context ci.(ci_ind) md id p1| = #|I ++ [c]|).
    { rewrite eP1 lift_context_length hlP hlI length_app. cbn. lia. }
    assert (ha : assumption_context (case_predicate_context ci.(ci_ind) md id p1)).
    { apply no_let_assumption_context. rewrite -hn -hlD. reflexivity. }
    pose proof (context_subst_assumption_context _ _ ha hlD) as c1.
    rewrite List.rev_app_distr in c1. exact c1. }
  pose proof (case_type_beta (wfΣ := wfΣ) (Γ := Γ ,,, Δ) (ci := ci) (p := p1) (c := c) (indices := I)
    (ps := ps) hd tw hs1 hc hτ) as hb.
  rewrite er in hb.
  assert (em : lift0 #|Δ| (case_motive (case_predicate_context ci.(ci_ind) md id pd) pd)
               = case_motive (case_predicate_context ci.(ci_ind) md id p1) p1).
  { rewrite lift_rename. exact (PCUICRenameTyp.rename_case_motive (wfΣ := wfΣ) f hd wpred). }
  unfold case_type in hb. rewrite -em eP1 in hb.
  assert (eps : psort p1 = ps) by exact hps.
  rewrite eps in hb. exact hb.
Qed.
End DSide.

Section CasePush.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

(** The target of [type_UpI] for arbitrary arguments: the entries of a
    covariant telescope are checked once (from any typed target), and then
    the walk types the coerced arguments in any context. *)
Lemma ind_up_args_typed {Γ Γ' i mdecl idecl v u u' args0 s0 args} :
  declared_inductive Σ i mdecl idecl -> ind_cov i mdecl idecl = Some v ->
  typing Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' args0)) (tSort s0) ->
  wf_local Σ Γ' ->
  ctx_inst (typing Σ) Γ' args (List.rev (ind_telescope mdecl idecl u)) ->
  typing Σ Γ' (tInd i u' (ind_up_args mdecl idecl u u' args)) (tSort (idecl.(ind_sort)@[u'])) ×
  ind_args_chain Σ Γ' mdecl idecl u u' args (ind_up_args mdecl idecl u u' args).
Proof.
  intros hd hv tB wfΓ hp.
  destruct (PCUICAlphaAdmissible.inversion_tInd tB) as (md1 & id1 & _ & hd1 & cu' & hci).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  set (A := List.rev mdecl.(ind_params)).
  set (B := List.rev idecl.(ind_indices)).
  assert (eT : List.rev (ind_params mdecl ,,, ind_indices idecl) = A ++ B).
  { subst A B. unfold app_context. now rewrite List.rev_app_distr. }
  assert (hnl : context_assumptions (A ++ B) = #|A ++ B|).
  { pose proof (cov_tel_no_let _ _ _ _ hv) as e. rewrite eT in e. rewrite e -eT List.length_rev. reflexivity. }
  unfold ind_up_args in hci |- *. rewrite !rev_ind_telescope -!subst_instance_ctx_app in hci |- *.
  pose proof (up_tel_ent_ok (u := u) (u' := u') (A ++ B) [] [] args0 hnl
    (eq_rect _ (fun T => ctx_inst (typing Σ) Γ _ T) hci _
       (eq_sym (subst_telescope_empty 0 _)))) as hok.
  pose proof (ind_cov_movable_tel hv) as hm. rewrite eT in hm.
  pose proof (conv_boundary_ind_telescope wfΓ hd cu').1 as hwf.
  assert (hwf' : wf_local Σ (Γ' ,,, List.rev (subst_telescope [] 0 (subst_instance u' (A ++ B))))).
  { rewrite subst_telescope_empty -eT PCUICUnivSubst.rev_subst_instance List.rev_involutive. exact hwf. }
  assert (hp' : ctx_inst (typing Σ) Γ' args (subst_telescope [] 0 (subst_instance u (A ++ B)))).
  { rewrite subst_telescope_empty -eT -PCUICUnivSubst.rev_subst_instance. exact hp. }
  destruct (cov_pars_walk wfΣ hNorm hInj (A ++ B) [] [] [] args hm hok hwf' ltac:(constructor) hp') as [hc hch].
  split.
  - apply (type_Ind _ _ _ _ _ mdecl idecl wfΓ hd cu').
    rewrite rev_ind_telescope -subst_instance_ctx_app.
    rewrite subst_telescope_empty in hc. exact hc.
  - unfold ind_args_chain. rewrite eT. exact hch.
Qed.

(** Substituting the coerced variable for the [as] binder, read in the
    predicate context, is substituting it together with the index variables,
    which stay where they are. *)
Lemma subst_rels_lift_id (N : term) (m : nat) (t : term) :
  subst (N :: List.map tRel (seq 1 m)) 0 (lift (S m) (S m) t) = subst [N] 0 (lift 1 1 t).
Proof.
  rewrite !lift_rename !subst_inst !rename_inst !inst_assoc.
  assert (hs : forall a n j, j < n -> nth_error (List.map tRel (seq a n)) j = Some (tRel (a + j))).
  { intros a n; induction n as [|n ih] in a |- *; intros j hj; [lia|].
    destruct j as [|j]; cbn; [now rewrite Nat.add_0_r|].
    rewrite ih; [lia|]. now rewrite Nat.add_succ_r. }
  assert (hl : forall a n j, n <= j -> nth_error (List.map tRel (seq a n)) j = None).
  { intros a n j hj. apply nth_error_None. rewrite length_map length_seq. exact hj. }
  apply inst_ext. intros k. unfold "∘s", ren. cbn [inst]. rewrite !Upn_0.
  unfold lift_renaming, subst_consn, ids.
  destruct k as [|k]; [reflexivity|].
  replace (1 <=? S k) with true by (symmetry; apply Nat.leb_le; lia).
  cbn [List.nth_error List.length].
  destruct (Nat.leb_spec (S m) (S k)) as [h|h].
  - replace (S m + S k)%nat with (S (m + S k)) by lia. cbn [List.nth_error].
    rewrite (hl 1 m (m + S k)%nat); [lia|]. rewrite length_map length_seq.
    cbn. f_equal. lia.
  - cbn [List.nth_error]. rewrite (hs 1 m k); [lia|reflexivity].
Qed.

(** The return type of the pushed match, in its own predicate context.  The
    two facts about that context alone (it is well formed and its [as]
    binder is the node at [u] over the index variables) and the chain from
    the coerced node to the left match's node are premises. *)
Lemma case_down_return_typed {Γ ci p ps u u' args mdecl idecl v s0} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  wf_predicate mdecl idecl p ->
  consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p |- p.(preturn) : tSort ps ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance_cov Σ v u u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' args) : tSort s0 ->
  let pd := case_down_predicate ci mdecl u u' args p in
  let m := #|idecl.(ind_indices)| in
  let Rs := List.rev (List.map tRel (seq 1 m)) in
  let Aargs := List.map (lift0 (S m)) (firstn mdecl.(ind_npars) args) ++ Rs in
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd) ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd |- tRel 0 : tInd ci.(ci_ind) u Aargs ->
  Chain Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd)
    (tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' Aargs))
    (tInd ci.(ci_ind) p.(puinst) (List.map (lift0 (S m)) p.(pparams) ++ Rs)) ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd |- pd.(preturn) : tSort ps.
Proof.
  intros hd hv wpred cup hpc wfP tret cu cu' cmp htgt pd m Rs Aargs wfU hrel ch.
  set (PiU := case_predicate_context ci.(ci_ind) mdecl idecl pd) in *.
  set (PiP := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
  assert (hpl : #|p.(pcontext)| = S m) by (rewrite (All2_length hpc) ind_predicate_context_length; reflexivity).
  assert (hlP : #|PiP| = S m).
  { subst PiP. unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    rewrite map2_length; len; rewrite ?hpl ?ind_predicate_context_length //. }
  assert (hlU : #|PiU| = S m).
  { subst PiU pd. unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    cbn [pcontext case_down_predicate].
    rewrite map2_length; len; rewrite ?hpl ?ind_predicate_context_length //. }
  (* the coerced variable *)
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hrel) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md0 & id0 & _ & hd0 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (ind_up_args_typed hd hv htgt wfU hA) as [tT _].
  set (N := tUpI ci.(ci_ind) u u' Aargs (tRel 0)).
  assert (tN : Σ ;;; Γ ,,, PiU |- N : tInd ci.(ci_ind) u' (ind_up_args mdecl idecl u u' Aargs)).
  { exact (type_UpI _ _ _ _ _ _ _ mdecl idecl v _ hd hv cu cu' cmp hrel hA tT). }
  pose proof (chain_retype wfΣ ch tN) as tN'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) tN') as [sX tX].
  destruct (PCUICAlphaAdmissible.inversion_tInd tX) as (md1 & id1 & _ & hd1 & _ & hX).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  (* the left predicate, read past the right predicate context *)
  set (p1 := rename_predicate (lift_renaming (S m) 0) p).
  assert (eP1 : case_predicate_context ci.(ci_ind) mdecl idecl p1 = lift_context (S m) 0 PiP).
  { rewrite -PCUICWeakeningConv.rename_context_lift_context. symmetry. exact (PCUICRenameTyp.rename_case_predicate_context (wfΣ := wfΣ) hd wpred). }
  assert (wf1 : wf_local Σ (Γ ,,, PiU ,,, case_predicate_context ci.(ci_ind) mdecl idecl p1)).
  { rewrite eP1 -hlU. exact (weakening_wf_local (wfΣ := wfΣ) wfP wfU). }
  assert (epar : pparams p1 = List.map (lift0 (S m)) p.(pparams)).
  { subst p1. cbn. apply map_ext. intros x. now rewrite lift_rename. }
  rewrite -epar in hX tN'.
  pose proof (predicate_ctx_inst (ci := ci) (p := p1) (c := N) (indices := Rs) wfU hd
    (PCUICRenameConv.rename_wf_predicate _ _ _ _ wpred) cup wf1 hpc hX tN') as hci.
  pose proof (ctx_inst_subslet wf1 hci) as hsub.
  assert (es : ctx_inst_sub hci = N :: List.map tRel (seq 1 m)).
  { pose proof (ctx_inst_length hci) as hn. rewrite context_assumptions_rev in hn.
    assert (hlD : #|case_predicate_context ci.(ci_ind) mdecl idecl p1| = S m).
    { rewrite eP1. len. }
    assert (hlR : #|Rs ++ [N]| = S m).
    { subst Rs. rewrite length_app List.length_rev length_map length_seq. cbn. lia. }
    assert (ha : assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p1)).
    { apply no_let_assumption_context. rewrite -hn hlR hlD. reflexivity. }
    pose proof (context_subst_assumption_context _ _ ha (eq_trans hlD (eq_sym hlR))) as c1.
    rewrite (context_subst_fun (ctx_inst_context_subst hci) c1).
    subst Rs. rewrite List.rev_app_distr List.rev_involutive. reflexivity. }
  rewrite es in hsub.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := PiP) (Γ'' := PiU) wfU tret) as tw.
  rewrite hlU hlP -eP1 in tw. cbn [lift] in tw.
  pose proof (substitution (Δ := []) hsub tw) as ts. cbn [subst subst_context fold_context_k List.rev List.length] in ts.
  assert (er : preturn pd = subst [N] 0 (lift 1 1 (preturn p))).
  { subst pd. unfold case_down_predicate. cbn [preturn]. rewrite hpl. reflexivity. }
  rewrite er -(subst_rels_lift_id N m).
  exact ts.
Qed.

Lemma ind_cov_indices_other {i mdecl idecl v} :
  ind_cov i mdecl idecl = Some v ->
  forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices) = true.
Proof.
  unfold ind_cov, ind_cov_movable. intro h.
  destruct (eta_record idecl); [discriminate|].
  destruct (isCoFinite _); [discriminate|].
  destruct (ind_projs idecl); [|discriminate].
  destruct (movable_tel [] _); [|discriminate].
  destruct (forallb _ idecl.(ind_indices)) eqn:e; [reflexivity|].
  cbn in h. discriminate.
Qed.

Lemma up_tel_nil tel tel' pre : up_tel tel tel' pre [] = [].
Proof. destruct tel, tel'; reflexivity. Qed.

(** The walk of a coerced node leaves its index entries unchanged: the
    coerced arguments are the coerced parameters followed by the indices. *)
Lemma ind_up_args_app {i mdecl idecl v} u u' P I :
  ind_cov i mdecl idecl = Some v -> #|P| = #|mdecl.(ind_params)| ->
  ind_up_args mdecl idecl u u' (P ++ I) = ind_up_pars mdecl idecl u u' P ++ I.
Proof.
  intros hv hl. unfold ind_up_pars, ind_up_args. rewrite !rev_ind_telescope.
  assert (l1 : #|subst_instance u (List.rev (ind_params mdecl))| = #|subst_instance u' (List.rev (ind_params mdecl))|) by len.
  assert (l2 : #|P| = #|subst_instance u (List.rev (ind_params mdecl))|) by (len; lia).
  assert (ho : forallb (fun d => other_entry d.(decl_type)) (List.rev (ind_indices idecl)) = true).
  { rewrite forallb_rev. exact (ind_cov_indices_other hv). }
  rewrite (up_tel_app _ _ _ _ [] P I l1 l2) (up_tel_other _ u u' _ I ho).
  f_equal.
  rewrite -{2}(app_nil_r P) (up_tel_app _ _ _ _ [] P [] l1 l2) up_tel_nil app_nil_r.
  reflexivity.
Qed.

Lemma lift_ind_up_pars {i mdecl idecl} u u' k P :
  declared_inductive Σ i mdecl idecl ->
  List.map (lift0 k) (ind_up_pars mdecl idecl u u' P)
  = ind_up_pars mdecl idecl u u' (List.map (lift0 k) P).
Proof.
  intros hd. unfold ind_up_pars.
  rewrite (map_ext (lift0 k) (rename (lift_renaming k 0))); [intros; apply lift_rename|].
  rewrite (map_ext (lift0 k) (rename (lift_renaming k 0)) P); [intros; apply lift_rename|].
  exact (PCUICRenameConv.rename_ind_up_args _ _ _ _ _ _ (declared_inductive_closed_pars_indices hd)).
Qed.

Lemma lift1_idsn (m : nat) : List.map (lift0 1) (idsn m) = List.map tRel (seq 1 m).
Proof.
  induction m as [|m ih]; [reflexivity|].
  cbn [idsn]. rewrite List.map_app ih seq_S List.map_app. reflexivity.
Qed.

(** The two facts about the predicate context of the pushed match: it is
    well formed, and its [as] binder is the node at [u] over the parameters
    of the coerced arguments and the index variables.  Both only use the
    walk of the coerced arguments at [u]. *)
Lemma case_down_predicate_context_typed {Γ ci mdecl idecl v u u' args p} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  wf_local Σ Γ ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  let pd := case_down_predicate ci mdecl u u' args p in
  let m := #|idecl.(ind_indices)| in
  let Rs := List.rev (List.map tRel (seq 1 m)) in
  let Aargs := List.map (lift0 (S m)) (firstn mdecl.(ind_npars) args) ++ Rs in
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd) ×
  (Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd |- tRel 0 : tInd ci.(ci_ind) u Aargs).
Proof.
  intros hd hv wfΓ cu hargs hpc pd m Rs Aargs.
  set (pars := firstn mdecl.(ind_npars) args) in *.
  assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  assert (hpars : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u mdecl.(ind_params)))).
  { pose proof hargs as h. rewrite rev_ind_telescope in h.
    destruct (ctx_inst_app_inv h) as [dom _].
    rewrite PCUICUnivSubst.rev_subst_instance.
    replace pars with (firstn (context_assumptions (subst_instance u (List.rev (ind_params mdecl)))) args); [exact dom|].
    subst pars. rewrite hnp. f_equal. len. rewrite context_assumptions_rev. reflexivity. }
  assert (hlp : #|pars| = context_assumptions mdecl.(ind_params)).
  { rewrite (ctx_inst_length hpars). rewrite context_assumptions_rev. len. }
  assert (hass : assumption_context idecl.(ind_indices) * assumption_context mdecl.(ind_params)).
  { apply assumption_context_app, PCUICFieldRetyping.no_let_assumption_context.
    pose proof (PCUICCovariantPush.cov_tel_no_let _ _ _ _ hv) as e.
    rewrite context_assumptions_rev in e. exact e. }
  destruct hass as [hai hap].
  assert (epc : pcontext pd = pcontext p) by reflexivity.
  assert (hpc' : eq_context_upto_names (pcontext pd) (ind_predicate_context ci.(ci_ind) mdecl idecl))
    by (rewrite epc; exact hpc).
  rewrite (PCUICRenameTyp.case_predicate_context_eq hpc').
  unfold PCUICCases.inst_case_predicate_context.
  change (pparams pd) with pars. change (puinst pd) with u. rewrite epc.
  pose proof (PCUICConstructorObserver.declared_observer_predicate_context_with_lets (wfΣ := wfΣ)
    wfΓ hd cu hpars) as hw.
  pose proof (PCUICRenameTyp.inst_case_context_alpha pars u _ _ hpc) as alpha.
  assert (hw' : wf_local Σ (Γ ,,, inst_case_context pars u (pcontext p))).
  { refine (PCUICAlphaCase.wf_local_alpha_app (wfΣ := wfΣ) _ hw). now symmetry. }
  split; [exact hw'|].
  rewrite inst_case_ind_predicate_context in alpha.
  destruct (eq_context_upto_names_cons_r alpha) as (D & Δ0 & eD & hD & _).
  rewrite eD in hw' |- *.
  pose proof (type_Rel Σ (Γ ,,, (D :: Δ0)) 0 D hw' eq_refl) as hr.
  enough (et : lift0 1 (decl_type D) = tInd ci.(ci_ind) u Aargs) by (rewrite -et; exact hr).
  rewrite (eq_decl_upto_names_type hD). cbn [decl_type vass].
  rewrite !(expand_lets_ctx_assumption_context _ _ hap).
  rewrite (PCUICAlphaCase.case_predicate_head_args (ui := Instance.of_level_instance (abstract_instance (ind_universes mdecl)))).
  { rewrite hlp. reflexivity. }
  { exact (subst_instance_id_mdecl Σ u mdecl cu). }
  cbn [lift]. subst Aargs. rewrite !List.map_app List.map_map.
  apply (f_equal (tInd ci.(ci_ind) u)). apply (f_equal2 (@app term)).
  - apply map_ext. intros x. subst m. rewrite simpl_lift; [lia|lia|reflexivity].
  - pose proof (PCUICConstructorObserver.observer_variables_idsn _ hai) as e.
    rewrite -(List.rev_involutive (to_extended_list (ind_indices idecl))) e.
    subst Rs m. rewrite map_rev lift1_idsn. reflexivity.
Qed.

(** ** Retyping the index variables of a node

    The index entries of a covariant block are fields of the declaration's
    own kind (variables of a sort parameter, or closed first order nodes), so
    the index part of a walk is retyped from one parameter list to another
    along the chains of the sort and arity parameters, as the fields of a
    constructor are. *)

Lemma first_order_mono k e : first_order 0 e = true -> first_order k e = true.
Proof. destruct e; cbn; intro h; try exact h; discriminate h. Qed.

Lemma movable_tel_app_r pre (A B : context) :
  movable_tel pre (A ++ B) = true ->
  movable_tel (List.rev (List.map (fun d => ea d.(decl_type)) A) ++ pre) B = true.
Proof.
  induction A as [|d A ih] in pre |- *; cbn; [auto|].
  intro h. apply andb_true_iff in h as [_ h2]. rewrite -app_assoc. exact (ih _ h2).
Qed.

Lemma movable_fields_ok i mdecl : forall tel pre k,
  movable_tel pre tel = true ->
  forallb (fun d => other_entry d.(decl_type)) tel = true ->
  (forall j l, nth_error pre j = Some (tSort l) ->
     (k <= j) * (option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) (j - k)) = Some (tSort l))) ->
  fields_ok false i mdecl k tel = true.
Proof.
  induction tel as [|d tel ih]; intros pre k hm ho hpre; [reflexivity|].
  cbn in hm, ho |- *. apply andb_true_iff in ho as [ho1 ho2].
  destruct (decl_body d); [discriminate hm|].
  apply andb_true_iff in hm as [hm1 hm2].
  apply andb_true_iff. split.
  - unfold entry_movable in hm1. unfold other_entry in ho1. unfold field_ok.
    destruct (ea (decl_type d)) eqn:E.
    all: try discriminate ho1.
    all: try (apply orb_true_iff; left; apply orb_true_iff; left; now apply first_order_mono).
    + destruct (nth_error pre n) as [t|] eqn:hn; [|discriminate hm1].
      destruct t; try discriminate hm1.
      destruct (hpre _ _ hn) as [hk he].
      apply orb_true_iff; right. rewrite he. apply andb_true_iff; split; [apply Nat.leb_le; exact hk|reflexivity].
    + repeat (match type of hm1 with context [match ?x with _ => _ end] => destruct x end);
        try discriminate hm1; try discriminate ho1.
  - apply (ih (ea (decl_type d) :: pre) (S k) hm2 ho2).
    intros j l hj. destruct j as [|j]; cbn in hj.
    + injection hj as hj. unfold other_entry in ho1. rewrite hj in ho1. discriminate ho1.
    + destruct (hpre _ _ hj) as [h1 h2]. split; [lia|].
      replace (S j - S k) with (j - k) by lia. exact h2.
Qed.

Lemma ind_cov_indices_fields_ok {i mdecl idecl v} :
  ind_cov i mdecl idecl = Some v ->
  fields_ok false i mdecl 0 (List.rev idecl.(ind_indices)) = true.
Proof.
  intro hv. pose proof (ind_cov_movable_tel hv) as hm.
  unfold app_context in hm. rewrite List.rev_app_distr in hm.
  apply movable_tel_app_r in hm.
  refine (movable_fields_ok i mdecl _ _ 0 hm _ _).
  - rewrite forallb_rev. exact (ind_cov_indices_other hv).
  - intros j l hj. rewrite app_nil_r map_rev List.rev_involutive nth_error_map in hj.
    split; [lia|]. rewrite Nat.sub_0_r. exact hj.
Qed.

Lemma ind_walk_retype {Γ i mdecl idecl u u'} {pars pars' idx : list term} :
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)| ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|pars| = #|mdecl.(ind_params)| -> #|pars'| = #|mdecl.(ind_params)| ->
  (forall m l, option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m) = Some (tSort l) ->
     Chain Σ Γ (nth m (List.rev pars) (tRel 0)) (nth m (List.rev pars') (tRel 0))) ->
  (forall m n0 a0 b0 j l,
     option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m)
       = Some (tProd n0 a0 b0 (tRel j) (tSort l)) ->
     forall x0 n1 a1 b1 A1 B1 S1 n2 a2 b2 A2 B2 S2,
     typing Σ Γ (tApp n1 a1 b1 A1 B1 (nth m (List.rev pars) (tRel 0)) x0) (tSort S1) ->
     typing Σ Γ (tApp n2 a2 b2 A2 B2 (nth m (List.rev pars') (tRel 0)) x0) (tSort S2) ->
     Chain Σ Γ (tApp n1 a1 b1 A1 B1 (nth m (List.rev pars) (tRel 0)) x0)
       (tApp n2 a2 b2 A2 B2 (nth m (List.rev pars') (tRel 0)) x0)) ->
  fields_ok false i mdecl 0 (List.rev idecl.(ind_indices)) = true ->
  ctx_inst (typing Σ) Γ pars' (List.rev (subst_instance u' mdecl.(ind_params))) ->
  ctx_inst (typing Σ) Γ (pars ++ idx) (List.rev (ind_telescope mdecl idecl u)) ->
  ctx_inst (typing Σ) Γ (pars' ++ idx) (List.rev (ind_telescope mdecl idecl u')).
Proof.
  intros wfΓ hdi hnl cu cu' hl hl' hsort harity hok hp hc.
  assert (et : forall w, ind_telescope mdecl idecl w
            = subst_instance w mdecl.(ind_params) ,,, subst_instance w idecl.(ind_indices)).
  { intro w. unfold ind_telescope, app_context. apply subst_instance_ctx_app. }
  pose proof (conv_boundary_ind_telescope wfΓ hdi cu).1 as wfu.
  pose proof (conv_boundary_ind_telescope wfΓ hdi cu').1 as wfu'.
  rewrite et app_context_assoc in wfu. rewrite et app_context_assoc in wfu'.
  rewrite !et in hc |- *.
  unfold app_context in hc |- *.
  rewrite List.rev_app_distr in hc. rewrite List.rev_app_distr.
  assert (ha : context_assumptions (List.rev (subst_instance u mdecl.(ind_params))) = #|pars|).
  { rewrite context_assumptions_rev context_assumptions_subst_instance hnl hl. reflexivity. }
  destruct (ctx_inst_app_split ha hc) as [s [hs hf]].
  apply make_context_subst_no_let in hs.
  2:{ rewrite context_assumptions_rev context_assumptions_subst_instance hnl. now len. }
  rewrite app_nil_r in hs. subst s.
  rewrite PCUICUnivSubst.rev_subst_instance in hf.
  assert (hlit : All (fun d => field_literal d.(decl_type)) (List.rev idecl.(ind_indices))).
  { refine (fields_literal_gen wfΣ hNorm hInj (u := u) _ (Γ ,,, subst_instance u mdecl.(ind_params)) 0 _ _ hok).
    - intros m d hm. eexists. split; [|split].
      + cbn. unfold app_context. rewrite nth_error_app_lt.
        { len. exact (nth_error_Some_length hm). }
        unfold subst_instance, subst_instance_context, map_context_su.
        rewrite nth_error_map hm. reflexivity.
      + cbn. rewrite (no_let_nth _ hnl _ _ hm). reflexivity.
      + reflexivity.
    - rewrite -PCUICUnivSubst.rev_subst_instance List.rev_involutive. exact wfu. }
  pose proof (ctx_inst_sub_spec hp) as hs'.
  apply make_context_subst_no_let in hs'.
  2:{ rewrite context_assumptions_rev context_assumptions_subst_instance hnl. now len. }
  rewrite app_nil_r in hs'.
  assert (wft : wf_local Σ (Γ ,,, List.rev (subst_telescope ([] ++ List.rev pars') 0
            (subst_instance u' (List.rev idecl.(ind_indices)))))).
  { rewrite rev_subst_telescope -PCUICUnivSubst.rev_subst_instance List.rev_involutive. cbn [app].
    assert (wfp : wf_local Σ (Γ ,,, subst_instance u' (ind_params mdecl))).
    { refine (fst (All_local_env_app_inv
        (wfu' : All_local_env _ ((Γ ,,, subst_instance u' (ind_params mdecl)) ,,,
                  subst_instance u' (ind_indices idecl))))). }
    pose proof (ctx_inst_subslet wfp hp) as sub. rewrite hs' in sub.
    exact (substitution_wf_local sub wfu'). }
  pose proof (fields_retype wfΣ hNorm hInj (own := false) (ps := List.rev pars)
    (ps' := List.rev pars') hdi cu cu'
    ltac:(len; exact hl) ltac:(len; exact hl') hsort harity) as hfr.
  eapply (ctx_inst_app hp).
  rewrite hs'. rewrite PCUICUnivSubst.rev_subst_instance.
  refine (hfr _ (List.rev idecl.(ind_indices)) [] idx hok hlit wft hf).
  intro ho. discriminate ho.
Qed.

(** ** The return-type chain of a pushed case (premise P3)

    The index entries of a covariant block are [other_entry], so an
    [args_chain] keeps holding when its index arguments are replaced, on both
    sides, by the same list. *)

Lemma entry_chain_other_refl {Γ u0 u1 s s' ty a} :
  other_entry ty = true -> entry_chain Σ Γ u0 u1 s s' ty a a.
Proof.
  intros ho. unfold other_entry in ho. rewrite -(ea_up_core ty) in ho.
  assert (r : forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a T)
    by (intros T h; exact (conv_Refl typing Σ Γ _ _ h)).
  unfold entry_chain.
  destruct (up_core ty); try exact r; cbn in ho; try discriminate ho.
  match goal with |- match up_core ?D with _ => _ end =>
    rewrite -(ea_up_core D) in ho; destruct (up_core D); try exact r end.
  cbn in ho.
  match goal with |- match up_core ?C with _ => _ end =>
    rewrite -(ea_up_core C) in ho; destruct (up_core C); try exact r end.
  cbn in ho. discriminate ho.
Qed.

Lemma args_chain_replace_tail {Γ u0 u1} : forall tel1 tel2 s s' P P' Ix Ix' J,
  args_chain Σ Γ u0 u1 s s' (tel1 ++ tel2) (P ++ Ix) (P' ++ Ix') ->
  #|P| = #|tel1| -> #|P'| = #|tel1| ->
  forallb (fun d => other_entry d.(decl_type)) tel2 = true -> #|J| = #|tel2| ->
  args_chain Σ Γ u0 u1 s s' (tel1 ++ tel2) (P ++ J) (P' ++ J).
Proof.
  induction tel1 as [|d tel1 ih]; intros tel2 s s' P P' Ix Ix' J h hl hl' ho hJ.
  - destruct P; [|discriminate hl]. destruct P'; [|discriminate hl']. cbn [app] in *.
    clear h hl hl'.
    induction tel2 as [|d tel2 ih2] in s, s', J, hJ, ho |- *.
    + destruct J; [constructor|discriminate hJ].
    + destruct J as [|a J]; [discriminate hJ|]. cbn in ho, hJ.
      apply andb_true_iff in ho as [ho1 ho2]. constructor.
      * exact (entry_chain_other_refl ho1).
      * eapply ih2; first [exact ho2|lia].
  - destruct P as [|a P]; [discriminate hl|]. destruct P' as [|a' P']; [discriminate hl'|].
    cbn [app] in h |- *. depelim h. constructor; [assumption|].
    cbn in hl, hl'.
    eapply ih; [eassumption|lia|lia|exact ho|exact hJ].
Qed.

Lemma All2_app_prefix {A B} {R : A -> B -> Type} (a b : list A) (a' b' : list B) :
  #|a| = #|a'| -> All2 R (a ++ b) (a' ++ b') -> All2 R a a'.
Proof.
  induction a as [|x a ih] in a' |- *; destruct a' as [|y a']; cbn; intros hl h;
    try discriminate hl; [constructor|].
  inversion h; subst. constructor; [assumption|]. eapply ih; [lia|eassumption].
Qed.

Lemma firstn_app_exact {A} (l l' : list A) k : k = #|l| -> firstn k (l ++ l') = l.
Proof. intros ->. induction l as [|x l ih]; cbn; [reflexivity|f_equal; exact ih]. Qed.

(** P3: the type at which the coerced variable is pushed chains to the type
    the predicate context expects. [Δ] stands for the predicate context of
    the pushed predicate (length [S m]); the chain at [Γ] is the one between
    the two types of the scrutinee, given by [typing_unique]. *)
Lemma case_down_chain
    (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
    {Γ Δ i mdecl idecl v u u' args pu pps idx' s1 s2} :
  declared_inductive Σ i mdecl idecl ->
  ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  #|pps| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- tInd i u' (ind_up_args mdecl idecl u u' args) : tSort s1 ->
  Σ ;;; Γ |- tInd i pu (pps ++ idx') : tSort s2 ->
  Chain Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' args)) (tInd i pu (pps ++ idx')) ->
  let m := #|idecl.(ind_indices)| in
  let Rs := List.rev (List.map tRel (seq 1 m)) in
  let Aargs := List.map (lift0 (S m)) (firstn mdecl.(ind_npars) args) ++ Rs in
  #|Δ| = S m ->
  wf_local Σ (Γ ,,, Δ) ->
  ctx_inst (typing Σ) (Γ ,,, Δ) Aargs (List.rev (ind_telescope mdecl idecl u)) ->
  Chain Σ (Γ ,,, Δ) (tInd i u' (ind_up_args mdecl idecl u u' Aargs))
    (tInd i pu (List.map (lift0 (S m)) pps ++ Rs)).
Proof.
  intros hd hv cu hlp tL tR ch m Rs Aargs hΔ wfΔ hA.
  assert (hm : m = #|idecl.(ind_indices)|) by reflexivity.
  pose proof (cov_tel_no_let _ _ _ _ hv) as hnl0.
  rewrite context_assumptions_rev context_assumptions_app length_app in hnl0.
  pose proof (context_assumptions_length_bound mdecl.(ind_params)) as bp.
  pose proof (context_assumptions_length_bound idecl.(ind_indices)) as bi.
  assert (hnp : context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|) by lia.
  assert (hni : context_assumptions idecl.(ind_indices) = #|idecl.(ind_indices)|) by lia.
  clear hnl0 bp bi.
  pose proof (declared_minductive_ind_npars (wfΣ := wfΣ) hd.p1) as hnpars.
  assert (et : forall w, ind_telescope mdecl idecl w
            = subst_instance w mdecl.(ind_params) ,,, subst_instance w idecl.(ind_indices)).
  { intro w. unfold ind_telescope, app_context. apply subst_instance_ctx_app. }
  assert (etel : List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))
            = List.rev mdecl.(ind_params) ++ List.rev idecl.(ind_indices)).
  { unfold app_context. apply List.rev_app_distr. }
  assert (hRs : #|Rs| = m) by (unfold Rs; rewrite List.length_rev length_map length_seq; reflexivity).
  (* the left node at [Γ ,,, Δ] and its chain from [Aargs] *)
  destruct (ind_up_args_typed hd hv tL wfΔ hA) as [tT hUA].
  set (pars := firstn mdecl.(ind_npars) args) in *.
  pose proof (ctx_inst_length hA) as hlA.
  rewrite context_assumptions_rev et context_assumptions_app !context_assumptions_subst_instance in hlA.
  unfold Aargs in hlA. rewrite length_app length_map hRs in hlA.
  assert (hlpars : #|pars| = #|mdecl.(ind_params)|) by lia.
  assert (hlpps : #|pps| = #|mdecl.(ind_params)|) by lia.
  assert (hl1 : #|List.map (lift0 (S m)) pars| = #|mdecl.(ind_params)|)
    by (rewrite length_map; exact hlpars).
  assert (hl2 : #|List.map (lift0 (S m)) pps| = #|mdecl.(ind_params)|)
    by (rewrite length_map; exact hlpps).
  assert (eupA : ind_up_args mdecl idecl u u' Aargs
            = List.map (lift0 (S m)) (ind_up_pars mdecl idecl u u' pars) ++ Rs).
  { unfold Aargs. rewrite (ind_up_args_app u u' _ Rs hv hl1) (lift_ind_up_pars u u' (S m) pars hd).
    reflexivity. }
  assert (eup : ind_up_args mdecl idecl u u' args
            = ind_up_pars mdecl idecl u u' pars ++ skipn mdecl.(ind_npars) args).
  { rewrite -{1}(firstn_skipn mdecl.(ind_npars) args). exact (ind_up_args_app u u' _ _ hv hlpars). }
  set (idx := skipn mdecl.(ind_npars) args) in *.
  assert (hup : #|ind_up_pars mdecl idecl u u' pars| = #|pars|)
    by (unfold ind_up_pars, ind_up_args; apply up_tel_length).
  rewrite eup in tL ch.
  (* the chain, weakened, with the index arguments replaced by [Rs] *)
  assert (F : forall v2, ind_var i mdecl idecl = Some v2 -> forall Ξ,
     wf_local Σ (Γ ,,, Δ ,,, Ξ) ->
     ind_args_chain Σ (Γ ,,, Δ ,,, Ξ) mdecl idecl u' pu
       (List.map (lift0 #|Ξ|) (ind_up_args mdecl idecl u u' Aargs))
       (List.map (lift0 #|Ξ|) (List.map (lift0 (S m)) pps ++ Rs))).
  { intros v2 hv2 Ξ w.
    assert (w' : wf_local Σ (Γ ,,, (Δ ,,, Ξ))) by (rewrite app_context_assoc; exact w).
    pose proof (chain_weakening_0 wfΣ w' ch) as chw.
    pose proof (weakening Σ Γ (Δ ,,, Ξ) _ _ wfΣ w' tL) as tLw.
    pose proof (weakening Σ Γ (Δ ,,, Ξ) _ _ wfΣ w' tR) as tRw.
    cbn [lift] in chw, tLw, tRw.
    rewrite app_context_assoc in chw, tLw, tRw.
    rewrite app_context_length hΔ in chw, tLw, tRw.
    assert (hach : ind_args_chain Σ (Γ ,,, Δ ,,, Ξ) mdecl idecl u' pu
        (List.map (lift0 (#|Ξ| + S m)) (ind_up_pars mdecl idecl u u' pars ++ idx))
        (List.map (lift0 (#|Ξ| + S m)) (pps ++ idx'))).
    { destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tLw tRw chw)
        as [(md & id & hd2 & cu1 & cu2 & eu & cc)|(md & id & v3 & hd2 & _ & _ & _ & _ & ach)];
      destruct (declared_inductive_inj
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [-> ->].
      - exact (ind_chain_of_ctx_inst wfΣ w hd hv2 cu1 cu2 eu cc).2.
      - exact ach. }
    unfold ind_args_chain in hach |- *. rewrite etel in hach |- *.
    rewrite !map_app in hach.
    assert (eL : List.map (lift0 #|Ξ|) (ind_up_args mdecl idecl u u' Aargs)
       = List.map (lift0 (#|Ξ| + S m)) (ind_up_pars mdecl idecl u u' pars) ++ List.map (lift0 #|Ξ|) Rs).
    { rewrite eupA List.map_app. f_equal. rewrite List.map_map. apply map_ext. intro t. apply simpl_lift; lia. }
    assert (eR : List.map (lift0 #|Ξ|) (List.map (lift0 (S m)) pps ++ Rs)
       = List.map (lift0 (#|Ξ| + S m)) pps ++ List.map (lift0 #|Ξ|) Rs).
    { rewrite List.map_app. f_equal. rewrite List.map_map. apply map_ext. intro t. apply simpl_lift; lia. }
    rewrite eL eR.
    refine (args_chain_replace_tail _ _ _ _ _ _ _ _ _ hach _ _ _ _).
    - rewrite length_map List.length_rev hup. exact hlpars.
    - rewrite length_map List.length_rev. exact hlpps.
    - rewrite forallb_rev. exact (ind_cov_indices_other hv).
    - rewrite length_map List.length_rev hRs. exact hm. }
  (* the chain at [Γ ,,, Δ] *)
  pose proof (chain_weakening_0 wfΣ wfΔ ch) as chΔ.
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ tL) as tLw.
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ tR) as tRw.
  cbn [lift] in chΔ, tLw, tRw. rewrite hΔ in chΔ, tLw, tRw.
  destruct (PCUICAlphaAdmissible.inversion_tInd tT) as (md1 & id1 & _ & hd1 & _ & hcT).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tLw tRw chΔ)
    as [(md & id & hd2 & cu1 & cu2 & eu & cc)|(md & id & v2 & hd2 & hv2 & cu1 & cu2 & cmp & _)];
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [ea0 ea1]; subst md id.
  - (* equal instances: the parameters convert, the indices are the same *)
    pose proof (PCUICComputationalNormalSound.ComputationalSoundness.conv_ctx_inst_All2_retypable wfΣ cc) as hr.
    rewrite !map_app in hr.
    assert (hlr : #|List.map (lift0 (S m)) (ind_up_pars mdecl idecl u u' pars)| = #|List.map (lift0 (S m)) pps|)
      by (rewrite !length_map hup; lia).
    pose proof (All2_app_prefix _ _ _ _ hlr hr) as hpre.
    assert (hR : All2 (rconv (Σ := Σ) (Γ ,,, Δ)) (ind_up_args mdecl idecl u u' Aargs)
                   (List.map (lift0 (S m)) pps ++ Rs)).
    { rewrite eupA. apply All2_app.
      - eapply All2_impl; [exact hpre|]. intros x y h. exact h.
      - eapply All2_impl; [exact (PCUICComputationalNormalSound.ComputationalSoundness.All2_retypable_refl (Σ := Σ) (Γ := Γ ,,, Δ) Rs)|].
        intros x y h. exact h. }
    pose proof (conv_Ind _ _ _ _ _ _ _ _ _ _ wfΔ hd cu1 cu2 eu (conv_ctx_inst_of_rconv hcT hR)) as cI.
    exact (chain_cons (existT _ _ cI) (chain_nil _ _ _)).
  - (* irrelevant positions: compare the normal forms of the arguments *)
    pose proof (F v2 hv2) as F'.
    pose proof (F' [] wfΔ) as ach0. cbn [length] in ach0. rewrite !map_lift0 in ach0.
    change (Γ ,,, Δ ,,, []) with (Γ ,,, Δ) in ach0.
    pose proof ach0 as ach1. unfold ind_args_chain in hUA, ach1.
    pose proof (args_chain_trans wfΣ u u' pu _ _ _ _ _ _ _ (wf_local_closed_context wfΔ) hUA ach1) as hch.
    destruct (PCUICAlphaAdmissible.inversion_tInd tRw) as (md2 & id2 & _ & hd3 & _ & hcR).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd3)) as [e0 e1]. subst md2 id2.
    rewrite et in hcR. unfold app_context in hcR. rewrite List.rev_app_distr map_app in hcR.
    destruct (ctx_inst_app_inv hcR) as [hp _].
    rewrite context_assumptions_rev context_assumptions_subst_instance hnp in hp.
    rewrite (firstn_app_exact _ _ _ (eq_sym hl2)) in hp.
    pose proof (ind_walk_retype wfΔ hd hnp cu cu2 hl1 hl2
      (node_sort_chain wfΣ hNorm hInj (idx := Rs) (idx' := Rs) hl1 hl2 hnp hni hA hch)
      (node_arity_chain wfΣ hNorm hInj (idx := Rs) (idx' := Rs) hl1 hl2 hnp hni hA hch)
      (ind_cov_indices_fields_ok hv) hp hA) as hY.
    pose proof (type_Ind _ _ _ _ _ _ _ wfΔ hd cu2 hY) as tY.
    destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tT) as [n dn].
    destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tY) as [n' dm].
    refine (ind_nodes_chain_of_eqb wfΣ hNorm hInj hd hv2 tT tY cmp dn dm _).
    refine (ind_args_chain_eqb wfΣ hNorm hInj hComp wfΔ hv2 ach0 _ dn dm).
    intros na so X w. exact (F' [vass na so X] w).
Qed.

(** The return type of the pushed case is typed, from the typing of the
    coerced scrutinee alone: the context of the new predicate and its
    variable come from [case_down_predicate_context_typed], and the chain
    from the coerced node to the predicate's node from [case_down_chain]. *)
Lemma case_down_return_typed_full
    (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
    {Γ ci p ps u u' args t idx' mdecl idecl} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p |- p.(preturn) : tSort ps ->
  Σ ;;; Γ |- tUpI ci.(ci_ind) u u' args t : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ idx') ->
  let pd := case_down_predicate ci mdecl u u' args p in
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl pd |- pd.(preturn) : tSort ps.
Proof.
  intros hd wpred cup hpc wfP tret hN pd.
  destruct (PCUICAlphaAdmissible.inversion_tUpI hN) as (md0 & id0 & v & s0 & hd0 & hv & cu & cu' & cmp & _ & hargs & htgt & hN').
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hN) as [s2 tR].
  destruct (PCUICAlphaAdmissible.inversion_tInd tR) as (md1 & id1 & wfΓ & _ & _ & _).
  pose proof (typing_unique wfΣ _ _ _ _ hN' hN) as ch.
  destruct (case_down_predicate_context_typed (u' := u') (p := p) hd hv wfΓ cu hargs hpc) as [wfU hrel].
  refine (case_down_return_typed hd hv wpred cup hpc wfP tret cu cu' cmp htgt wfU hrel _).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hrel) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md2 & id2 & _ & hd2 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e2 e3]. subst md2 id2.
  refine (case_down_chain hComp hd hv cu (wf_predicate_length_pars wpred) htgt tR ch _ _ hA).
  - unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    cbn [pcontext pd case_down_predicate].
    rewrite map2_length; len; rewrite ?(All2_length hpc) ?ind_predicate_context_length //.
  - exact wfU.
Qed.

(** The chain between the coerced node and a match's node, with the index
    arguments replaced on both sides by any [J] the source telescope accepts
    after the parameters (index entries are [other_entry]). *)
Lemma ind_chain_replace_indices
    (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
    {Γ i mdecl idecl v u u' pars idx pu pps idx' J s1 s2} :
  declared_inductive Σ i mdecl idecl ->
  ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  #|pars| = mdecl.(ind_npars) -> #|pps| = mdecl.(ind_npars) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- tInd i u' (ind_up_args mdecl idecl u u' (pars ++ idx)) : tSort s1 ->
  Σ ;;; Γ |- tInd i pu (pps ++ idx') : tSort s2 ->
  Chain Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' (pars ++ idx))) (tInd i pu (pps ++ idx')) ->
  ctx_inst (typing Σ) Γ (pars ++ J) (List.rev (ind_telescope mdecl idecl u)) ->
  Chain Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' (pars ++ J))) (tInd i pu (pps ++ J)).
Proof.
  intros hd hv cu hlp0 hlpp0 wfΓ tL tR ch hA.
  pose proof (cov_tel_no_let _ _ _ _ hv) as hnl0.
  rewrite context_assumptions_rev context_assumptions_app length_app in hnl0.
  pose proof (context_assumptions_length_bound mdecl.(ind_params)) as bp.
  pose proof (context_assumptions_length_bound idecl.(ind_indices)) as bi.
  assert (hnp : context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|) by lia.
  assert (hni : context_assumptions idecl.(ind_indices) = #|idecl.(ind_indices)|) by lia.
  clear hnl0 bp bi.
  pose proof (declared_minductive_ind_npars (wfΣ := wfΣ) hd.p1) as hnpars.
  assert (et : forall w, ind_telescope mdecl idecl w
            = subst_instance w mdecl.(ind_params) ,,, subst_instance w idecl.(ind_indices)).
  { intro w. unfold ind_telescope, app_context. apply subst_instance_ctx_app. }
  assert (etel : List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))
            = List.rev mdecl.(ind_params) ++ List.rev idecl.(ind_indices)).
  { unfold app_context. apply List.rev_app_distr. }
  destruct (ind_up_args_typed hd hv tL wfΓ hA) as [tT hUA].
  pose proof (ctx_inst_length hA) as hlA.
  rewrite context_assumptions_rev et context_assumptions_app !context_assumptions_subst_instance in hlA.
  rewrite length_app in hlA.
  assert (hlpars : #|pars| = #|mdecl.(ind_params)|) by lia.
  assert (hlpps : #|pps| = #|mdecl.(ind_params)|) by lia.
  assert (hJ : #|J| = #|idecl.(ind_indices)|) by lia.
  assert (eupA : ind_up_args mdecl idecl u u' (pars ++ J)
            = ind_up_pars mdecl idecl u u' pars ++ J)
    by exact (ind_up_args_app u u' _ J hv hlpars).
  assert (eup : ind_up_args mdecl idecl u u' (pars ++ idx)
            = ind_up_pars mdecl idecl u u' pars ++ idx)
    by exact (ind_up_args_app u u' _ _ hv hlpars).
  assert (hup : #|ind_up_pars mdecl idecl u u' pars| = #|pars|)
    by (unfold ind_up_pars, ind_up_args; apply up_tel_length).
  rewrite eup in tL ch.
  assert (F : forall v2, ind_var i mdecl idecl = Some v2 -> forall Ξ,
     wf_local Σ (Γ ,,, Ξ) ->
     ind_args_chain Σ (Γ ,,, Ξ) mdecl idecl u' pu
       (List.map (lift0 #|Ξ|) (ind_up_args mdecl idecl u u' (pars ++ J)))
       (List.map (lift0 #|Ξ|) (pps ++ J))).
  { intros v2 hv2 Ξ w.
    pose proof (chain_weakening_0 wfΣ w ch) as chw.
    pose proof (weakening Σ Γ Ξ _ _ wfΣ w tL) as tLw.
    pose proof (weakening Σ Γ Ξ _ _ wfΣ w tR) as tRw.
    cbn [lift] in chw, tLw, tRw.
    assert (hach : ind_args_chain Σ (Γ ,,, Ξ) mdecl idecl u' pu
        (List.map (lift0 #|Ξ|) (ind_up_pars mdecl idecl u u' pars ++ idx))
        (List.map (lift0 #|Ξ|) (pps ++ idx'))).
    { destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tLw tRw chw)
        as [(md & id & hd2 & cu1 & cu2 & eu & cc)|(md & id & v3 & hd2 & _ & _ & _ & _ & ach)];
      destruct (declared_inductive_inj
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [-> ->].
      - exact (ind_chain_of_ctx_inst wfΣ w hd hv2 cu1 cu2 eu cc).2.
      - exact ach. }
    unfold ind_args_chain in hach |- *. rewrite etel in hach |- *.
    rewrite !map_app in hach.
    rewrite eupA !List.map_app.
    refine (args_chain_replace_tail _ _ _ _ _ _ _ _ _ hach _ _ _ _).
    - rewrite length_map List.length_rev hup. exact hlpars.
    - rewrite length_map List.length_rev. exact hlpps.
    - rewrite forallb_rev. exact (ind_cov_indices_other hv).
    - rewrite length_map List.length_rev hJ. reflexivity. }
  destruct (PCUICAlphaAdmissible.inversion_tInd tT) as (md1 & id1 & _ & hd1 & _ & hcT).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tL tR ch)
    as [(md & id & hd2 & cu1 & cu2 & eu & cc)|(md & id & v2 & hd2 & hv2 & cu1 & cu2 & cmp & _)];
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [ea0 ea1]; subst md id.
  - pose proof (PCUICComputationalNormalSound.ComputationalSoundness.conv_ctx_inst_All2_retypable wfΣ cc) as hr.
    assert (hlr : #|ind_up_pars mdecl idecl u u' pars| = #|pps|) by lia.
    pose proof (All2_app_prefix _ _ _ _ hlr hr) as hpre.
    assert (hR : All2 (rconv (Σ := Σ) Γ) (ind_up_args mdecl idecl u u' (pars ++ J)) (pps ++ J)).
    { rewrite eupA. apply All2_app.
      - eapply All2_impl; [exact hpre|]. intros x y h. exact h.
      - eapply All2_impl; [exact (PCUICComputationalNormalSound.ComputationalSoundness.All2_retypable_refl (Σ := Σ) (Γ := Γ) J)|].
        intros x y h. exact h. }
    pose proof (conv_Ind _ _ _ _ _ _ _ _ _ _ wfΓ hd cu1 cu2 eu (conv_ctx_inst_of_rconv hcT hR)) as cI.
    exact (chain_cons (existT _ _ cI) (chain_nil _ _ _)).
  - pose proof (F v2 hv2) as F'.
    pose proof (F' [] wfΓ) as ach0. cbn [length] in ach0. rewrite !map_lift0 in ach0.
    change (Γ ,,, []) with Γ in ach0.
    pose proof ach0 as ach1. unfold ind_args_chain in hUA, ach1.
    pose proof (args_chain_trans wfΣ u u' pu _ _ _ _ _ _ _ (wf_local_closed_context wfΓ) hUA ach1) as hch.
    destruct (PCUICAlphaAdmissible.inversion_tInd tR) as (md2 & id2 & _ & hd3 & _ & hcR).
    destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd3)) as [e0 e1]. subst md2 id2.
    rewrite et in hcR. unfold app_context in hcR. rewrite List.rev_app_distr in hcR.
    destruct (ctx_inst_app_inv hcR) as [hp _].
    rewrite context_assumptions_rev context_assumptions_subst_instance hnp in hp.
    rewrite (firstn_app_exact _ _ _ (eq_sym hlpps)) in hp.
    pose proof (ind_walk_retype wfΓ hd hnp cu cu2 hlpars hlpps
      (node_sort_chain wfΣ hNorm hInj (idx := J) (idx' := J) hlpars hlpps hnp hni hA hch)
      (node_arity_chain wfΣ hNorm hInj (idx := J) (idx' := J) hlpars hlpps hnp hni hA hch)
      (ind_cov_indices_fields_ok hv) hp hA) as hY.
    pose proof (type_Ind _ _ _ _ _ _ _ wfΓ hd cu2 hY) as tY.
    destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tT) as [n dn].
    destruct (PCUICNormalComparisonInduction.comparison_ind_args_normalization wfΣ hNorm hd tY) as [n' dm].
    refine (ind_nodes_chain_of_eqb wfΣ hNorm hInj hd hv2 tT tY cmp dn dm _).
    refine (ind_args_chain_eqb wfΣ hNorm hInj hComp wfΓ hv2 ach0 _ dn dm).
    intros na so X w. exact (F' [vass na so X] w).
Qed.

(** A constructor node under the coercion, at the parameters [pars] of the
    source instance and any indices [J] the node is typed at, is typed at a
    match's node [tInd i pu (pps ++ J)] and converts there to the
    constructor at [pu] over [pps] applied to the coerced fields.  The
    indices of that constructor agree with [J]. *)
Lemma upI_ctor_to_match
    (hComp : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
    {Γ i k mdecl idecl cdecl v u u' pars fields J pu pps idx idx' s1 s2} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance_cov Σ v u u' ->
  #|pars| = mdecl.(ind_npars) -> #|pps| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- tInd i u' (ind_up_args mdecl idecl u u' (pars ++ idx)) : tSort s1 ->
  Σ ;;; Γ |- tInd i pu (pps ++ idx') : tSort s2 ->
  Chain Σ Γ (tInd i u' (ind_up_args mdecl idecl u u' (pars ++ idx))) (tInd i pu (pps ++ idx')) ->
  Σ ;;; Γ |- tConstruct i k u (pars ++ fields) : tInd i u (pars ++ J) ->
  let cfs := ctor_up_fields i mdecl cdecl u u' pars fields in
  let nidx := cstr_node_indices i mdecl cdecl pu (pps ++ cfs) in
  (Σ ;;; Γ |- tUpI i u u' (pars ++ J) (tConstruct i k u (pars ++ fields)) : tInd i pu (pps ++ J)) ×
  convSpec0 typing Σ Γ (tUpI i u u' (pars ++ J) (tConstruct i k u (pars ++ fields)))
    (tConstruct i k pu (pps ++ cfs)) (tInd i pu (pps ++ J)) ×
  (Σ ;;; Γ |- tConstruct i k pu (pps ++ cfs) : tInd i pu (pps ++ nidx)) ×
  All2 (PCUICComputationalNormalSound.ComputationalSoundness.retypable_conv Σ Γ) (pps ++ J) (pps ++ nidx).
Proof.
  intros hdc hv cu' cmp hlp hlpp tL tR ch hC cfs nidx.
  pose proof hdc.p1 as hd.
  pose proof (typing_wf_local hC) as wfΓ.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hC) as [sC tC].
  destruct (PCUICAlphaAdmissible.inversion_tInd tC) as (md1 & id1 & _ & hd1 & cu & hJ).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  destruct (ind_up_args_typed hd hv tL wfΓ hJ) as [tT _].
  pose proof (ind_chain_replace_indices hComp hd hv cu hlp hlpp wfΓ tL tR ch hJ) as chJ.
  assert (hU : Σ ;;; Γ |- tUpI i u u' (pars ++ J) (tConstruct i k u (pars ++ fields))
                 : tInd i pu (pps ++ J)).
  { refine (chain_retype wfΣ chJ _).
    exact (type_UpI _ _ _ _ _ _ _ _ _ _ _ hd hv cu cu' cmp hC hJ tT). }
  pose proof (construct_push_typed wfΣ hNorm hInj hComp hdc hlp hU) as hP.
  assert (hn : #|pps| = context_assumptions mdecl.(ind_params)).
  { pose proof (cov_tel_no_let _ _ _ _ hv) as e.
    rewrite context_assumptions_rev context_assumptions_app length_app in e.
    pose proof (context_assumptions_length_bound mdecl.(ind_params)).
    pose proof (context_assumptions_length_bound idecl.(ind_indices)).
    pose proof (declared_minductive_ind_npars (wfΣ := wfΣ) hd.p1). lia. }
  assert (hup : #|ind_up_pars mdecl idecl u u' pars| = context_assumptions mdecl.(ind_params)).
  { unfold ind_up_pars, ind_up_args. rewrite up_tel_length. lia. }
  assert (hnargs : context_assumptions mdecl.(ind_params) <= #|ind_up_pars mdecl idecl u u' pars ++ cfs|)
    by (rewrite length_app; lia).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.ctor_node_align wfΣ hNorm hInj hdc hn hnargs hP) as [hal [hA2 ha2]].
  assert (es : skipn (context_assumptions mdecl.(ind_params)) (ind_up_pars mdecl idecl u u' pars ++ cfs) = cfs)
    by (rewrite skipn_app hup Nat.sub_diag skipn_all2 //; lia).
  rewrite es in hal hA2 ha2.
  refine (hU, (_, (hA2, ha2))).
  eapply conv_Trans; [exact (wf_local_closed_context wfΓ)| |exact hal].
  eapply conv_upI_construct; [exact hdc|exact hlp|exact hU|exact hP].
Qed.

End CasePush.
End AbstractPositivity.
