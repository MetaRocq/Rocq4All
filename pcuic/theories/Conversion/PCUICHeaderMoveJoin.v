(* Distributed under the terms of the MIT license. *)
(** * The header move without a direction, through the join instance
    (TO_REVIEW notes 191 and 193)

    Two stuck matches on one scrutinee whose instances agree outside the
    irrelevant positions are related through a third match, headed at the
    pointwise join of the two instances.  Under [UpInjectivity], without
    the comparison injectivity assumption. *)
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
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.

From MetaRocq.PCUIC.Conversion Require Import PCUICHeaderMove PCUICUpInjectivityStatement PCUICUpInjectivity PCUICUpInjectivityPush PCUICUpInjectivityIrrPush PCUICUpInjectivityCasePush PCUICHeaderMoveUp.

Import Universe.NES.
Import Universes.
Import PCUICUnivSubstitutionConv.

Set Default Goal Selector "!".

From MetaRocq.PCUIC.Conversion Require Import PCUICCovariantCasePush PCUICUpNodesChain.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICErasureSimulation.

From MetaRocq.PCUIC Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Conversion Require Import PCUICArgsChainSym PCUICErasedFieldRetyping.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section HeaderMoveJoin.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ)
        (hUp : UpInjectivity Σ).

(** ** The join instance: consistency, order and variance *)

Lemma consistent_instance_ext_length {uctx u u'} :
  consistent_instance_ext Σ uctx u -> consistent_instance_ext Σ uctx u' -> #|u| = #|u'|.
Proof.
  unfold consistent_instance_ext, consistent_instance. destruct uctx as [|c].
  - intros h h'. destruct u; [|discriminate]. destruct u'; [reflexivity|discriminate].
  - intros [_ [h _]] [_ [h' _]]. congruence.
Qed.

(** Every sort grows from an instance to its join with a second instance
    of the same length: the order hypothesis of
    [ind_up_args_typed_seedless] holds at the join for every sort. *)
Lemma join_leq_l {u u2} : #|u| = #|u2| ->
  forall l, leq_sort Σ (subst_instance_sort u l) (subst_instance_sort (join_instance u u2) l).
Proof. intros h l. exact (leq_sort_join_l _ l u u2 h). Qed.

Lemma join_leq_r {u u2} : #|u| = #|u2| ->
  forall l, leq_sort Σ (subst_instance_sort u2 l) (subst_instance_sort (join_instance u u2) l).
Proof. intros h l. exact (leq_sort_join_r _ l u u2 h). Qed.

(** The image of a typed node at the join of its instance with a second
    consistent instance is typed. *)
Lemma ind_up_args_typed_join_l {Γ i mdecl idecl v u u2 args s} :
  declared_inductive Σ i mdecl idecl -> ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u2 ->
  Σ ;;; Γ |- tInd i u args : tSort s ->
  ∑ s', Σ ;;; Γ |- tInd i (join_instance u u2) (ind_up_args mdecl idecl u (join_instance u u2) args) : tSort s'.
Proof.
  intros hd hv cu2 tA.
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md0 & id0 & _ & hd0 & cu & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  refine (ind_up_args_typed_seedless wfΣ hNorm hInj hd hv (consistent_instance_ext_join Σ _ _ _ cu cu2) _ tA).
  exact (join_leq_l (consistent_instance_ext_length cu cu2)).
Qed.

Lemma ind_up_args_typed_join_r {Γ i mdecl idecl v u u2 args s} :
  declared_inductive Σ i mdecl idecl -> ind_cov i mdecl idecl = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  Σ ;;; Γ |- tInd i u2 args : tSort s ->
  ∑ s', Σ ;;; Γ |- tInd i (join_instance u u2) (ind_up_args mdecl idecl u2 (join_instance u u2) args) : tSort s'.
Proof.
  intros hd hv cu tA.
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md0 & id0 & _ & hd0 & cu2 & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  refine (ind_up_args_typed_seedless wfΣ hNorm hInj hd hv (consistent_instance_ext_join Σ _ _ _ cu cu2) _ tA).
  exact (join_leq_r (consistent_instance_ext_length cu cu2)).
Qed.

(** Two instances that agree outside the irrelevant positions agree, in
    the same sense, with their join. *)
Lemma join_variance_l {v u u2} :
  cmp_universe_instance_variance (eq_universe Σ) v u u2 ->
  cmp_universe_instance_variance (eq_universe Σ) v u (join_instance u u2).
Proof. apply cmp_variance_join_l. Qed.

Lemma join_variance_r {v u u2} :
  cmp_universe_instance_variance (eq_universe Σ) v u u2 ->
  cmp_universe_instance_variance (eq_universe Σ) v u2 (join_instance u u2).
Proof. apply cmp_variance_join_r. Qed.

(** ** The identity substitution between two contexts

    When the variables of [Π] have the types the context [Φ] declares, a
    judgment of [Γ ,,, Φ] holds in [Γ ,,, Π] unchanged. *)
Definition ids_sub (Γ Φ Π : context) : Type :=
  wf_local Σ (Γ ,,, Π) × (#|Π| = #|Φ|) × on_free_vars_ctx xpred0 (Γ ,,, Φ) ×
  wf_local Σ (Γ ,,, Π ,,, lift_context #|Π| 0 Φ) ×
  subslet Σ (Γ ,,, Π) (List.map tRel (seq 0 #|Φ|)) (lift_context #|Π| 0 Φ).

Lemma ids_move_typing {Γ Φ Π t T} :
  ids_sub Γ Φ Π -> Σ ;;; Γ ,,, Φ |- t : T -> Σ ;;; Γ ,,, Π |- t : T.
Proof.
  intros [wfΠ [hl [_ [_ hsub]]]] ht.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := Φ) (Γ'' := Π) wfΠ ht) as tw.
  pose proof (substitution (Δ := []) hsub tw) as ts.
  cbn [subst_context fold_context_k List.rev List.length] in ts.
  rewrite hl in ts.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id t #|Φ| 0) as e1.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id T #|Φ| 0) as e2.
  rewrite Nat.add_0_r in e1, e2. rewrite e1 e2 in ts. exact ts.
Qed.

Lemma ids_move_conv {Γ Φ Π t t' T} :
  ids_sub Γ Φ Π -> convSpec0 typing Σ (Γ ,,, Φ) t t' T -> convSpec0 typing Σ (Γ ,,, Π) t t' T.
Proof.
  intros [wfΠ [hl [hcl [wf2 hsub]]]] ht.
  pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := Φ) (Γ'' := Π) wfΠ hcl ht) as tw.
  pose proof (substitution_convSpec0 (Δ := []) hsub wf2 tw) as ts.
  cbn [subst_context fold_context_k List.rev List.length] in ts.
  rewrite hl in ts.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id t #|Φ| 0) as e1.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id t' #|Φ| 0) as e1'.
  pose proof (PCUICErasureSimulation.subst_rels_lift_id T #|Φ| 0) as e2.
  rewrite Nat.add_0_r in e1, e1', e2. rewrite e1 e1' e2 in ts. exact ts.
Qed.

(** The predicate context of [p], seen from a context [Π] whose last
    variable has the type of the scrutinee variable of [p]. *)
Lemma pred_ctx_ids {Γ ci p Π mdecl idecl} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  wf_local Σ (Γ ,,, Π) ->
  let m := #|idecl.(ind_indices)| in
  let Rs := List.rev (List.map tRel (seq 1 m)) in
  #|Π| = S m ->
  Σ ;;; Γ ,,, Π |- tRel 0 : tInd ci.(ci_ind) p.(puinst) (List.map (lift0 (S m)) p.(pparams) ++ Rs) ->
  ids_sub Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) Π.
Proof.
  intros hd wpred cup hpc wfP wfU m Rs hlU tN'.
  set (PiP := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
  assert (hpl : #|p.(pcontext)| = S m) by (rewrite (All2_length hpc) ind_predicate_context_length; reflexivity).
  assert (hlP : #|PiP| = S m).
  { subst PiP. unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    rewrite map2_length; len; rewrite ?hpl ?ind_predicate_context_length //. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) tN') as [sX tX].
  destruct (PCUICAlphaAdmissible.inversion_tInd tX) as (md1 & id1 & _ & hd1 & _ & hX).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd) (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  set (p1 := rename_predicate (lift_renaming (S m) 0) p).
  assert (eP1 : case_predicate_context ci.(ci_ind) mdecl idecl p1 = lift_context (S m) 0 PiP).
  { rewrite -PCUICWeakeningConv.rename_context_lift_context. symmetry. exact (PCUICRenameTyp.rename_case_predicate_context (wfΣ := wfΣ) hd wpred). }
  assert (wf1 : wf_local Σ (Γ ,,, Π ,,, case_predicate_context ci.(ci_ind) mdecl idecl p1)).
  { rewrite eP1 -hlU. exact (weakening_wf_local (wfΣ := wfΣ) wfP wfU). }
  assert (epar : pparams p1 = List.map (lift0 (S m)) p.(pparams)).
  { subst p1. cbn. apply map_ext. intros x. now rewrite lift_rename. }
  rewrite -epar in hX tN'.
  pose proof (predicate_ctx_inst (ci := ci) (p := p1) (c := tRel 0) (indices := Rs) wfU hd
    (PCUICRenameConv.rename_wf_predicate _ _ _ _ wpred) cup wf1 hpc hX tN') as hci.
  pose proof (ctx_inst_subslet wf1 hci) as hsub.
  assert (es : ctx_inst_sub hci = tRel 0 :: List.map tRel (seq 1 m)).
  { pose proof (ctx_inst_length hci) as hn. rewrite context_assumptions_rev in hn.
    assert (hlD : #|case_predicate_context ci.(ci_ind) mdecl idecl p1| = S m).
    { rewrite eP1. len. }
    assert (hlR : #|Rs ++ [tRel 0]| = S m).
    { subst Rs. rewrite length_app List.length_rev length_map length_seq. cbn. lia. }
    assert (ha : assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p1)).
    { apply no_let_assumption_context. rewrite -hn hlR hlD. reflexivity. }
    pose proof (context_subst_assumption_context _ _ ha (eq_trans hlD (eq_sym hlR))) as c1.
    rewrite (context_subst_fun (ctx_inst_context_subst hci) c1).
    subst Rs. rewrite List.rev_app_distr List.rev_involutive. reflexivity. }
  rewrite es in hsub. rewrite eP1 in hsub, wf1.
  unfold ids_sub. rewrite hlU hlP.
  repeat split; [exact wfU|exact (wf_local_closed_context wfP)|exact wf1|exact hsub].
Qed.

(** ** The scrutinee variable of the upper predicate context, at the lower node

    In a context whose last variable has the image type at the upper
    instance, over the lifted image parameters and the index variables,
    that variable also has the lower type over the lifted parameters. *)
Lemma up_node_down {Γ Δ i mdecl idecl v u u' pars idx s s'} (X : list term) :
  declared_inductive Σ i mdecl idecl ->
  ind_cov i mdecl idecl = Some v ->
  ind_var i mdecl idecl = Some v ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|pars| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- tInd i u (pars ++ idx) : tSort s ->
  Σ ;;; Γ |- tInd i u' (ind_up_args mdecl idecl u u' (pars ++ idx)) : tSort s' ->
  wf_local Σ (Γ ,,, Δ) ->
  ctx_inst (typing Σ) (Γ ,,, Δ) (List.map (lift0 #|Δ|) (ind_up_pars mdecl idecl u u' pars) ++ X)
    (List.rev (ind_telescope mdecl idecl u')) ->
  ctx_inst (typing Σ) (Γ ,,, Δ) (List.map (lift0 #|Δ|) pars ++ X) (List.rev (ind_telescope mdecl idecl u))
  × Chain Σ (Γ ,,, Δ) (tInd i u' (List.map (lift0 #|Δ|) (ind_up_pars mdecl idecl u u' pars) ++ X))
      (tInd i u (List.map (lift0 #|Δ|) pars ++ X)).
Proof.
  intros hd hv hvar cmp cu cu' hlp tL tR wfΔ hA.
  set (m := #|idecl.(ind_indices)|). set (Rs := X).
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
  assert (hlpars : #|pars| = #|mdecl.(ind_params)|) by lia.
  assert (hup : #|ind_up_pars mdecl idecl u u' pars| = #|pars|)
    by (unfold ind_up_pars, ind_up_args; apply up_tel_length).
  assert (hl1 : #|List.map (lift0 #|Δ|) (ind_up_pars mdecl idecl u u' pars)| = #|mdecl.(ind_params)|)
    by (rewrite length_map hup; exact hlpars).
  assert (hl2 : #|List.map (lift0 #|Δ|) pars| = #|mdecl.(ind_params)|)
    by (rewrite length_map; exact hlpars).
  (* the lower node, weakened *)
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ tL) as tLw.
  cbn [lift] in tLw.
  destruct (PCUICAlphaAdmissible.inversion_tInd tLw) as (md1 & id1 & _ & hd1 & _ & hcL).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  destruct (ind_up_args_typed wfΣ hNorm hInj hd hv tR wfΔ hcL) as [tT hUA].
  pose proof (ind_args_chain_sym wfΣ hNorm hInj hd hvar tLw hUA) as hsym.
  rewrite map_app in hsym, hcL.
  assert (hl2' : #|List.map (lift0 #|Δ|) pars| = #|mdecl.(ind_params)|) by exact hl2.
  rewrite (ind_up_args_app u u' _ _ hv hl2') -(lift_ind_up_pars wfΣ u u' #|Δ| pars hd) in hsym.
  unfold ind_args_chain in hsym. rewrite etel in hsym.
  pose proof (args_chain_replace_tail _ _ _ _ _ _ _ _ Rs hsym) as hch.
  forward hch. { rewrite List.length_rev. exact hl1. }
  forward hch. { rewrite List.length_rev. exact hl2. }
  forward hch. { rewrite forallb_rev. exact (ind_cov_indices_other hv). }
  forward hch.
  { pose proof (ctx_inst_length hA) as hlA.
    rewrite context_assumptions_rev et context_assumptions_app !context_assumptions_subst_instance in hlA.
    rewrite length_app hl1 in hlA. rewrite List.length_rev. unfold Rs. lia. }
  rewrite -etel in hch.
  (* the lower parameters *)
  rewrite et in hcL. unfold app_context in hcL. rewrite List.rev_app_distr in hcL.
  destruct (ctx_inst_app_inv hcL) as [hp _].
  rewrite context_assumptions_rev context_assumptions_subst_instance hnp in hp.
  rewrite (firstn_app_exact _ _ _ (eq_sym hl2)) in hp.
  pose proof (ind_walk_retype wfΣ hNorm hInj wfΔ hd hnp cu' cu hl1 hl2
    (node_sort_chain wfΣ hNorm hInj (idx := Rs) (idx' := Rs) hl1 hl2 hnp hni hA hch)
    (node_arity_chain wfΣ hNorm hInj (idx := Rs) (idx' := Rs) hl1 hl2 hnp hni hA hch)
    (ind_cov_indices_fields_ok hv) hp hA) as hY.
  pose proof (type_Ind _ _ _ _ _ _ _ wfΔ hd cu hY) as tY.
  assert (eupA : ind_up_args mdecl idecl u u' (List.map (lift0 #|Δ|) pars ++ Rs)
            = List.map (lift0 #|Δ|) (ind_up_pars mdecl idecl u u' pars) ++ Rs).
  { rewrite (ind_up_args_app u u' _ Rs hv hl2) (lift_ind_up_pars wfΣ u u' #|Δ| pars hd). reflexivity. }
  rewrite -eupA in hA.
  pose proof (type_Ind _ _ _ _ _ _ _ wfΔ hd cu' hA) as tA.
  split; [exact hY|].
  rewrite -eupA.
  exact (chain_sym (ind_up_nodes_chain wfΣ hNorm hInj hd hvar cmp tY tA)).
Qed.

Lemma up_ctx_rel_down {Γ Δ i mdecl idecl v u u' pars idx s s'} :
  declared_inductive Σ i mdecl idecl ->
  ind_cov i mdecl idecl = Some v ->
  ind_var i mdecl idecl = Some v ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|pars| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- tInd i u (pars ++ idx) : tSort s ->
  Σ ;;; Γ |- tInd i u' (ind_up_args mdecl idecl u u' (pars ++ idx)) : tSort s' ->
  let m := #|idecl.(ind_indices)| in
  let Rs := List.rev (List.map tRel (seq 1 m)) in
  #|Δ| = S m ->
  wf_local Σ (Γ ,,, Δ) ->
  Σ ;;; Γ ,,, Δ |- tRel 0 : tInd i u' (List.map (lift0 (S m)) (ind_up_pars mdecl idecl u u' pars) ++ Rs) ->
  Σ ;;; Γ ,,, Δ |- tRel 0 : tInd i u (List.map (lift0 (S m)) pars ++ Rs).
Proof.
  intros hd hv hvar cmp cu cu' hlp tL tR m Rs hΔ wfΔ hrel.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hrel) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md2 & id2 & _ & hd2 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e2 e3]. subst md2 id2.
  rewrite -hΔ in hA, hrel |- *.
  destruct (up_node_down Rs hd hv hvar cmp cu cu' hlp tL tR wfΔ hA) as [_ ch].
  exact (chain_retype wfΣ ch hrel).
Qed.

(** ** The predicate of the match at the upper header *)

(** The predicate [p] re-headed at the instance [u']: the parameters are
    the images of the parameters, everything else is unchanged. *)
Definition case_up_predicate (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
    (u' : Instance.t) (p : predicate term) : predicate term :=
  {| pparams := ind_up_pars mdecl idecl p.(puinst) u' p.(pparams);
     pindices := p.(pindices);
     psort := p.(psort);
     puinst := u';
     pcontext := p.(pcontext);
     preturn := p.(preturn) |}.

Lemma case_up_predicate_typed {Γ ci p c brs T mdecl idecl v u' s'} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  cmp_universe_instance_variance (eq_universe Σ) v p.(puinst) u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl p.(puinst) u' (p.(pparams) ++ p.(pindices))) : tSort s' ->
  let p3 := case_up_predicate mdecl idecl u' p in
  ids_sub Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) (case_predicate_context ci.(ci_ind) mdecl idecl p3)
  × case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p3 p.(psort) mdecl idecl p3.(pindices)
      (case_predicate_context ci.(ci_ind) mdecl idecl p3)
  × (Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p3 |- p.(preturn) : tSort p.(psort))
  × (Σ ;;; Γ |- c : tInd ci.(ci_ind) u' (p3.(pparams) ++ p.(pindices))).
Proof.
  intros hd hv hvar hM cmp tR p3.
  pose proof (typing_wf_local hM) as wfΓ.
  destruct (PCUICAlphaCase.inversion_tCase hM) as (md0 & id0 & idx & ps & hd0 & hpr & hc & hside & hb & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps].
  subst idx ps.
  pose proof (declared_minductive_ind_npars (wfΣ := wfΣ) hd.p1) as hnpars.
  pose proof (wf_predicate_length_pars wpred) as hlp.
  pose proof (cov_tel_no_let _ _ _ _ hv) as hnl0.
  rewrite context_assumptions_rev context_assumptions_app length_app in hnl0.
  pose proof (context_assumptions_length_bound mdecl.(ind_params)) as bp.
  pose proof (context_assumptions_length_bound idecl.(ind_indices)) as bi.
  assert (hlpars : #|p.(pparams)| = #|mdecl.(ind_params)|) by lia.
  clear hnl0 bp bi.
  assert (hup : #|ind_up_pars mdecl idecl p.(puinst) u' p.(pparams)| = #|p.(pparams)|)
    by (unfold ind_up_pars, ind_up_args; apply up_tel_length).
  pose proof (ind_up_args_app p.(puinst) u' _ p.(pindices) hv hlpars) as eA.
  destruct (PCUICAlphaAdmissible.inversion_tInd tR) as (md1 & id1 & _ & hd1 & cu' & hci3).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e0 e1]. subst md1 id1.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sL tL].
  destruct (case_down_predicate_context_typed wfΣ (u' := u') (p := p) hd hv wfΓ cu' hci3 hpc) as [wfU hrel3].
  assert (efn : firstn mdecl.(ind_npars) (ind_up_args mdecl idecl p.(puinst) u' (p.(pparams) ++ p.(pindices)))
          = ind_up_pars mdecl idecl p.(puinst) u' p.(pparams)).
  { rewrite eA. apply firstn_app_exact. rewrite hup. symmetry. exact hlp. }
  assert (eP : case_predicate_context ci.(ci_ind) mdecl idecl
                 (case_down_predicate ci mdecl u' u'
                    (ind_up_args mdecl idecl p.(puinst) u' (p.(pparams) ++ p.(pindices))) p)
             = case_predicate_context ci.(ci_ind) mdecl idecl p3).
  { unfold case_predicate_context, case_down_predicate, p3, case_up_predicate.
    cbn [pparams puinst pcontext]. rewrite efn. reflexivity. }
  rewrite eP in wfU, hrel3. rewrite efn in hrel3.
  assert (hlU : #|case_predicate_context ci.(ci_ind) mdecl idecl p3| = S #|idecl.(ind_indices)|).
  { unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
    cbn [pcontext p3 case_up_predicate].
    rewrite map2_length; len; rewrite ?(All2_length hpc) ?ind_predicate_context_length //. }
  pose proof (up_ctx_rel_down hd hv hvar cmp cup cu' hlp tL tR hlU wfU hrel3) as hrel1.
  pose proof (pred_ctx_ids hd wpred cup hpc wfP wfU hlU hrel1) as hids.
  split; [exact hids|]. split; [|split].
  - constructor; try assumption; try reflexivity.
    + split; [cbn; rewrite hup; exact hlp|exact (proj2 wpred)].
    + cbn [pparams pindices puinst p3 case_up_predicate]. rewrite -eA. exact hci3.
  - exact (ids_move_typing hids hpr).
  - cbn [pparams p3 case_up_predicate]. rewrite -eA.
    exact (chain_retype wfΣ (ind_up_nodes_chain wfΣ hNorm hInj hd hvar cmp tL tR) hc).
Qed.

(** ** The branches of the match at the upper header

    A branch of the original match is typed, unchanged, in the branch
    context of the re-headed predicate.  The constructor at the upper
    instance over the variables of that context is typed at the lower
    node, where it is convertible to the constructor at the lower
    instance over the same fields ([ctor_node_align]); the lower branch,
    instantiated at these fields, is the branch itself. *)
Lemma case_up_branch_typed {Γ ci p c brs T mdecl idecl v u' s' k cdecl br} :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  cmp_universe_instance_variance (eq_universe Σ) v p.(puinst) u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl p.(puinst) u' (p.(pparams) ++ p.(pindices))) : tSort s' ->
  nth_error brs k = Some br ->
  let p3 := case_up_predicate mdecl idecl u' p in
  let brty := case_branch_type ci.(ci_ind) mdecl idecl p3 br
                (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p3) p3) k cdecl in
  wf_local Σ (Γ ,,, brty.1) ×
  (Σ ;;; Γ ,,, brty.1 |- br.(bbody) : brty.2) ×
  (Σ ;;; Γ ,,, brty.1 |- brty.2 : tSort p.(psort)) ×
  (brty.1 = inst_case_branch_context p3 br) ×
  ctx_inst (typing Σ) (Γ ,,, brty.1)
    (List.map (lift0 #|cdecl.(cstr_args)|) p.(pparams) ++ List.rev (List.map tRel (seq 0 #|cdecl.(cstr_args)|)))
    (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))).
Proof.
  intros hdc hv hvar hL cmp tR0 hbr p3 brty.
  pose proof hdc.p1 as hd.
  pose proof (typing_wf_local hL) as wfΓ.
  destruct (case_up_predicate_typed hd hv hvar hL cmp tR0) as [hids [hsd [hretd hscr3]]].
  fold p3 in hids, hsd, hretd, hscr3.
  destruct (PCUICAlphaCase.inversion_tCase hL) as (md0 & id0 & idx' & ps & hd0 & hret & hscr & hside & hbrs & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps].
  pose proof hsd as [_ wpred3 cu' wfP3 _ _ _ hinst3 _ _ _ _].
  destruct hbrs as [wfb hbt].
  destruct (All2i_nth_error hbt hdc.p2 hbr) as [alpha [wfBL [hbodyL hsortL]]].
  set (u := p.(puinst)) in *.
  set (pars := p3.(pparams)) in *.
  assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  pose proof (wf_predicate_length_pars wpred) as hlp1.
  assert (hlp : #|pars| = mdecl.(ind_npars)) by exact (wf_predicate_length_pars wpred3).
  assert (hpars : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u' mdecl.(ind_params)))).
  { pose proof hinst3 as h. rewrite rev_ind_telescope in h.
    destruct (ctx_inst_app_inv h) as [dom _].
    rewrite PCUICUnivSubst.rev_subst_instance.
    rewrite context_assumptions_subst_instance context_assumptions_rev -hnp in dom.
    rewrite (firstn_app_exact _ _ _ (eq_sym hlp)) in dom. exact dom. }
  destruct (cov_facts hdc hv) as [_ [_ hca]].
  set (q := #|cdecl.(cstr_args)|) in *.
  assert (eqb : #|br.(bcontext)| = q).
  { rewrite (All2_length alpha). apply cstr_branch_context_length. }
  assert (eD : brty.1 = inst_case_context pars u' br.(bcontext)).
  { exact (PCUICRenameTyp.case_branch_context_eq (p := p3) (br := br) alpha). }
  assert (wfD : wf_local Σ (Γ ,,, brty.1)).
  { rewrite eD.
    refine (PCUICAlphaCase.wf_local_alpha_app (wfΣ := wfΣ) _
      (PCUICConstructorObserver.declared_observer_branch_context (wfΣ := wfΣ) wfΓ hdc cu' hpars)).
    apply PCUICRenameTyp.inst_case_context_alpha. now symmetry. }
  assert (hlD : #|brty.1| = q).
  { rewrite eD /inst_case_context. len. }
  pose proof (PCUICConstructorObserver.declared_observer_constructor_with_lets (wfΣ := wfΣ) wfΓ hdc cu' hpars) as tC0.
  assert (aD : eq_context_upto_names (inst_case_context pars u' (cstr_branch_context ci mdecl cdecl)) brty.1).
  { rewrite eD. apply PCUICRenameTyp.inst_case_context_alpha. now symmetry. }
  assert (aDD : eq_context_upto_names (Γ ,,, inst_case_context pars u' (cstr_branch_context ci mdecl cdecl)) (Γ ,,, brty.1))
    by (apply All2_app; [exact aD|apply PCUICAlphaCase.eq_context_upto_names_refl]).
  pose proof (PCUICProofSubstitution.typing_alpha_context aDD wfD tC0) as tC.
  clear tC0.
  pose proof (weakening Σ Γ brty.1 _ _ wfΣ wfD hL) as hLw.
  rewrite hlD in hLw. cbn [lift] in hLw.
  set (pL := map_predicate_k id (lift q) 0 p) in hLw.
  set (brsL := map_branches_k (lift q) id 0 brs) in hLw.
  destruct (PCUICAlphaCase.inversion_tCase hLw) as (md2 & id2 & idxL & psL & hd2 & hretL & hscrL & hsideL & hbrsL & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [e0 e1]. subst md2 id2.
  pose proof hsideL as [enpL wpredL cupL wfPL hpcL halL hrelL hinstL hcofL hnetaL hidxL hpsL].
  destruct hbrsL as [wfbL hbtL].
  assert (hbrL : nth_error brsL k = Some (map_branch_k (lift q) id 0 br)).
  { subst brsL. unfold map_branches_k. rewrite nth_error_map hbr. reflexivity. }
  destruct (All2i_nth_error hbtL hdc.p2 hbrL) as [alphaL [wfBLL [hbodyLL hsortLL]]].
  change #|cstr_args cdecl| with q in tC.
  pose proof (wf_predicate_length_pars wpredL) as hlppL.
  set (cidx := List.map (subst (List.rev pars) q) (List.map (expand_lets_k (ind_params mdecl)@[u'] q) (cstr_indices cdecl)@[u'])) in *.
  set (cfs := to_extended_list (cstr_args cdecl)) in *.
  set (tCt := tConstruct ci.(ci_ind) k u' (List.map (lift0 q) pars ++ cfs)) in *.
  (* the upper constructor at the lower node *)
  destruct (annotated_typing_boundary (wfΣ := wfΣ) tC) as [sA tA].
  destruct (PCUICAlphaAdmissible.inversion_tInd tA) as (md5 & id5 & _ & hd5 & _ & hA).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd5)) as [e5 e6]. subst md5 id5.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hscr) as [sL tL].
  subst idx'.
  pose proof (up_node_down (Δ := brty.1) cidx hd hv hvar cmp cup cu' hlp1 tL tR0 wfD) as hnd.
  rewrite hlD in hnd.
  destruct (hnd hA) as [hcI ch]. clear hnd.
  pose proof (chain_retype wfΣ ch tC) as hU.
  assert (hparsL : #|pparams pL| = context_assumptions mdecl.(ind_params)) by exact (eq_trans hlppL hnp).
  assert (hparsL3 : #|List.map (lift0 q) pars| = context_assumptions mdecl.(ind_params))
    by (rewrite length_map hlp; exact hnp).
  assert (hle : context_assumptions mdecl.(ind_params) <= #|List.map (lift0 q) pars ++ cfs|)
    by (rewrite length_app; lia).
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.ctor_node_align wfΣ hNorm hInj hdc
    (pars' := pparams pL) (idx' := cidx) hparsL hle hU) as [hconvU [hC' hall]].
  rewrite (skipn_all_app_eq _ _ _ (eq_sym hparsL3)) in hconvU, hC', hall.
  set (nidx := cstr_node_indices ci.(ci_ind) mdecl cdecl (puinst pL) (pparams pL ++ cfs)) in *.
  destruct (PCUICAlphaAdmissible.inversion_tConstruct hC') as (md4 & id4 & cd4 & _ & hdc4 & _ & hi').
  destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) hdc) (declared_constructor_to_gen (wfΣ := wfΣ) hdc4)) as [e2 [e3 e4]].
  subst md4 id4 cd4.
  assert (he : cstr_node_type ci.(ci_ind) mdecl cdecl (puinst pL) (pparams pL ++ cfs)
               = tInd ci.(ci_ind) (puinst pL) (pparams pL ++ nidx)).
  { unfold cstr_node_type. rewrite (firstn_app_exact _ _ _ (eq_sym hparsL)). reflexivity. }
  destruct (PCUICBranchInstantiation.case_branch_substitution (wfΣ := wfΣ) hparsL alphaL hi' he wfBLL) as [sb [sp [hfull [hparams [hbs hsub]]]]].
  pose proof (PCUICBranchInstantiation.cstr_node_type_parameters hparsL hi' he) as [hfirst hidx2].
  pose proof (PCUICBranchInstantiation.case_branch_type_subst (id := idecl) (i := k) alphaL hfirst hidx2 hfull hparams hbs) as hres.
  pose proof (substitution (Δ := []) hsub hbodyLL) as hredty.
  change (Σ ;;; Γ ,,, brty.1 |- subst0 sb (bbody (map_branch_k (lift q) id 0 br)) :
    subst0 sb (case_branch_type ci.(ci_ind) mdecl idecl pL (map_branch_k (lift q) id 0 br)
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl pL) pL) k cdecl).2) in hredty.
  rewrite hres in hredty.
  assert (hassA : assumption_context (cstr_args cdecl)) by (apply PCUICFieldRetyping.no_let_assumption_context; exact hca).
  assert (eext : cfs = List.rev (List.map tRel (seq 0 q))).
  { unfold cfs. rewrite -(List.rev_involutive (to_extended_list (cstr_args cdecl))).
    rewrite (PCUICConstructorObserver.observer_variables_idsn _ hassA). apply rev_idsn_seq. }
  assert (hlcfs : #|cfs| = q).
  { rewrite eext List.length_rev List.length_map length_seq. reflexivity. }
  rewrite (skipn_all_app_eq _ _ _ (eq_sym hparsL)) in hbs.
  assert (hsb : sb = List.rev cfs).
  { pose proof (context_subst_length hbs) as l1.
    pose proof (context_subst_assumptions_length hbs) as l2.
    assert (hlD2 : #|case_branch_context ci.(ci_ind) mdecl pL (forget_types (bcontext (map_branch_k (lift q) id 0 br))) cdecl| = q).
    { rewrite (PCUICRenameTyp.case_branch_context_eq alphaL) /inst_case_branch_context /inst_case_context. len. }
    assert (ha : assumption_context (case_branch_context ci.(ci_ind) mdecl pL (forget_types (bcontext (map_branch_k (lift q) id 0 br))) cdecl)).
    { apply PCUICFieldRetyping.no_let_assumption_context. rewrite l2 hlD2. exact hlcfs. }
    pose proof (context_subst_assumption_context _ _ ha (eq_trans hlD2 (eq_sym hlcfs))) as c1.
    exact (context_subst_fun hbs c1). }
  assert (ebody : br.(bbody) = subst0 sb (bbody (map_branch_k (lift q) id 0 br))).
  { rewrite hsb eext List.rev_involutive. cbn [bbody map_branch_k]. rewrite eqb.
    symmetry. exact (PCUICErasureSimulation.subst_rels_lift_id br.(bbody) q 0). }
  rewrite -ebody in hredty.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hC') as [sN tN].
  destruct (PCUICAlphaAdmissible.inversion_tInd tN) as (md6 & id6 & _ & hd6 & _ & hcN).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd6)) as [e7 e8]. subst md6 id6.
  assert (lcidx : #|cidx| = #|ind_indices idecl|).
  { pose proof (ctx_inst_length hcI) as l. rewrite context_assumptions_rev in l. unfold ind_telescope in l.
    pose proof (PCUICCovariantPush.cov_tel_no_let _ _ _ _ hv) as l2. rewrite context_assumptions_rev in l2.
    pose proof (context_assumptions_length_bound (ind_params mdecl)).
    pose proof (context_assumptions_length_bound (ind_indices idecl)).
    len in l. len in l2. rewrite hlp1 hnp in l. rewrite /app_context context_assumptions_app in l l2. lia. }
  assert (hlpc : #|pcontext p| = S #|cidx|).
  { pose proof (Forall2_length (proj2 wpred)) as l3. unfold forget_types in l3.
    rewrite List.length_map in l3. cbn in l3. lia. }
  assert (epsL : psL = psort p) by (rewrite -hpsL; reflexivity).
  subst psL. subst ps. subst idxL.
  pose proof (wf_local_closed_context wfD) as hcl.
  pose proof (case_type_index_conv wfΣ (Γ := Γ ,,, brty.1) hd hretL hsideL hcI hcN hU hC' hall hconvU) as hX1.
  assert (hX2 : convSpec0 typing Σ (Γ ,,, brty.1)
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl pL) pL cidx tCt)
      (subst0 (tCt :: List.rev cidx) (lift q #|pcontext p| (preturn p))) (tSort (psort p))).
  { pose proof (side_reindex hsideL hcI) as hs1.
    assert (hi : ctx_inst (typing Σ) (Γ ,,, brty.1) (cidx ++ [tCt])
                   (List.rev (case_predicate_context ci.(ci_ind) mdecl idecl pL))).
    { exact (predicate_ctx_inst (ci := ci) (p := pL) (c := tCt) (indices := cidx)
        wfD hd wpredL cupL wfPL hpcL hcI hU). }
    assert (hτ : context_subst (case_predicate_context ci.(ci_ind) mdecl idecl pL) (cidx ++ [tCt]) (tCt :: List.rev cidx)).
    { pose proof (ctx_inst_length hi) as hn. rewrite context_assumptions_rev in hn.
      assert (hlP : #|case_predicate_context ci.(ci_ind) mdecl idecl pL| = #|cidx ++ [tCt]|).
      { rewrite (case_predicate_context_length (ci := ci) wpredL) length_app. cbn. rewrite hlpc. lia. }
      assert (ha : assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl pL)).
      { apply PCUICFieldRetyping.no_let_assumption_context. rewrite -hn -hlP. reflexivity. }
      pose proof (context_subst_assumption_context _ _ ha hlP) as c1.
      rewrite List.rev_app_distr in c1. exact c1. }
    pose proof (case_type_beta (wfΣ := wfΣ) (Γ := Γ ,,, brty.1) (ci := ci) (p := pred_reindex pL cidx)
      (c := tCt) (indices := cidx) (ps := psort p) hd hretL hs1 hU hτ) as h.
    unfold pL in h. cbn [pred_reindex preturn map_predicate_k] in h. rewrite Nat.add_0_r in h.
    exact h. }
  assert (tC2 : Σ ;;; Γ ,,, brty.1 |- tCt : tInd ci.(ci_ind) p3.(puinst) (List.map (lift0 #|brty.1|) p3.(pparams) ++ cidx))
    by (rewrite hlD; exact tC).
  assert (hlpc3 : #|pcontext p3| = S #|cidx|) by exact hlpc.
  pose proof (case_type_lift_beta wfΣ (Δ := brty.1) hd hsd hretd wfD hlpc3 tC2) as hY.
  rewrite hlD in hY.
  assert (ebr : brty.2 = mkApps (lift0 q (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p3) p3))
                 (app_spine (lift_context q 0 (case_predicate_context ci.(ci_ind) mdecl idecl p3))
                    (Sort.super (psort p)) (tSort (psort p)) (cidx ++ [tCt]))).
  { subst brty. unfold case_branch_type, case_branch_type_gen. reflexivity. }
  assert (hconv : convSpec0 typing Σ (Γ ,,, brty.1) brty.2
                    (case_type (case_predicate_context ci.(ci_ind) mdecl idecl pL) pL nidx
                       (tConstruct ci.(ci_ind) k (puinst pL) (pparams pL ++ cfs))) (tSort (psort p))).
  { rewrite ebr. eapply conv_Trans; [exact hcl|exact hY|].
    eapply conv_Trans; [exact hcl|apply conv_Sym; exact hX2|]. exact hX1. }
  split; [exact wfD|]. split; [|split; [|split]].
  - eapply type_Conv; [exact hredty| exact (conv_typing wfΣ _ _ _ _ hconv).1 |]. apply conv_Sym. exact hconv.
  - exact (conv_typing wfΣ _ _ _ _ hconv).1.
  - exact eD.
  - rewrite -eext. exact hi'.
Qed.

(** A substitution for the fields transports a conversion out of a branch
    context ([case_down_branch_conv] at arbitrary fields). *)
Lemma branch_conv_subst {Γ ci k mdecl idecl cdecl u pars p br b b' ty} (cfs : list term) :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  #|p.(pparams)| = mdecl.(ind_npars) ->
  let q := #|cdecl.(cstr_args)| in
  let Φ := inst_case_context pars u br.(bcontext) in
  #|cfs| = q ->
  wf_local Σ (Γ ,,, Φ) ->
  wf_local Σ (Γ ,,, inst_case_branch_context p br) ->
  ctx_inst (typing Σ) (Γ ,,, Φ) (List.map (lift0 q) p.(pparams) ++ cfs)
    (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))) ->
  convSpec0 typing Σ (Γ ,,, inst_case_branch_context p br) b b' ty ->
  convSpec0 typing Σ (Γ ,,, Φ) (subst0 (List.rev cfs) (lift q q b)) (subst0 (List.rev cfs) (lift q q b'))
    (subst0 (List.rev cfs) (lift q q ty)).
Proof.
  intros hdc alpha hlp q Φ hlcfs wfD wfB hi' cv.
  pose proof hdc.p1 as hd.
  assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  assert (eqb : #|br.(bcontext)| = q).
  { rewrite (All2_length alpha). apply cstr_branch_context_length. }
  assert (hlD : #|Φ| = q) by (subst Φ; rewrite /inst_case_context; len).
  set (pL := map_predicate_k id (lift q) 0 p).
  assert (hparsL : #|pparams pL| = context_assumptions mdecl.(ind_params)).
  { subst pL. cbn [pparams map_predicate_k]. rewrite List.length_map. exact (eq_trans hlp hnp). }
  assert (eΔ : inst_case_branch_context pL br = lift_context q 0 (inst_case_branch_context p br)).
  { unfold inst_case_branch_context. subst pL. cbn [pparams puinst map_predicate_k]. symmetry.
    apply PCUICConstructorObserver.observer_lift_inst_case_context.
    rewrite hlp (PCUICClosedConv.closedn_ctx_alpha alpha).
    exact (PCUICClosedTyp.closed_cstr_branch_context_npars hdc). }
  assert (hlB : #|inst_case_branch_context p br| = q) by (rewrite inst_case_branch_context_length; exact eqb).
  assert (wfBL : wf_local Σ (Γ ,,, Φ ,,, case_branch_context ci.(ci_ind) mdecl pL (forget_types br.(bcontext)) cdecl)).
  { rewrite (PCUICRenameTyp.case_branch_context_eq alpha) eΔ -hlD. exact (weakening_wf_local (wfΣ := wfΣ) wfB wfD). }
  set (nidx := cstr_node_indices ci.(ci_ind) mdecl cdecl (puinst pL) (pparams pL ++ cfs)).
  assert (he : cstr_node_type ci.(ci_ind) mdecl cdecl (puinst pL) (pparams pL ++ cfs)
               = tInd ci.(ci_ind) (puinst pL) (pparams pL ++ nidx)).
  { unfold cstr_node_type. rewrite (firstn_app_exact _ _ _ (eq_sym hparsL)). reflexivity. }
  change (ctx_inst (typing Σ) (Γ ,,, Φ) (pparams pL ++ cfs)
    (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl (puinst pL)))) in hi'.
  destruct (PCUICBranchInstantiation.case_branch_substitution (wfΣ := wfΣ) hparsL alpha hi' he wfBL)
    as [sb [sp [hfull [hparams [hbs hsub]]]]].
  rewrite (skipn_all_app_eq _ _ _ (eq_sym hparsL)) in hbs.
  assert (hsb : sb = List.rev cfs).
  { pose proof (context_subst_length hbs) as l1.
    pose proof (context_subst_assumptions_length hbs) as l2.
    assert (hlD2 : #|case_branch_context ci.(ci_ind) mdecl pL (forget_types (bcontext br)) cdecl| = q).
    { rewrite (PCUICRenameTyp.case_branch_context_eq alpha) /inst_case_branch_context /inst_case_context. len. }
    assert (ha : assumption_context (case_branch_context ci.(ci_ind) mdecl pL (forget_types (bcontext br)) cdecl)).
    { apply PCUICFieldRetyping.no_let_assumption_context. rewrite l2 hlD2. exact hlcfs. }
    pose proof (context_subst_assumption_context _ _ ha (eq_trans hlD2 (eq_sym hlcfs))) as c1.
    exact (context_subst_fun hbs c1). }
  pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := Γ) (Γ' := inst_case_branch_context p br) (Γ'' := Φ) wfD
    (wf_local_closed_context wfB) cv) as tw.
  rewrite hlD hlB -eΔ -(PCUICRenameTyp.case_branch_context_eq (ci := ci) (mdecl := mdecl) (cdecl := cdecl) alpha) in tw.
  pose proof (substitution_convSpec0 (Δ := []) hsub wfBL tw) as ts.
  cbn [subst_context fold_context_k List.rev List.length app_context] in ts.
  rewrite hsb in ts. exact ts.
Qed.

(** ** The match at the upper header is typed *)

Lemma All2i_nth_both {X Y : Type} (P Q : nat -> X -> Y -> Type) :
  forall n l l', All2i P n l l' ->
  (forall i a b, nth_error l i = Some a -> nth_error l' i = Some b -> P (n + i)%nat a b -> Q (n + i)%nat a b) ->
  All2i Q n l l'.
Proof.
  intros n l l' h. induction h as [|n x y l r hp h IH]; intros H; constructor.
  - pose proof (H 0 x y eq_refl eq_refl) as H0. rewrite Nat.add_0_r in H0. exact (H0 hp).
  - apply IH. intros i a b ha hb hq. pose proof (H (S i) a b ha hb) as H1.
    rewrite Nat.add_succ_r in H1. exact (H1 hq).
Qed.

(** The type of a match is its return type at the indices and the scrutinee. *)
Lemma case_type_beta_std {Γ ci p c ps mdecl idecl v} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl p.(pindices)
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  convSpec0 typing Σ Γ
    (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p p.(pindices) c)
    (subst0 (c :: List.rev p.(pindices)) p.(preturn)) (tSort ps).
Proof.
  intros hd hv hret hside hc.
  pose proof (typing_wf_local hc) as wfΓ.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps].
  assert (hnp := declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
  pose proof (wf_predicate_length_pars wpred) as hlp.
  assert (lcidx : #|p.(pindices)| = #|ind_indices idecl|).
  { pose proof (ctx_inst_length hinst) as l. rewrite context_assumptions_rev in l. unfold ind_telescope in l.
    pose proof (PCUICCovariantPush.cov_tel_no_let _ _ _ _ hv) as l2. rewrite context_assumptions_rev in l2.
    pose proof (context_assumptions_length_bound (ind_params mdecl)).
    pose proof (context_assumptions_length_bound (ind_indices idecl)).
    len in l. len in l2. rewrite hlp hnp in l. rewrite /app_context context_assumptions_app in l l2. lia. }
  assert (hlpc : #|pcontext p| = S #|p.(pindices)|).
  { pose proof (Forall2_length (proj2 wpred)) as l3. unfold forget_types in l3.
    rewrite List.length_map in l3. cbn in l3. lia. }
  assert (hi : ctx_inst (typing Σ) Γ (p.(pindices) ++ [c])
                 (List.rev (case_predicate_context ci.(ci_ind) mdecl idecl p))).
  { exact (predicate_ctx_inst (ci := ci) (p := p) (c := c) (indices := p.(pindices))
      wfΓ hd wpred cup wfP hpc hinst hc). }
  assert (hτ : context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p) (p.(pindices) ++ [c])
                 (c :: List.rev p.(pindices))).
  { pose proof (ctx_inst_length hi) as hn. rewrite context_assumptions_rev in hn.
    assert (hlP : #|case_predicate_context ci.(ci_ind) mdecl idecl p| = #|p.(pindices) ++ [c]|).
    { rewrite (case_predicate_context_length (ci := ci) wpred) length_app. cbn. rewrite hlpc. lia. }
    assert (ha : assumption_context (case_predicate_context ci.(ci_ind) mdecl idecl p)).
    { apply PCUICFieldRetyping.no_let_assumption_context. rewrite -hn -hlP. reflexivity. }
    pose proof (context_subst_assumption_context _ _ ha hlP) as c1.
    rewrite List.rev_app_distr in c1. exact c1. }
  exact (case_type_beta (wfΣ := wfΣ) (ci := ci) (p := p) (c := c) (indices := p.(pindices)) hd hret hside hc hτ).
Qed.

Theorem case_up_typed {Γ ci p c brs T mdecl idecl v u' s'} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  cmp_universe_instance_variance (eq_universe Σ) v p.(puinst) u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl p.(puinst) u' (p.(pparams) ++ p.(pindices))) : tSort s' ->
  Σ ;;; Γ |- tCase ci (case_up_predicate mdecl idecl u' p) c brs : T.
Proof.
  intros hd hv hvar hL cmp tR.
  pose proof (typing_wf_local hL) as wfΓ.
  destruct (case_up_predicate_typed hd hv hvar hL cmp tR) as [hids [hsd [hretd hscr3]]].
  set (p3 := case_up_predicate mdecl idecl u' p) in *.
  destruct (PCUICAlphaCase.inversion_tCase hL) as (md0 & id0 & idx' & ps & hd0 & hret & hscr & hside & hbrs & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps].
  subst idx' ps.
  assert (hbd : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p3 (psort p) mdecl idecl
                  (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p3) p3) brs).
  { destruct hbrs as [wfb hbt]. constructor; [exact wfb|].
    eapply All2i_nth_both; [exact hbt|].
    intros k cd br hk hb [alpha _]. cbn [Nat.add] in *.
    assert (hdc : declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cd) by (split; [exact hd|exact hk]).
    destruct (case_up_branch_typed hdc hv hvar hL cmp tR hb) as [w [tb [ts _]]].
    split; [exact alpha|]. split; [exact w|]. split; [exact tb|exact ts]. }
  assert (hscr3' : Σ ;;; Γ |- c : tInd ci.(ci_ind) p3.(puinst) (p3.(pparams) ++ p3.(pindices))) by exact hscr3.
  pose proof (case_type_sorting (wfΣ := wfΣ) hd hretd hsd hscr3') as hctd.
  assert (tRd : Σ ;;; Γ |- tCase ci p3 c brs
                  : case_type (case_predicate_context ci.(ci_ind) mdecl idecl p3) p3 p3.(pindices) c).
  { eapply type_Case; [exact hd|exact hretd|exact hscr3'|exact hsd|exact hbd|exact hctd]. }
  assert (tM1 : Σ ;;; Γ |- tCase ci p c brs
                  : case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p p.(pindices) c).
  { eapply type_Case; [exact hd|exact hret|exact hscr|exact hside|exact hbrs|exact hct]. }
  pose proof (typing_unique wfΣ _ _ _ _ tM1 hL) as ch.
  pose proof (case_type_beta_std hd hv hret hside hscr) as h1.
  pose proof (case_type_beta_std hd hv hretd hsd hscr3') as h3.
  pose proof (wf_local_closed_context wfΓ) as hcl.
  refine (chain_retype wfΣ ch _).
  eapply type_Conv; [exact tRd|exact hct|].
  eapply conv_Trans; [exact hcl|exact h3|]. apply conv_Sym. exact h1.
Qed.

(** ** The header move, without a direction

    Two stuck matches on the same scrutinee whose instances are related by
    the variance are compared through a third match, re-headed at the join
    of the two instances: the left match is below it by [header_move_up_up]
    and it is above the right match by [header_move_down_up]. *)

Lemma case_up_branch_conv {Γ ci p c brs T mdecl idecl v u' s' k cdecl br b b' ty} :
  declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  cmp_universe_instance_variance (eq_universe Σ) v p.(puinst) u' ->
  Σ ;;; Γ |- tInd ci.(ci_ind) u' (ind_up_args mdecl idecl p.(puinst) u' (p.(pparams) ++ p.(pindices))) : tSort s' ->
  nth_error brs k = Some br ->
  convSpec0 typing Σ (Γ ,,, inst_case_branch_context p br) b b' ty ->
  convSpec0 typing Σ (Γ ,,, inst_case_branch_context (case_up_predicate mdecl idecl u' p) br) b b' ty.
Proof.
  intros hdc hv hvar hL cmp tR hbr cv.
  pose proof hdc.p1 as hd.
  destruct (case_up_branch_typed hdc hv hvar hL cmp tR hbr) as [wfD [_ [_ [eD hi']]]].
  cbv zeta in wfD, eD, hi'. rewrite eD in wfD, hi'.
  destruct (PCUICAlphaCase.inversion_tCase hL) as (md0 & id0 & idx' & ps & hd0 & hret & hscr & hside & hbrs & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps].
  destruct hbrs as [wfb hbt].
  destruct (All2i_nth_error hbt hdc.p2 hbr) as [alpha [wfBL _]].
  assert (e1 : (case_branch_type ci.(ci_ind) mdecl idecl p br
                 (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) k cdecl).1
               = inst_case_branch_context p br).
  { exact (PCUICRenameTyp.case_branch_context_eq (p := p) (br := br) alpha). }
  cbn [Nat.add] in wfBL. rewrite e1 in wfBL.
  set (q := #|cdecl.(cstr_args)|) in *.
  assert (hlen : #|List.rev (List.map tRel (seq 0 q))| = q)
    by (rewrite List.length_rev List.length_map length_seq; reflexivity).
  pose proof (branch_conv_subst (u := u') (pars := pparams (case_up_predicate mdecl idecl u' p))
    (List.rev (List.map tRel (seq 0 q))) hdc alpha (wf_predicate_length_pars wpred) hlen wfD wfBL hi' cv) as h.
  rewrite List.rev_involutive in h.
  assert (E : forall t, subst0 (List.map tRel (seq 0 q)) (lift q q t) = t).
  { intro t. pose proof (PCUICErasureSimulation.subst_rels_lift_id t q 0) as e. rewrite Nat.add_0_r in e. exact e. }
  rewrite !E in h. exact h.
Qed.

Lemma All3_refl_left {A C} (R R' : A -> A -> C -> Type) l l' t :
  All3 R l l' t -> (forall a b c, R a b c -> R' a a c) -> All3 R' l l t.
Proof. intros h H. induction h; constructor; eauto. Qed.

Lemma All3_impl_nth {A B C} (R R' : A -> B -> C -> Type) :
  forall l l' t, All3 R l l' t ->
  (forall k a b c, nth_error l k = Some a -> R a b c -> R' a b c) -> All3 R' l l' t.
Proof.
  intros l l' t h. induction h as [|x y z l l' l'' r h IH]; intros H; constructor.
  - exact (H 0 x y z eq_refl r).
  - apply IH. intros k a b c hk. exact (H (S k) a b c hk).
Qed.

Theorem header_move {Γ ci p p' c brs brs' T mdecl idecl v typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c brs' : T ->
  cmp_universe_instance_variance (eq_universe Σ) v p.(puinst) p'.(puinst) ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p)
    p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (convSpec0 typing Σ) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c brs') T.
Proof.
  intros hd hv hvar hM hM' cmp es ectx hret hbrs.
  pose proof (typing_wf_local hM) as wfΓ.
  destruct (PCUICAlphaCase.inversion_tCase hM) as (md0 & id0 & idx & ps & hd0 & hpr & hc & hside & hb & hct).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd0)) as [e0 e1]. subst md0 id0.
  pose proof hside as [enp wpred cup wfP hpc hal hrel hinst hcof hneta hidx hps].
  subst idx ps.
  destruct hb as [wfb hbt].
  destruct (PCUICAlphaCase.inversion_tCase hM') as (md1 & id1 & idx & ps & hd1 & _ & hc' & hside' & _ & _).
  destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [e2 e3]. subst md1 id1.
  pose proof hside' as [_ _ cup' _ _ _ _ _ _ _ hidx' _].
  subst idx.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sL tL].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [sL' tL'].
  set (J := join_instance p.(puinst) p'.(puinst)).
  destruct (ind_up_args_typed_join_l hd hv cup' tL) as [s1 tJ1].
  destruct (ind_up_args_typed_join_r hd hv cup tL') as [s2 tJ2].
  fold J in tJ1, tJ2.
  pose proof (join_variance_l cmp) as cmp1.
  pose proof (join_variance_r cmp) as cmp2.
  fold J in cmp1, cmp2.
  pose proof (case_up_typed hd hv hvar hM cmp1 tJ1) as hM3.
  destruct (case_up_predicate_typed hd hv hvar hM cmp1 tJ1) as [hids _].
  set (p3 := case_up_predicate mdecl idecl J p) in *.
  assert (leg1 : convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p3 c brs) T).
  { refine (header_move_up_up wfΣ hNorm hInj hUp (typs := typs) hd hv hvar hM hM3 cmp1 tJ1 _ _ _ _).
    - reflexivity.
    - reflexivity.
    - eapply conv_Refl. exact (conv_typing wfΣ _ _ _ _ hret).1.
    - eapply All3_refl_left; [exact hbrs|].
      intros a b0 c0 [al cv]. split; [reflexivity|].
      eapply conv_Refl. exact (conv_typing wfΣ _ _ _ _ cv).1. }
  assert (leg2 : convSpec0 typing Σ Γ (tCase ci p3 c brs) (tCase ci p' c brs') T).
  { refine (header_move_down_up wfΣ hNorm hInj hUp (typs := typs) hd hv hvar hM3 hM'
      (cmp_variance_sym _ _ _ cmp2) tJ2 es ectx _ _).
    - rewrite -(PCUICRenameTyp.case_predicate_context_eq (ci := ci.(ci_ind)) (mdecl := mdecl) (idecl := idecl) hpc) in hret.
      rewrite -(PCUICRenameTyp.case_predicate_context_eq (ci := ci.(ci_ind)) (mdecl := mdecl) (idecl := idecl) (p := p3) hpc).
      exact (ids_move_conv hids hret).
    - eapply All3_impl_nth; [exact hbrs|].
      intros k br br' ty hk [al cv]. split; [exact al|].
      destruct (All2i_nth_error_r _ _ _ _ _ _ hbt hk) as [cd [hcd _]].
      assert (hdc : declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cd) by (split; [exact hd|exact hcd]).
      exact (case_up_branch_conv hdc hv hvar hM cmp1 tJ1 hk cv). }
  eapply conv_Trans; [exact (wf_local_closed_context wfΓ)|exact leg1|exact leg2].
Qed.

(** The same with convertible scrutinees. *)
Theorem header_move_scrutinee {Γ ci p p' c c' brs brs' T mdecl idecl v typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  ind_cov ci.(ci_ind) mdecl idecl = Some v ->
  ind_var ci.(ci_ind) mdecl idecl = Some v ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c' brs' : T ->
  (forall A, Σ ;;; Γ |- c : A -> convSpec0 typing Σ Γ c c' A) ->
  cmp_universe_instance_variance (eq_universe Σ) v p.(puinst) p'.(puinst) ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p)
    p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (convSpec0 typing Σ) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') T.
Proof.
  intros hd hv hvar hM hM' hc cmp es hctx hret hbrs.
  destruct (case_scrutinee_swap wfΣ hM hc) as [cv hM1].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local hM))|exact cv|].
  exact (header_move hd hv hvar hM1 hM' cmp es hctx hret hbrs).
Qed.

(** Both cases of the variance of the block: with no variance the two
    instances are not compared ([header_move_eq]); with a variance the
    block is covariant and the instances are related by it. *)
Theorem header_move_any {Γ ci p p' c brs brs' T mdecl idecl typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  (forall v, ind_var ci.(ci_ind) mdecl idecl = Some v ->
     (ind_cov ci.(ci_ind) mdecl idecl = Some v) ×
     cmp_universe_instance_variance (eq_universe Σ) v p.(puinst) p'.(puinst)) ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c brs' : T ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p)
    p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (convSpec0 typing Σ) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c brs') T.
Proof.
  intros hd hvar hM hM' es hctx hret hbrs.
  destruct (ind_var ci.(ci_ind) mdecl idecl) as [v|] eqn:ev.
  - destruct (hvar v eq_refl) as [hv cmp].
    exact (header_move hd hv ev hM hM' cmp es hctx hret hbrs).
  - exact (header_move_eq wfΣ hNorm hInj hd ev hM hM' es hctx hret hbrs).
Qed.

Theorem header_move_any_scrutinee {Γ ci p p' c c' brs brs' T mdecl idecl typs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  (forall v, ind_var ci.(ci_ind) mdecl idecl = Some v ->
     (ind_cov ci.(ci_ind) mdecl idecl = Some v) ×
     cmp_universe_instance_variance (eq_universe Σ) v p.(puinst) p'.(puinst)) ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  Σ ;;; Γ |- tCase ci p' c' brs' : T ->
  (forall A, Σ ;;; Γ |- c : A -> convSpec0 typing Σ Γ c c' A) ->
  eq_sort Σ p.(psort) p'.(psort) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p)
    p.(preturn) p'.(preturn) (tSort p.(psort)) ->
  conv_branches (convSpec0 typing Σ) Γ p brs brs' typs ->
  convSpec0 typing Σ Γ (tCase ci p c brs) (tCase ci p' c' brs') T.
Proof.
  intros hd hvar hM hM' hc es hctx hret hbrs.
  destruct (case_scrutinee_swap wfΣ hM hc) as [cv hM1].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local hM))|exact cv|].
  exact (header_move_any hd hvar hM1 hM' es hctx hret hbrs).
Qed.

End HeaderMoveJoin.
End AbstractPositivity.
