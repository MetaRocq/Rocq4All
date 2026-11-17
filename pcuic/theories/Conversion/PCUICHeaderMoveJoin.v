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

End HeaderMoveJoin.
End AbstractPositivity.
