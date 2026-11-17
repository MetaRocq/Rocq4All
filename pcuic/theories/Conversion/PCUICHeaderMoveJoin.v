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

End HeaderMoveJoin.
End AbstractPositivity.
