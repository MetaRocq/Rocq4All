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

End HeaderMoveJoin.
End AbstractPositivity.
