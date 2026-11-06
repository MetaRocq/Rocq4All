(* Distributed under the terms of the MIT license. *)
(** Settling the head mismatches of erasure determinism.

    Two well-typed terms with equal erasure may reach weak head normal forms
    where one side is stuck on a redex the erasure forgets the reason for
    (an irrelevant scrutinee, a [Quot.ind] or [Quot.lift] spine).  The lemmas
    here show that typing places such stuck terms in proof position, where
    the deep normal forms of both sides collapse to [nfProof]. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICLiftSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping
  PCUICNormalComparisonInduction.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Section ErasureMismatch.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ).

(** An application node whose stored codomain is a sort is typed at it. *)
Lemma app_node_sort_codomain {Γ na sA sB A s f a U} :
  Σ ;;; Γ |- tApp na sA sB A (tSort s) f a : U ->
  Σ ;;; Γ |- tApp na sA sB A (tSort s) f a : tSort s.
Proof.
  intro h.
  pose proof (annotated_app_head h) as hf.
  pose proof (annotated_app_argument h) as ha.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [r hp].
  exact (type_App Σ Γ _ _ _ _ _ _ _ (annotated_prod_decl hp) (inversion_Prod_codom hp) hf ha).
Qed.

(** A [Quot.ind] spine with its five arguments is a proof: its type is the
    motive applied to the quotient element, a proposition. *)
Lemma quot_ind_spine_irrelevant Γ ind u decl n1 n2 n3 n4 n5 T :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  Σ ;;; Γ |- mkApps (tConst ind u) [n1; n2; n3; n4; n5] : T ->
  is_irrelevant typing Σ Γ T.
Proof.
  intros d hk h.
  destruct (quot_declared_schema wfΣ d hk) as [quot [mkr [eq [declq [dq hq hty hun _ hrq hrm]]]]].
  cbn in h.
  pose proof (annotated_app_head h) as h4.
  pose proof (annotated_app_head h4) as h3.
  pose proof (annotated_app_head h3) as h2.
  pose proof (annotated_app_head h2) as h1.
  pose proof (annotated_app_head h1) as h0.
  destruct (inversion_Const_parts h0) as [decl0 [d0 hu]].
  rw (declared_constant_unique wfΣ d d0) in hu.
  pose proof (type_Const Σ Γ ind u decl (typing_wf_local h0) d hu) as hc.
  rw hty in hc. unfold quot_type in hc. rewrite <- (subst_empty 0) in hc.
  destruct (spine_step_subst wfΣ hNorm hInj h1 hc) as [_ h1'].
  destruct (spine_step_subst wfΣ hNorm hInj h2 h1') as [_ h2'].
  destruct (spine_step_subst wfΣ hNorm hInj h3 h2') as [_ h3'].
  destruct (spine_step_subst wfΣ hNorm hInj h4 h3') as [_ h4'].
  destruct (spine_step_subst wfΣ hNorm hInj h h4') as [_ h5'].
  simpl in h5'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) h5') as [r5 hT5].
  pose proof (app_node_sort_codomain hT5) as hT5'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) h) as [s hs].
  pose proof (typing_unique wfΣ Γ _ _ _ h h5') as ch.
  exists s. split; [exact hs|]. constructor.
  exact (chain_sort_relevance wfΣ hNorm hInj ch hs hT5').
Qed.
(** The guard of an irrelevant case compares the predicate at the
    scrutinee's indices with the predicate at the constructor's.  Two cases
    with equal erasure have their two tested types related by chains, each
    side at its own predicate sort; then the conversion one side's guard
    records transports to the other side, since a chain between two types at
    one sort is a conversion.  So the guards of the two sides agree, which
    settles the risk that an erasure forgets why a singleton elimination
    reduces on one side only. *)
Lemma case_guard_conversion_transport
    (headInjectivity : DeclarativeComparisonInjectivity Σ) {Δ lt rt lu ru s s'} :
  Chain Σ Δ lt lu -> Chain Σ Δ rt ru ->
  Σ ;;; Δ |- lu : tSort s' -> Σ ;;; Δ |- ru : tSort s' ->
  cumulSpec0 typing Σ Δ Conv lt rt (tSort s) ->
  cumulSpec0 typing Σ Δ Conv lu ru (tSort s').
Proof.
  intros cl cr hl hr c.
  pose proof (chain_trans (chain_sym cl) (chain_trans (chain_of_conv c) cr)) as ch.
  exact (chain_conversion_at_sort wfΣ hNorm hInj headInjectivity ch hl hr (normal_sort_eqb_refl _ _)).
Qed.
End ErasureMismatch.
End AbstractPositivity.
