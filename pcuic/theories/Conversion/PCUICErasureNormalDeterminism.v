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
  PCUICNormalComparisonInduction PCUICErasureSimulation PCUICErasureDeterminism PCUICFixArgumentRelevance
  PCUICNormalForms PCUICNormalComplete PCUICComputationalNormalSound PCUICComputationalNormalComparison
  PCUICComputationalNormalCertification PCUICErasureMismatch.
From MetaRocq.PCUIC Require Import PCUICPositivityReduction.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** * Erasure determinism of computational normal forms (route B, step 3)

    Two computational normal derivations whose subjects have equal erasure,
    in contexts related by [normal_ctx_move] with equal erasure, compute
    forms that agree: type forms up to lifts ([normal_type_el_eqb]), term
    forms strictly ([normal_form_eqb]) when the two types are Chain related. *)

Lemma normal_ctx_shape_sym Δ Γ : normal_ctx_shape Δ Γ -> normal_ctx_shape Γ Δ.
Proof.
  unfold normal_ctx_shape. intro h. induction h; constructor; [|exact IHh].
  destruct r. split; assumption.
Qed.

Lemma normal_ctx_move_sym {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Δ Γ} :
  wf_local Σ Γ -> normal_ctx_move Σ Δ Γ -> normal_ctx_move Σ Γ Δ.
Proof.
  intros hw [hm [hr [_ hs]]].
  exact (hr, (hm, (hw, normal_ctx_shape_sym _ _ hs))).
Qed.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Section ErasureNormalDeterminism.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (headInjectivity : DeclarativeComparisonInjectivity Σ).
Let hHeads : DeclarativeNeutralInjectivity Σ := comparison_neutral_injectivity headInjectivity.

(** Two computational type forms that agree up to lifts, of types in moved
    contexts, give a Chain: certification and the soundness of the
    comparison up to lifts. *)
Lemma computational_type_el_chain {Γ Γ' A B n m s s' s0 s0'} :
  normal_ctx_move Σ Γ' Γ ->
  Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ' |- B : tSort s0' ->
  normal_derivation Σ (nj_type Γ A n s) -> normal_derivation Σ (nj_type Γ' B m s') ->
  normal_type_el_eqb Σ s n s' m = true ->
  Chain Σ Γ A B.
Proof.
  intros mv tA tB dA dB e.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dA s0 tA) as [tA' cA].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dB s0' tB) as [tB' cB].
  pose proof (normal_derivation_comparison_sound wfΣ _ cA) as [_ up].
  pose proof (normal_ctx_move_sym (typing_wf_local tA) mv) as mv'.
  refine (deep_type_el_upper_chain wfΣ n up Γ Γ' A B m s s' _ cA cB e).
  exists Γ'. exact (mv', (normal_ctx_data_eq_refl, typing_wf_local tB)).
Qed.

(** The two contexts: the second is a move of the first and both erase to
    the same context. *)
Definition erasure_move (Γ Γ' : context) : Type :=
  normal_ctx_move Σ Γ' Γ × (erase_context Γ = erase_context Γ').

(** What a derivation in [Γ] says about any derivation of the same judgment
    in a moved context whose subject has the same erasure.

    - A weak head neutral whose type is relevant is stuck through erasure:
      a typed term of equal erasure in the moved context steps only by
      steps erasure does not see (lifts).  Relevance is needed: a
      [Quot.ind] spine stuck because its [Quot.mk] annotations are not
      principal has the erasure of the same spine with principal
      annotations, which steps; such a spine is a proof
      ([quot_ind_spine_irrelevant]).  This is what settles the mismatches of
      [whnf_red_agreement]: an irrelevant match whose guard fails, a
      fixpoint stuck at an irrelevant argument, and the quotient heads.
    - Type forms agree up to lifts.  Equal erasure alone does not relate the
      sorts, so the conclusion is [normal_type_el_eqb].
    - Term forms agree strictly, given typing on both sides and a Chain
      between the two types: without the Chain, [tUp Set Type nat : Type]
      and [nat : Set] have equal erasure but different forms.
    - A neutral's inferred type is related by a Chain (in place of the
      [whred_joinable] of [determinism_property]): the inferred types of
      two neutrals of equal erasure differ by lifts in their annotations,
      so they are not joinable, only Chain related.
    - Spines start from Chain related types and end at Chain related
      types. *)
(** Every typed term of erasure [e] in [Γ'] steps only by steps erasure
    does not see. *)
Definition stuck_at (Γ' : context) (e : term) : Type :=
  forall u U u', e = ea u -> Σ ;;; Γ' |- u : U -> whred1 Σ Γ' u u' -> ea u' = ea u.

Definition erasure_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne Γ t => forall Γ' T,
      erasure_move Γ Γ' -> Σ ;;; Γ |- t : T -> is_relevant typing Σ Γ T ->
      stuck_at Γ' (ea t)
  | nj_type Γ A n s | nj_type_whnf Γ A n s => forall Γ' B m s' s0 s0',
      erasure_move Γ Γ' -> ea A = ea B ->
      Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ' |- B : tSort s0' ->
      (normal_derivation Σ (nj_type Γ' B m s') +
       normal_derivation Σ (nj_type_whnf Γ' B m s')) ->
      normal_type_el_eqb Σ s n s' m = true
  | nj_normal Γ t n A nA s | nj_normal_whnf Γ t n A nA s =>
      forall Γ' u m B mB s',
      erasure_move Γ Γ' -> ea t = ea u ->
      Σ ;;; Γ |- t : A -> Σ ;;; Γ' |- u : B -> Chain Σ Γ A B ->
      (normal_derivation Σ (nj_normal Γ' u m B mB s') +
       normal_derivation Σ (nj_normal_whnf Γ' u m B mB s')) ->
      normal_form_eqb Σ n m = true
  | nj_neutral Γ t n A s => forall Γ' u m B s' T U,
      erasure_move Γ Γ' -> ea t = ea u ->
      Σ ;;; Γ |- t : T -> Σ ;;; Γ' |- u : U ->
      normal_derivation Σ (nj_neutral Γ' u m B s') ->
      (normal_form_eqb Σ n m = true) × Chain Σ Γ A B
  | nj_spine Γ h T args n T' => forall Γ' h' T2 args' m T2' U U',
      erasure_move Γ Γ' -> ea h = ea h' ->
      map erase_annot args = map erase_annot args' ->
      Σ ;;; Γ |- mkApps h args : U -> Σ ;;; Γ |- h : T ->
      Σ ;;; Γ' |- mkApps h' args' : U' -> Σ ;;; Γ' |- h' : T2 ->
      Chain Σ Γ T T2 ->
      normal_derivation Σ (nj_spine Γ' h' T2 args' m T2') ->
      (normal_form_eqb Σ n m = true) × Chain Σ Γ T' T2'
  | _ => unit
  end.

(** The code under a lift is typed at the lift's source sort. *)
Lemma up_code_typing {Γ s s' A T} :
  Σ ;;; Γ |- tUp s s' A : T -> Σ ;;; Γ |- A : tSort s.
Proof. clear -Σ. intro h. depind h; eauto. Qed.

Definition not_up (t : term) : Prop :=
  match t with tUp _ _ _ => False | _ => True end.

Lemma type_whnf_peel_base {Γ' B m s' s0'} :
  not_up B ->
  Σ ;;; Γ' |- B : tSort s0' ->
  normal_derivation Σ (nj_type_whnf Γ' B m s') ->
  ∑ B0 m0 s0, (ea B0 = ea B) × (Σ ;;; Γ' |- B0 : tSort s0) ×
    normal_derivation Σ (nj_type_whnf Γ' B0 m0 s0) ×
    not_up B0 ×
    (forall eqf phi sx x, el_gen eqf phi sx x s' m = el_gen eqf phi sx x s0 m0).
Proof.
  intros nu tB dB. exists B, m, s'. split; [reflexivity|].
  split; [exact (fst (ComputationalCertification.computational_derivation_certification
      wfΣ hNorm hInj hHeads dB s0' tB))|].
  split; [exact dB|split; [exact nu|reflexivity]].
Qed.

(** A weak head normal type form in the moved context is a tower of lifts
    over a form whose subject is not a lift; the comparison up to lifts
    reads the form below the tower. *)
Lemma type_whnf_peel {Γ' B m s' s0'} :
  Σ ;;; Γ' |- B : tSort s0' ->
  normal_derivation Σ (nj_type_whnf Γ' B m s') ->
  ∑ B0 m0 s0, (ea B0 = ea B) × (Σ ;;; Γ' |- B0 : tSort s0) ×
    normal_derivation Σ (nj_type_whnf Γ' B0 m0 s0) ×
    not_up B0 ×
    (forall eqf phi sx x, el_gen eqf phi sx x s' m = el_gen eqf phi sx x s0 m0).
Proof.
  induction B in m, s', s0' |- *; intros tB dB.
  all: try solve [refine (type_whnf_peel_base _ tB dB); exact I].
  depelim dB.
  { exfalso. exact (PCUICDeepNormalDeterminism.whne_not_up _ _ _ _ dB2). }
  pose proof (up_code_typing tB) as tA.
  destruct (IHB _ _ _ tA dB) as [B0 [m0 [s0 [eB [t0 [d0 [nu el]]]]]]].
  exists B0, m0, s0. split; [exact eB|]. split; [exact t0|]. split; [exact d0|].
  split; [exact nu|]. intros eqf phi sx x. rw el_gen_up_r. exact (el eqf phi sx x).
Qed.

(** * Lifts in function position and the peeling of steps under lifts *)

Lemma up_typing_sort {Γ s s' X T} :
  Σ ;;; Γ |- tUp s s' X : T -> Σ ;;; Γ |- tUp s s' X : tSort s'.
Proof. clear -Σ. intro h. depind h; try solve [eauto]. eapply type_Up; eassumption. Qed.

(** A lift is typed at a sort, never at a product, so it is never applied. *)
Lemma app_head_not_up {Γ na sA sB A B f a U} :
  Σ ;;; Γ |- tApp na sA sB A B f a : U -> not_up f.
Proof.
  intro h. pose proof (annotated_app_head h) as hf.
  destruct f; cbn; try exact I.
  pose proof (up_typing_sort hf) as hs.
  pose proof (typing_unique wfΣ _ _ _ _ hs hf) as ch.
  pose proof (type_Sort _ _ _ (typing_wf_local hs) (typing_wf_sort wfΣ hs)) as hS.
  pose proof (chain_lagree wfΣ hNorm hInj hS (TypingCertificates.dn_whnf_sort _ _ _)
    (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) ch) as la.
  depelim la. cbn in *. discriminate.
Qed.

Lemma typed_spine_up_free {Γ u U} : Σ ;;; Γ |- u : U -> not_up u -> spine_up_free u.
Proof.
  induction u in U |- *; intros h nu; cbn; try reflexivity; try contradiction.
  match goal with |- is_true (spine_up_free ?f) =>
    match goal with ih : forall _, typing _ _ f _ -> _ |- _ =>
      exact (ih _ (annotated_app_head h) (app_head_not_up h)) end end.
Qed.

(** The steps of a lift keep the erasure, except the step of its code; so a
    statement about the steps of typed terms that are not lifts extends to all
    typed terms. *)
Lemma stuck_peel {Γ' e}
  (P : forall u U u', e = ea u -> Σ ;;; Γ' |- u : U -> not_up u ->
    whred1 Σ Γ' u u' -> ea u' = ea u) :
  forall u U u', e = ea u -> Σ ;;; Γ' |- u : U ->
    whred1 Σ Γ' u u' -> ea u' = ea u.
Proof.
  intro u. induction u; intros U u' eu h hs;
    try exact (P _ _ _ eu h I hs).
  depelim hs; cbn [ea]; try reflexivity.
  all: try solve [cbn; reflexivity].
  all: try head_absurd.
  all: match goal with ih : forall _ _, _ -> _ -> _ -> ea _ = ea _ |- _ =>
    exact (ih _ _ eu (up_code_typing h) ltac:(eassumption)) end.
Qed.

(** * The steps of applications *)

Lemma mkApps_fix_app {mfix idx args na sA sB A B f a} :
  mkApps (tFix mfix idx) args = tApp na sA sB A B f a -> isFixApp f = true.
Proof.
  destruct args as [|x l] using rev_ind; [discriminate|].
  rw mkApps_app. cbn. unfold mkApp. intro e. noconf e. apply isFixApp_mkApps_fix.
Qed.

Lemma quot_lift_headb {c u decl n1 n2 n3 n4 n5} :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotLift ->
  quot_eliminator_headb Σ (mkApps (tConst c u) [n1; n2; n3; n4; n5]) = true.
Proof.
  intros d hk. unfold quot_eliminator_headb. rw decompose_app_mkApps; [reflexivity|].
  rw (PCUICDeepNormalDeterminism.quot_kind_of_declared wfΣ (u := u) d) hk. reflexivity.
Qed.

Lemma quot_ind_headb {c u decl n1 n2 n3 n4} :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotInd ->
  quot_eliminator_headb Σ (mkApps (tConst c u) [n1; n2; n3; n4]) = true.
Proof.
  intros d hk. unfold quot_eliminator_headb. rw decompose_app_mkApps; [reflexivity|].
  rw (PCUICDeepNormalDeterminism.quot_kind_of_declared wfΣ (u := u) d) hk. reflexivity.
Qed.

Lemma app_step_cases {Γ na sA sB A B f a v} :
  whred1 Σ Γ (tApp na sA sB A B f a) v ->
  (value_former f = true) + (isFixApp f = true) + (quot_eliminator_headb Σ f = true) +
  ∑ f', whred1 Σ Γ f f' × (v = tApp na sA sB A B f' a).
Proof.
  intro hs. depelim hs.
  all: try solve [left; left; left; reflexivity].
  all: try solve [left; left; right; match goal with
    | H : mkApps (tFix _ _) _ = _ |- _ => exact (mkApps_fix_app H)
    | H : _ = mkApps (tFix _ _) _ |- _ => exact (mkApps_fix_app (eq_sym H)) end].
  all: try solve [left; right; match goal with
    | d : declared_constant _ _ ?dc, hk : cst_quot ?dc = Some QuotLift |- _ =>
      exact (quot_lift_headb (n1 := n1) (n2 := n2) (n3 := n3) (n4 := n4) (n5 := n5) d hk)
    | d : declared_constant _ _ ?dc, hk : cst_quot ?dc = Some QuotInd |- _ =>
      exact (quot_ind_headb (n1 := n1) (n2 := n2) (n3 := n3) (n4 := n4) d hk) end].
  right. eexists. split; [eassumption|reflexivity].
Qed.

End ErasureNormalDeterminism.
End AbstractPositivity.
