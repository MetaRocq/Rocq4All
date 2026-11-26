(* Distributed under the terms of the MIT license. *)
(** * Certified head exposure

    Annotation recovery reads sorts and products off the weak-head form of a
    type. This file computes that form with the certified head reduction the
    conversion checker uses: ordinary steps, and singleton iota guarded by the
    total certified comparison. Termination comes from [DeepNormalizationIn]
    through accessibility. On stopping, head-step progress rules out any
    further certified step. The compatibility adapter recovers the old
    weak-head grammar. Product exposure can inspect a product beneath lifts. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICWfUniverses
  PCUICConversionBoundary PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView
  PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress
  PCUICSafeConversionComplete.
From Stdlib Require Import Init.Wf.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

(** What an exposure certifies: the exposed form is weak-head normal, and at
    every sort the type lives at, the form is typed there and convertible to
    the type. This is what recovery uses to retype a term along the exposure. *)
Definition exposed_head {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) Γ A u : Type :=
  (forall s, Σ ⨾ Γ ⊢ A : tSort s ->
    (Σ ⨾ Γ ⊢ u : tSort s) * (Σ ⨾ Γ ⊢ A ≡ u : tSort s))
  * C.whnf Σ Γ u.

(** Stopping the head reducer gives a negative step certificate directly.
    Recovering the old grammar of weak-head normal forms is a separate use
    of completeness. In particular, clients that inspect stopped products
    need not classify an undistributed lift using that grammar. *)
Definition stopped_head {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ A u : Type :=
  (forall s, Σ ⨾ Γ ⊢ A : tSort s ->
    (Σ ⨾ Γ ⊢ u : tSort s) * (Σ ⨾ Γ ⊢ A ≡ u : tSort s))
  * head_stopped Σ Γ u.

(** Application needs the product and a way to type an inhabitant at it.
    Peeling a lift supplies that way by lowering the inhabitant. The
    original type and the exposed product may live in different sorts. *)
Fixpoint product_under_lifts (A : term) : option term :=
  match A with
  | tProd _ _ _ _ _ => Some A
  | tUp _ _ body => product_under_lifts body
  | _ => None
  end.

Section ProductTyping.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Definition product_comparison Γ A P : Type :=
  forall f g, ((Σ ⨾ Γ ⊢ f ≡ g : A) -> (Σ ⨾ Γ ⊢ f ≡ g : P)) *
              ((Σ ⨾ Γ ⊢ f ≡ g : P) -> (Σ ⨾ Γ ⊢ f ≡ g : A)).

Definition applicable_product Γ A P : Type :=
  ∑ na sA sB domain codomain,
    (P = tProd na sA sB domain codomain) *
    lift_typing typing Σ Γ (j_vass_s na domain sA) *
    (Σ ⨾ Γ ,, vass na sA domain ⊢ codomain : tSort sB) *
    (forall f, Σ ⨾ Γ ⊢ f : A -> Σ ⨾ Γ ⊢ f : P) *
    product_comparison Γ A P.

Lemma product_under_lifts_typing Γ A s P :
  Σ ⨾ Γ ⊢ A : tSort s ->
  product_under_lifts A = Some P ->
  applicable_product Γ A P.
Proof.
  induction A in s, P |- *; cbn [product_under_lifts]; try discriminate.
  - intros typed found.
    destruct (inversion_tUp typed) as [body [target bound]].
    destruct (IHA _ _ body found)
      as [na [sa [sb [dom [cod [[[[shape domain] codomain] lower] compare]]]]]].
    exists na, sa, sb, dom, cod. refine ((((shape, domain), codomain), _), _).
    + intros f ht. apply lower. eapply type_Lower; eassumption.
    + intros f g. destruct (compare f g) as [at_product at_body]. split.
      * intros h. apply at_product. eapply conv_Lower; eassumption.
      * intros h. apply conv_Raise; [exact (at_body h) | exact body | exact target | exact bound].
  - intros typed found. injection found as <-.
    exists na, sA, sB, A1, A2.
    exact ((((eq_refl, ComputationalSoundness.inversion_Prod_dom typed),
      inversion_Prod_codom typed), fun _ ht => ht), fun _ _ => (fun h => h, fun h => h)).
Qed.

Lemma compare_at_exposed_product Γ A P :
  applicable_product Γ A P -> product_comparison Γ A P.
Proof. intros [na [sa [sb [dom [cod [evidence compare]]]]]]. exact compare. Qed.

Lemma apply_product_under_lifts Γ A P f arg na sA sB domain codomain :
  applicable_product Γ A P ->
  P = tProd na sA sB domain codomain ->
  Σ ⨾ Γ ⊢ f : A -> Σ ⨾ Γ ⊢ arg : domain ->
  Σ ⨾ Γ ⊢ tApp na sA sB domain codomain f arg : codomain{0 := arg}.
Proof.
  intros [na' [sa [sb [dom [cod [[[[shape hd] hc] lower] _]]]]]] equation hf ha.
  rewrite equation in shape. inversion shape; subst.
  eapply type_App; [exact hd | exact hc | exact (lower f hf) | exact ha].
Qed.
End ProductTyping.

Lemma super_sort_not_sprop s : Sort.is_sprop (Sort.super s) = false.
Proof. destruct s; reflexivity. Qed.

Section Exposure.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ C.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

(** Singleton guards are decided by the total certified comparison, so every
    guard query the head search can issue gets a verdict. *)
Definition exposure_guards : typed_view_attempt (Σ := Σ) :=
  complete_view_attempt (certified_view_comparison wfΣ hInj hHeads hNorm hComparison).

Lemma exposure_guards_cover Γ t :
  neutral_guard_queries_total exposure_guards Γ t.
Proof. intros ci p c brs position d left right sorted. discriminate. Qed.

(** One certified head step to a term that is a type. Restricting the steps
    to types makes the relation well founded everywhere, which is what lets
    [Acc_intro_generator] supply a transparent prefix. *)
Definition sorted_head_step Γ (x y : term) : Prop :=
  inhabited (C.whred1 Σ Γ y x) /\ ∥ ∑ s, Σ ⨾ Γ ⊢ x : tSort s ∥.

Lemma sorted_head_step_accessible Γ t :
  Acc (fun x y => inhabited (C.whred1 Σ Γ y x)) t -> Acc (sorted_head_step Γ) t.
Proof.
  induction 1 as [t _ ih]. constructor. intros u [step _]. exact (ih u step).
Qed.

Lemma sorted_head_step_well_founded Γ : well_founded (sorted_head_step Γ).
Proof.
  intro t. constructor. intros u [_ [[s typed]]].
  apply sorted_head_step_accessible.
  pose proof wfΣ as [w].
  exact (certified_weak_head_accessible_sq wfΣ hInj hHeads hNorm hComparison (sq typed)
    (sq (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort w typed)))
    (super_sort_not_sprop s)).
Qed.

(** Retype along the conversion accumulated so far, at any sort of [A]. *)
Lemma exposed_conversion (w : wf Σ) {Γ A t T}
    (converted : Σ ⨾ Γ ⊢ A ≡ t : T) s
    (hA : Σ ⨾ Γ ⊢ A : tSort s) :
  (Σ ⨾ Γ ⊢ t : tSort s) * (Σ ⨾ Γ ⊢ A ≡ t : tSort s).
Proof.
  pose proof (retargeted := conv_retarget (wfΣ := w) converted hA).
  exact ((conv_typing w Γ  A t (tSort s) retargeted).2, retargeted).
Qed.

Lemma exposed_step_sorted {Γ A t T}
    (sortedA : ∥ ∑ s, Σ ⨾ Γ ⊢ A : tSort s ∥)
    (converted : ∥ Σ ⨾ Γ ⊢ A ≡ t : T ∥) :
  ∥ ∑ s, Σ ⨾ Γ ⊢ t : tSort s ∥.
Proof.
  pose proof wfΣ as [w].
  destruct sortedA as [[s hA]]. destruct converted as [conv].
  exact (sq (existT _ s (exposed_conversion w conv s hA).1)).
Qed.

Lemma exposed_trans {Γ A t u T}
    (converted : ∥ Σ ⨾ Γ ⊢ A ≡ t : T ∥)
    (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥)
    (stepped : ∥ (Σ ⨾ Γ ⊢ u : T) * (Σ ⨾ Γ ⊢ t ≡ u : T) ∥) :
  ∥ Σ ⨾ Γ ⊢ A ≡ u : T ∥.
Proof.
  pose proof wfΣ as [w].
  destruct converted as [c1]. destruct typed as [ht]. destruct stepped as [[_ c2]].
  apply sq. eapply conv_Trans; [exact (typing_closed_context (wfΣ := w) ht)|exact c1|exact c2].
Qed.

(** All guard queries are answered, so a failed step rules out every
    certified successor. *)
Lemma exposure_stop {Γ A t T}
    (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥) (converted : ∥ Σ ⨾ Γ ⊢ A ≡ t : T ∥)
    (failed : guarded_head_step_using wfΣ hInj hHeads hNorm hComparison exposure_guards Γ t T typed = None) :
  ∥ stopped_head Σ Γ A t ∥.
Proof.
  pose proof wfΣ as [w].
  assert (stuck : forall v, C.whred1 Σ Γ t v -> False).
  { intros v step.
    exact (guarded_head_step_progress wfΣ hInj hHeads hNorm hComparison exposure_guards Γ t T typed v step
      (exposure_guards_cover Γ t) failed). }
  destruct converted as [conv]. apply sq. split.
  - intros s hA. exact (exposed_conversion w conv s hA).
  - exact stuck.
Qed.

Lemma stopped_head_to_whnf {Γ A t}
    (sortedA : ∥ ∑ s, Σ ⨾ Γ ⊢ A : tSort s ∥)
    (stopped : ∥ stopped_head Σ Γ A t ∥) : ∥ exposed_head Σ Γ A t ∥.
Proof.
  pose proof wfΣ as [w].
  destruct sortedA as [[s hA]], stopped as [[converted stuck]].
  pose proof (converted s hA) as [ht _].
  destruct (certified_head_no_step_whnf hNorm Γ t (tSort s) (Sort.super s)
    (sq ht) (sq (type_Sort Σ Γ s (typing_wf_local ht) (typing_wf_sort w ht)))
    (super_sort_not_sprop s) stuck) as [normal].
  exact (sq (converted, normal)).
Qed.

Fixpoint exposure_loop Γ A T (sortedA : ∥ ∑ s, typing Σ Γ A (tSort s) ∥) t
    (accessible : Acc (sorted_head_step Γ) t)
    (typed : ∥ typing Σ Γ t T ∥) (converted : ∥ convSpec0 typing Σ Γ  A t T ∥)
    {struct accessible} : { u : term & ∥ stopped_head Σ Γ A u ∥ }.
Proof.
  destruct (guarded_head_step_using wfΣ hInj hHeads hNorm hComparison exposure_guards Γ t T typed)
    as [[u [step stepped]]|] eqn:outcome.
  - pose proof (exposed_trans converted typed stepped) as converted'.
    refine (exposure_loop Γ A T sortedA u (Acc_inv accessible _) (map_squash fst stepped) converted').
    split.
    + destruct step as [step]. exact (inhabits step).
    + exact (exposed_step_sorted sortedA converted').
  - exact (existT _ t (exposure_stop typed converted outcome)).
Defined.

(** Reduce the type code [A] until there is no head step. The steps use
    typing at [T], and the result carries conversion at every sort of [A]. *)
Definition certified_stop_exposure Γ A T (typed : ∥ Σ ⨾ Γ ⊢ A : T ∥)
    (sortedA : ∥ ∑ s, Σ ⨾ Γ ⊢ A : tSort s ∥) : { u : term & ∥ stopped_head Σ Γ A u ∥ }.
Proof.
  refine (exposure_loop Γ A T sortedA A
    (Acc_intro_generator 1000 (sorted_head_step_well_founded Γ) A) typed _).
  pose proof wfΣ as [w]. destruct typed as [ht].
  exact (sq (conv_Refl typing Σ Γ  A T ht)).
Defined.

Definition certified_head_exposure Γ A T (typed : ∥ Σ ⨾ Γ ⊢ A : T ∥)
    (sortedA : ∥ ∑ s, Σ ⨾ Γ ⊢ A : tSort s ∥) : { u : term & ∥ exposed_head Σ Γ A u ∥ }.
Proof.
  destruct (certified_stop_exposure Γ A T typed sortedA) as [u stopped].
  exact (existT _ u (stopped_head_to_whnf sortedA stopped)).
Defined.

Lemma stopped_product_typing {Γ A u P}
    (sorted : ∥ ∑ s, Σ ⨾ Γ ⊢ A : tSort s ∥)
    (stopped : ∥ stopped_head Σ Γ A u ∥)
    (found : product_under_lifts u = Some P) :
    ∥ applicable_product Σ Γ A P ∥.
Proof.
  destruct sorted as [[s hA]], stopped as [[at_sort _]].
  destruct (at_sort s hA) as [hu conv].
  destruct (product_under_lifts_typing Σ Γ u s P hu found)
    as [na [sa [sb [domain [codomain [[[[shape hd] hc] lower] compare]]]]]].
  apply sq. exists na, sa, sb, domain, codomain. refine ((((shape, hd), hc), _), _).
  - intros f hf. apply lower. exact (type_Conv Σ Γ f A u s hf hu conv).
  - intros f g. destruct (compare f g) as [at_product at_head]. split.
    + intros h. apply at_product. eapply conv_Conv; eassumption.
    + intros h. eapply conv_Conv; [exact (at_head h) | exact hA | now apply conv_Sym].
Qed.

Definition certified_product_exposure Γ A T (typed : ∥ Σ ⨾ Γ ⊢ A : T ∥)
    (sorted : ∥ ∑ s, Σ ⨾ Γ ⊢ A : tSort s ∥) :
    option ({ P : term & ∥ applicable_product Σ Γ A P ∥ }).
Proof.
  destruct (product_under_lifts A) as [P | ] eqn:direct.
  - assert (evidence : ∥ applicable_product Σ Γ A P ∥).
    { destruct sorted as [[s hA]]. exact (sq (product_under_lifts_typing Σ Γ A s P hA direct)). }
    exact (Some (existT _ P evidence)).
  - destruct (certified_stop_exposure Γ A T typed sorted) as [u stopped].
    destruct (product_under_lifts u) as [P | ] eqn:found; [ | exact None].
    exact (Some (existT _ P (stopped_product_typing sorted stopped found))).
Defined.
End Exposure.
