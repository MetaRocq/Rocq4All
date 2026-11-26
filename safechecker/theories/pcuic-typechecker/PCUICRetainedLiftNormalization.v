(* Distributed under the terms of the MIT license. *)
(** * Retained normalization at a stopped lift

    A value at a stopped lift retains its normalization at the underlying
    type. The lift contributes one node to the comparison measure. Stopping
    is certified separately from the weak-head grammar. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICPrimitiveFree PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion
  PCUICSafeConversionView PCUICSafeConversionComplete PCUICCertifiedComparisonOrder
  PCUICCertifiedHeadExposure.
From Stdlib Require Import Arith.PeanoNat.

Local Open Scope type_scope.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Section LiftNormalization.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Inductive retained_normalization (Γ : context) (value : term) : term -> sort -> Type :=
| retain_normal A s n nA :
    C.deep_normal Σ Γ value n A nA s ->
    retained_normalization Γ value A s
| retain_stopped_lift A s target :
    typing Σ Γ A (tSort s) ->
    wf_sort Σ target ->
    leq_sort (global_ext_constraints Σ) s target ->
    head_stopped Σ Γ (tUp s target A) ->
    retained_normalization Γ value A s ->
    retained_normalization Γ value (tUp s target A) target
| retain_exposed_type A head s head_sort :
    typing Σ Γ A (tSort s) ->
    typing Σ Γ head (tSort s) ->
    convSpec0 typing Σ Γ A head (tSort s) ->
    typing Σ Γ head (tSort head_sort) ->
    retained_normalization Γ value head head_sort ->
    retained_normalization Γ value A s.

Fixpoint retained_normalization_size {Γ value A s}
    (certificate : retained_normalization Γ value A s) : nat :=
  match certificate with
  | retain_normal _ _ _ _ normal =>
      comparison_certificate_size (pack_comparison_certificate normal)
  | retain_stopped_lift _ _ _ _ _ _ _ body =>
      S (retained_normalization_size body)
  | retain_exposed_type _ _ _ _ _ _ _ _ body =>
      S (retained_normalization_size body)
  end.

Lemma retained_stopped_lift_smaller Γ value A s target
    (sorted : typing Σ Γ A (tSort s)) (target_wf : wf_sort Σ target)
    (bound : leq_sort (global_ext_constraints Σ) s target)
    (stopped : head_stopped Σ Γ (tUp s target A))
    (body : retained_normalization Γ value A s) :
  retained_normalization_size body <
    retained_normalization_size
      (retain_stopped_lift Γ value A s target sorted target_wf bound stopped body).
Proof. apply Nat.lt_succ_diag_r. Qed.

Definition retain_blocked_product Γ value na sa sb source target A B
    (sorted : typing Σ Γ (tProd na sa sb A B) (tSort source))
    (target_wf : wf_sort Σ target)
    (bound : leq_sort (global_ext_constraints Σ) source target)
    (distinct : normal_sort_eqb Σ source target = false)
    (blocked : normal_sort_eqb Σ (Sort.sort_of_product sa target) target = false)
    (body : retained_normalization Γ value (tProd na sa sb A B) source) :
    retained_normalization Γ value (tUp source target (tProd na sa sb A B)) target :=
  retain_stopped_lift Γ value _ source target sorted target_wf bound
    (blocked_product_lift_no_step Σ Γ na sa sb source target A B distinct blocked)
    body.

(** The checks inspect only the product annotations. The successful branch
    retains the supplied child derivation verbatim. *)
Local Definition when_false {X : Type} (test : bool)
    (continue : test = false -> option X) : option X :=
  (if test as result return test = result -> option X
   then fun _ => None else continue) eq_refl.

Local Lemma when_false_success {X : Type} test continue (result : X) :
  when_false test continue = Some result ->
  exists checked : test = false, continue checked = Some result.
Proof. destruct test; cbn; [discriminate|eauto]. Qed.

Local Lemma when_false_run {X : Type} test (continue : test = false -> option X)
    (checked : test = false) :
  when_false test continue = continue checked.
Proof. subst test. reflexivity. Qed.

Definition try_retain_blocked_product Γ value na sa sb source target A B
    (sorted : typing Σ Γ (tProd na sa sb A B) (tSort source))
    (target_wf : wf_sort Σ target)
    (bound : leq_sort (global_ext_constraints Σ) source target)
    (body : retained_normalization Γ value (tProd na sa sb A B) source) :
    option (retained_normalization Γ value (tUp source target (tProd na sa sb A B)) target) :=
  when_false (normal_sort_eqb Σ source target) (fun distinct =>
    when_false (normal_sort_eqb Σ (Sort.sort_of_product sa target) target) (fun blocked =>
      Some (retain_blocked_product Γ value na sa sb source target A B
        sorted target_wf bound distinct blocked body))).

Lemma try_retain_blocked_product_success Γ value na sa sb source target A B
    sorted target_wf bound body distinct blocked :
  try_retain_blocked_product Γ value na sa sb source target A B sorted target_wf bound body =
  Some (retain_blocked_product Γ value na sa sb source target A B
    sorted target_wf bound distinct blocked body).
Proof.
  unfold try_retain_blocked_product.
  rewrite (when_false_run _ _ distinct), (when_false_run _ _ blocked).
  reflexivity.
Qed.

Lemma try_retain_blocked_product_size Γ value na sa sb source target A B sorted target_wf bound body result :
  try_retain_blocked_product Γ value na sa sb source target A B
    sorted target_wf bound body = Some result ->
  retained_normalization_size result = S (retained_normalization_size body).
Proof.
  unfold try_retain_blocked_product.
  intros found.
  apply when_false_success in found as [distinct found].
  apply when_false_success in found as [blocked found].
  inversion found. reflexivity.
Qed.

Record retained_normalization_result (Γ : context) (value A : term) : Type := {
  retained_sort : sort;
  retained_type_sorted : typing Σ Γ A (tSort retained_sort);
  retained_certificate : retained_normalization Γ value A retained_sort
}.

Definition retain_ordinary_normalization (normalize : C.DeepNormalizationIn Σ)
    Γ value A s (typed : typing Σ Γ value A)
    (sorted : typing Σ Γ A (tSort s)) : retained_normalization Γ value A s.
Proof.
  destruct (@C.deep_type_normalization_in cf gc Σ normalize Γ value A s typed sorted)
    as [nA [n normal]].
  exact (retain_normal Γ value A s n nA normal).
Defined.

(** Normalize only at the product below the lift. The requested sort of the
    original type can be convertible to the stored target sort, so the
    result carries its own sorting witness at that target. *)
Definition normalize_blocked_product_using Γ value na sa sb source target A B s
    (normalize_body : typing Σ Γ value (tProd na sa sb A B) ->
      typing Σ Γ (tProd na sa sb A B) (tSort source) ->
      retained_normalization Γ value (tProd na sa sb A B) source)
    (typed : typing Σ Γ value (tUp source target (tProd na sa sb A B)))
    (sorted : typing Σ Γ (tUp source target (tProd na sa sb A B)) (tSort s))
    (distinct : normal_sort_eqb Σ source target = false)
    (blocked : normal_sort_eqb Σ (Sort.sort_of_product sa target) target = false) :
    retained_normalization_result Γ value (tUp source target (tProd na sa sb A B)).
Proof.
  destruct (inversion_tUp sorted) as [body_sorted [target_wf bound]].
  pose (product := tProd na sa sb A B).
  pose (lowered := type_Lower Σ Γ value product source target typed body_sorted target_wf bound).
  refine {| retained_sort := target;
    retained_type_sorted := type_Up Σ Γ product source target body_sorted target_wf bound;
    retained_certificate := retain_blocked_product Γ value na sa sb source target A B
      body_sorted target_wf bound distinct blocked
      (normalize_body lowered body_sorted) |}.
Defined.

Definition try_normalize_blocked_product_using (normalize : C.DeepNormalizationIn Σ)
    Γ value A s : typing Σ Γ value A -> typing Σ Γ A (tSort s) ->
    option (retained_normalization_result Γ value A) :=
  match A as assigned return typing Σ Γ value assigned -> typing Σ Γ assigned (tSort s) ->
    option (retained_normalization_result Γ value assigned) with
  | tUp source target (tProd na sa sb domain codomain) => fun typed sorted =>
      when_false (normal_sort_eqb Σ source target) (fun distinct =>
        when_false (normal_sort_eqb Σ (Sort.sort_of_product sa target) target) (fun blocked =>
          Some (normalize_blocked_product_using Γ value na sa sb source target domain codomain s
            (retain_ordinary_normalization normalize Γ value (tProd na sa sb domain codomain) source)
            typed sorted distinct blocked)))
  | _ => fun _ _ => None
  end.

Definition normalize_retained_using (normalize : C.DeepNormalizationIn Σ)
    Γ value A s (typed : typing Σ Γ value A) (sorted : typing Σ Γ A (tSort s)) :
    retained_normalization_result Γ value A :=
  match try_normalize_blocked_product_using normalize Γ value A s typed sorted with
  | Some result => result
  | None =>
      {| retained_sort := s; retained_type_sorted := sorted;
         retained_certificate := retain_ordinary_normalization normalize Γ value A s typed sorted |}
  end.

Lemma normalize_retained_blocked_product normalize Γ value na sa sb source target A B s
    typed sorted distinct blocked :
  normalize_retained_using normalize Γ value (tUp source target (tProd na sa sb A B))
    s typed sorted =
  normalize_blocked_product_using Γ value na sa sb source target A B s
    (retain_ordinary_normalization normalize Γ value (tProd na sa sb A B) source)
    typed sorted distinct blocked.
Proof.
  unfold normalize_retained_using. cbn [try_normalize_blocked_product_using].
  rewrite (when_false_run _ _ distinct), (when_false_run _ _ blocked).
  reflexivity.
Qed.

(** A stopped lift reached by reduction is normalized at the exposed type.
    Keep the same-sort conversion so that comparison can report its verdict
    at the original assigned type. *)
Definition normalize_retained_at_exposed_type normalize Γ value A s head
    (typed : typing Σ Γ value A) (sorted : typing Σ Γ A (tSort s))
    (exposed : stopped_head Σ Γ A head) :
    retained_normalization Γ value A s :=
  let '(head_sorted, converts) := fst exposed s sorted in
  let at_head := type_Conv Σ Γ value A head s typed head_sorted converts in
  let result := normalize_retained_using normalize Γ value head s at_head head_sorted in
  retain_exposed_type Γ value A head s (retained_sort _ _ _ result)
    sorted head_sorted converts (retained_type_sorted _ _ _ result)
    (retained_certificate _ _ _ result).

Lemma normalize_retained_at_exposed_type_size normalize Γ value A s head
    (typed : typing Σ Γ value A) (sorted : typing Σ Γ A (tSort s))
    (exposed : stopped_head Σ Γ A head) :
  let '(head_sorted, converts) := fst exposed s sorted in
  let at_head := type_Conv Σ Γ value A head s typed head_sorted converts in
  let result := normalize_retained_using normalize Γ value head s at_head head_sorted in
  retained_normalization_size (normalize_retained_at_exposed_type normalize Γ value A s head
    typed sorted exposed) =
  S (retained_normalization_size (retained_certificate _ _ _ result)).
Proof. unfold normalize_retained_at_exposed_type. destruct (fst exposed s sorted). reflexivity. Qed.

(** The recursive branch choices remain in Type. The typing and
    normalization witnesses for those choices may be squashed. *)
Inductive retained_route : term -> sort -> Type :=
| route_normal A s : retained_route A s
| route_lift A s target : retained_route A s -> retained_route (tUp s target A) target
| route_exposed A head s head_sort : retained_route head head_sort -> retained_route A s.

Definition normalized_value Γ value A s : Prop :=
  ∥ { n : normal_form & { nA : normal_form & C.deep_normal Σ Γ value n A nA s } } ∥.

Fixpoint route_supported_with
    (leaf : context -> term -> term -> sort -> Prop) Γ value {A s} (route : retained_route A s) : Prop :=
  match route with
  | route_normal A s => leaf Γ value A s
  | route_lift A s target body =>
      ∥ typing Σ Γ A (tSort s) * wf_sort Σ target *
        leq_sort (global_ext_constraints Σ) s target *
        head_stopped Σ Γ (tUp s target A) ∥ /\ route_supported_with leaf Γ value body
  | route_exposed A head s head_sort body =>
      ∥ typing Σ Γ A (tSort s) * typing Σ Γ head (tSort s) *
        convSpec0 typing Σ Γ A head (tSort s) *
        typing Σ Γ head (tSort head_sort) ∥ /\ route_supported_with leaf Γ value body
  end.

Definition route_supported Γ value {A s} (route : retained_route A s) : Prop :=
  route_supported_with normalized_value Γ value route.

Fixpoint route_of_certificate {Γ value A s}
    (certificate : retained_normalization Γ value A s) : retained_route A s :=
  match certificate with
  | retain_normal A s _ _ _ => route_normal A s
  | retain_stopped_lift A s target _ _ _ _ body =>
      route_lift A s target (route_of_certificate body)
  | retain_exposed_type A head s head_sort _ _ _ _ body =>
      route_exposed A head s head_sort (route_of_certificate body)
  end.

Fixpoint certificate_supports_route {Γ value A s}
    (certificate : retained_normalization Γ value A s) :
    route_supported Γ value (route_of_certificate certificate) :=
  match certificate with
  | retain_normal _ _ n nA normal => sq (existT _ n (existT _ nA normal))
  | retain_stopped_lift _ _ _ sorted target_wf bound stopped body =>
      conj (sq (((sorted, target_wf), bound), stopped)) (certificate_supports_route body)
  | retain_exposed_type _ _ _ _ sorted head_sorted converts head_sorted' body =>
      conj (sq (((sorted, head_sorted), converts), head_sorted')) (certificate_supports_route body)
  end.

Definition retained_leaf_comparator_with (leaf : context -> term -> term -> sort -> Prop) : Type :=
  forall Γ value other A s,
    leaf Γ value A s ->
    ∥ typing Σ Γ value A ∥ ->
    ∥ typing Σ Γ other A ∥ ->
    ∥ typing Σ Γ A (tSort s) ∥ ->
    conversion_result (∥ convSpec0 typing Σ Γ value other A ∥).

Definition retained_leaf_comparator := retained_leaf_comparator_with normalized_value.

Local Definition retype_answer {P Q : Type} (to_parent : P -> Q) (to_child : Q -> P)
    (answer : conversion_result P) : conversion_result Q :=
  match answer with
  | ConvSuccess yes => ConvSuccess (to_parent yes)
  | ConvError error no => ConvError error (fun converted => no (to_child converted))
  end.

Local Lemma retype_answer_agrees {P Q : Type} to_parent to_child
    (answer : conversion_result P) :
  conversion_answer (@retype_answer P Q to_parent to_child answer) = conversion_answer answer.
Proof. destruct answer; reflexivity. Qed.

(** The leaf predicate determines what normalization evidence a backend
    needs. Lift and exposure nodes transport its verdict without inspecting
    that evidence or requiring a legacy normalization derivation. *)
Definition compare_retained_route_with {leaf}
    (compare_leaf : retained_leaf_comparator_with leaf) Γ value A s (route : retained_route A s) :
    route_supported_with leaf Γ value route ->
    forall other,
      ∥ typing Σ Γ value A ∥ ->
      ∥ typing Σ Γ other A ∥ ->
      ∥ typing Σ Γ A (tSort s) ∥ ->
      conversion_result (∥ convSpec0 typing Σ Γ value other A ∥).
Proof.
  induction route as [A s | A s target body compare_body |
    A head s head_sort body compare_body].
  - intros normal other left right sorted.
    exact (compare_leaf Γ value other A s normal left right sorted).
  - intros [lift body_ok] other left right _.
    assert (sorted : ∥ typing Σ Γ A (tSort s) ∥).
    { exact (map_squash (fun facts => fst (fst (fst facts))) lift). }
    assert (lower : forall t, ∥ typing Σ Γ t (tUp s target A) ∥ -> ∥ typing Σ Γ t A ∥).
    { intros t [typed]. destruct lift as [[[[sorted' target_wf] bound] _]].
      exact (sq (type_Lower Σ Γ t A s target typed sorted' target_wf bound)). }
    refine (retype_answer _ _
      (compare_body body_ok other (lower value left) (lower other right) sorted)).
    + intros [converted]. destruct lift as [[[[sorted' target_wf] bound] _]].
      exact (sq (conv_Raise typing Σ Γ value other A s target converted sorted' target_wf bound)).
    + intros [converted]. destruct lift as [[[[sorted' target_wf] bound] _]].
      exact (sq (conv_Lower typing Σ Γ value other A s target converted sorted' target_wf bound)).
  - intros [change_type body_ok] other left right _.
    assert (sorted : ∥ typing Σ Γ head (tSort head_sort) ∥).
    { exact (map_squash snd change_type). }
    assert (at_head : forall t, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ t head ∥).
    { intros t [typed]. destruct change_type as [[[[_ head_sorted] converts] _]].
      exact (sq (type_Conv Σ Γ t A head s typed head_sorted converts)). }
    refine (retype_answer _ _
      (compare_body body_ok other (at_head value left) (at_head other right) sorted)).
    + intros [converted]. destruct change_type as [[[[original_sorted _] converts] _]].
      exact (sq (conv_Conv typing Σ Γ value other head A s converted original_sorted
        (conv_Sym typing Σ Γ A head (tSort s) converts))).
    + intros [converted]. destruct change_type as [[[[_ head_sorted] converts] _]].
      exact (sq (conv_Conv typing Σ Γ value other A head s converted head_sorted converts)).
Defined.

Definition compare_retained_route_using := @compare_retained_route_with normalized_value.

Section Comparison.
Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥)
  (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ C.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Definition compare_retained_leaf : retained_leaf_comparator.
Proof.
  intros Γ value other A s normal left right sorted.
    pose (problem := {| problem_context := Γ; problem_left := value;
      problem_right := other; problem_type := A; problem_sort := s;
      problem_kind := CompareValue; problem_left_typed := left;
      problem_right_typed := right; problem_type_sorted := sorted |}).
    assert (supported : view_problem_supported problem).
    { destruct normal as [[n [nA normal]]].
      apply sq. exists (pack_comparison_certificate normal).
      left. exists s, n, nA, normal. split; reflexivity. }
    pose (compare := certified_view_comparison wfΣ hInj hHeads hNorm hComparison).
    exact (retained_value_decision problem eq_refl
      (solve_retained_view_problem_with_guards_using wfΣ hInj hHeads hNorm hComparison
        compare (structural_guard_attempt wfΣ hInj hHeads hNorm hComparison compare)
        problem supported)).
Defined.

Definition compare_retained_route :=
  compare_retained_route_using compare_retained_leaf.

Definition compare_from_retained_normalization Γ value A s
    (certificate : retained_normalization Γ value A s) :=
  compare_retained_route Γ value A s (route_of_certificate certificate)
    (certificate_supports_route certificate).

Lemma compare_stopped_lift_answer Γ value A s target
    (sorted : typing Σ Γ A (tSort s)) (target_wf : wf_sort Σ target)
    (bound : leq_sort (global_ext_constraints Σ) s target)
    (stopped : head_stopped Σ Γ (tUp s target A))
    (body : retained_normalization Γ value A s) other
    (left : ∥ typing Σ Γ value (tUp s target A) ∥)
    (right : ∥ typing Σ Γ other (tUp s target A) ∥)
    (lift_sorted : ∥ typing Σ Γ (tUp s target A) (tSort target) ∥) :
  conversion_answer (compare_from_retained_normalization Γ value _ _
    (retain_stopped_lift Γ value A s target sorted target_wf bound stopped body)
    other left right lift_sorted) =
  conversion_answer (compare_from_retained_normalization Γ value A s body other
    (map_squash (fun typed => type_Lower Σ Γ value A s target typed sorted target_wf bound) left)
    (map_squash (fun typed => type_Lower Σ Γ other A s target typed sorted target_wf bound) right)
    (sq sorted)).
Proof.
  unfold compare_from_retained_normalization.
  cbn [route_of_certificate certificate_supports_route].
  unfold compare_retained_route, compare_retained_route_using, compare_retained_route_with at 1.
  cbn [retained_route_rect].
  rewrite retype_answer_agrees. apply conversion_result_answer_agrees.
Qed.

(** Entry point for callers that have proof-relevant typing and normalization.
    The result of normalization is passed directly to retained comparison. *)
Definition compare_after_retained_normalization (normalize : C.DeepNormalizationIn Σ)
    Γ value other A s (typed : typing Σ Γ value A)
    (right : ∥ typing Σ Γ other A ∥) (sorted : typing Σ Γ A (tSort s)) :
    conversion_result (∥ convSpec0 typing Σ Γ value other A ∥) :=
  let result := normalize_retained_using normalize Γ value A s typed sorted in
  compare_from_retained_normalization Γ value A (retained_sort _ _ _ result)
    (retained_certificate _ _ _ result) other (sq typed) right
    (sq (retained_type_sorted _ _ _ result)).

Definition compare_after_stopped_exposure (normalize : C.DeepNormalizationIn Σ)
    Γ value other A s head (typed : typing Σ Γ value A)
    (right : ∥ typing Σ Γ other A ∥) (sorted : typing Σ Γ A (tSort s))
    (exposed : stopped_head Σ Γ A head) :
    conversion_result (∥ convSpec0 typing Σ Γ value other A ∥) :=
  compare_from_retained_normalization Γ value A s
    (normalize_retained_at_exposed_type normalize Γ value A s head typed sorted exposed)
    other (sq typed) right (sq sorted).

Lemma compare_after_stopped_exposure_agrees normalize Γ value other A s head
    (typed : typing Σ Γ value A) (right : ∥ typing Σ Γ other A ∥)
    (sorted : typing Σ Γ A (tSort s)) (exposed : stopped_head Σ Γ A head) :
  conversion_answer (compare_after_stopped_exposure normalize Γ value other A s head
    typed right sorted exposed) =
  conversion_answer (isconv_term_view wfΣ hInj hHeads hNorm hComparison (sq typed) right (sq sorted)).
Proof. apply conversion_result_answer_agrees. Qed.

Definition stopped_product_route A s na sa sb source target domain codomain :
    retained_route A s :=
  let product := tProd na sa sb domain codomain in
  route_exposed A (tUp source target product) s target
    (route_lift product source target (route_normal product source)).

Lemma stopped_product_route_supported_with
    (leaf : context -> term -> term -> sort -> Prop) Γ value A s na sa sb source target domain codomain
    (typed : ∥ typing Σ Γ value A ∥)
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (exposed : ∥ stopped_head Σ Γ A (tUp source target (tProd na sa sb domain codomain)) ∥)
    (normalize_body :
      ∥ typing Σ Γ value (tProd na sa sb domain codomain) ∥ ->
      ∥ typing Σ Γ (tProd na sa sb domain codomain) (tSort source) ∥ ->
      leaf Γ value (tProd na sa sb domain codomain) source) :
  route_supported_with leaf Γ value (stopped_product_route A s na sa sb source target domain codomain).
Proof.
  destruct typed as [typed], sorted as [sorted], exposed as [[at_sort stopped]].
  destruct (at_sort s sorted) as [head_sorted converts].
  destruct (inversion_tUp head_sorted) as [body_sorted [target_wf bound]].
  pose (product := tProd na sa sb domain codomain).
  pose (head := tUp source target product).
  pose (at_head := type_Conv Σ Γ value A head s typed head_sorted converts).
  pose (at_body := type_Lower Σ Γ value product source target at_head body_sorted target_wf bound).
  split.
  - exact (sq (((sorted, head_sorted), converts),
      type_Up Σ Γ product source target body_sorted target_wf bound)).
  - split.
    + exact (sq (((body_sorted, target_wf), bound), stopped)).
    + exact (normalize_body (sq at_body) (sq body_sorted)).
Qed.

(** A backend can supply normalization and comparison at the exposed product
    directly. Returning [None] leaves its ordinary comparison path available. *)
Definition try_compare_at_stopped_product_with {leaf}
    (compare_leaf : retained_leaf_comparator_with leaf)
    (normalize_body : forall Γ value na sa sb domain codomain source,
      ∥ typing Σ Γ value (tProd na sa sb domain codomain) ∥ ->
      ∥ typing Σ Γ (tProd na sa sb domain codomain) (tSort source) ∥ ->
      leaf Γ value (tProd na sa sb domain codomain) source)
    Γ value other A s head
    (left : ∥ typing Σ Γ value A ∥) (right : ∥ typing Σ Γ other A ∥)
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (exposed : ∥ stopped_head Σ Γ A head ∥) :
    option (conversion_result (∥ convSpec0 typing Σ Γ value other A ∥)) :=
  match head as code return ∥ stopped_head Σ Γ A code ∥ ->
      option (conversion_result (∥ convSpec0 typing Σ Γ value other A ∥)) with
  | tUp source target (tProd na sa sb domain codomain) => fun stopped =>
      when_false (normal_sort_eqb Σ source target) (fun _ =>
        when_false (normal_sort_eqb Σ (Sort.sort_of_product sa target) target) (fun _ =>
          Some (compare_retained_route_with compare_leaf Γ value A s
            (stopped_product_route A s na sa sb source target domain codomain)
            (stopped_product_route_supported_with leaf Γ value A s na sa sb source target domain codomain
              left sorted stopped (normalize_body Γ value na sa sb domain codomain source))
            other left right sorted)))
  | _ => fun _ => None
  end exposed.

Lemma try_compare_at_blocked_product_with {leaf} compare_leaf normalize_body
    Γ value other A s na sa sb source target domain codomain left right sorted exposed :
  normal_sort_eqb Σ source target = false ->
  normal_sort_eqb Σ (Sort.sort_of_product sa target) target = false ->
  exists answer,
    @try_compare_at_stopped_product_with leaf compare_leaf normalize_body Γ value other A s
      (tUp source target (tProd na sa sb domain codomain)) left right sorted exposed = Some answer.
Proof.
  intros distinct blocked.
  cbn [try_compare_at_stopped_product_with].
  rewrite (when_false_run _ _ distinct), (when_false_run _ _ blocked).
  eexists; reflexivity.
Qed.

Definition stopped_product_route_supported_using :=
  stopped_product_route_supported_with normalized_value.

Definition try_compare_at_stopped_product_using :=
  @try_compare_at_stopped_product_with normalized_value.

Lemma normalize_product_leaf Γ value na sa sb domain codomain source :
  ∥ typing Σ Γ value (tProd na sa sb domain codomain) ∥ ->
  ∥ typing Σ Γ (tProd na sa sb domain codomain) (tSort source) ∥ ->
  normalized_value Γ value (tProd na sa sb domain codomain) source.
Proof.
  intros [typed] [sorted]. destruct hNorm as [normalize].
  destruct (@C.deep_type_normalization_in cf gc Σ normalize Γ value
    (tProd na sa sb domain codomain) source typed sorted) as [nA [n normal]].
  exact (sq (existT _ n (existT _ nA normal))).
Qed.

Definition try_compare_at_stopped_product :=
  try_compare_at_stopped_product_using compare_retained_leaf normalize_product_leaf.

Lemma try_compare_at_blocked_product Γ value other A s na sa sb source target domain codomain
    left right sorted exposed :
  normal_sort_eqb Σ source target = false ->
  normal_sort_eqb Σ (Sort.sort_of_product sa target) target = false ->
  exists answer,
    try_compare_at_stopped_product Γ value other A s
      (tUp source target (tProd na sa sb domain codomain)) left right sorted exposed = Some answer.
Proof.
  unfold try_compare_at_stopped_product, try_compare_at_stopped_product_using.
  apply try_compare_at_blocked_product_with.
Qed.

(** Start with the same squashed typing interface as ordinary conversion.
    Exposure computes the head outside the squash and certifies how to
    transport typing and both comparison verdicts inside it. *)
Definition try_compare_after_certified_exposure : typed_view_attempt (Σ := Σ) :=
  fun Γ value other A s left right sorted =>
    let '(existT head exposed) := certified_stop_exposure wfΣ hInj hHeads hNorm hComparison
      Γ A (tSort s) sorted (map_squash (fun typed => existT _ s typed) sorted) in
    try_compare_at_stopped_product Γ value other A s head left right sorted exposed.

Definition compare_with_stopped_products : typed_view_comparator (Σ := Σ) :=
  fun Γ value other A s left right sorted =>
    match try_compare_after_certified_exposure Γ value other A s left right sorted with
    | Some verdict => verdict
    | None => isconv_term_view wfΣ hInj hHeads hNorm hComparison left right sorted
    end.

Lemma compare_with_stopped_products_agrees Γ value other A s left right sorted :
  conversion_answer (compare_with_stopped_products Γ value other A s left right sorted) =
  conversion_answer (isconv_term_view wfΣ hInj hHeads hNorm hComparison left right sorted).
Proof. apply conversion_result_answer_agrees. Qed.
End Comparison.
End LiftNormalization.
