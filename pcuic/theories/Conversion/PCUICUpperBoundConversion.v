(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
  PCUICUpperBoundTyping PCUICUpperBoundInjectivity.
From MetaRocq.PCUIC Require Export PCUICUpperBoundEquality.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

Section Typed.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Congruence in substitution images only needs syntax from this fragment.
    Typing supplies that syntax, including all dependent annotation fields. *)
Theorem upper_typing_substitution_congruence {Γ t A} : upper_typing Σ Γ t A ->
  forall σ τ, upper_pointwise_conversion (Σ := Σ) σ τ ->
  upper_conversion Σ t.[σ] t.[τ].
Proof.
  intro typed. induction typed; intros σ τ equal; cbn [inst]; try rw !up_Up.
  - apply equal.
  - constructor.
  - apply uc_prod; [reflexivity|apply IHtyped1; assumption|].
    apply IHtyped2, upper_pointwise_up. assumption.
  - apply uc_lambda; [reflexivity|apply IHtyped1; assumption| |].
    + apply IHtyped2, upper_pointwise_up. assumption.
    + apply IHtyped3, upper_pointwise_up. assumption.
  - apply uc_app; [reflexivity|apply IHtyped1; assumption| |apply IHtyped3; assumption|apply IHtyped4; assumption].
    apply IHtyped2, upper_pointwise_up. assumption.
  - apply IHtyped. assumption.
  - apply IHtyped1. assumption.
  - apply IHtyped1. assumption.
Qed.

Corollary upper_typing_substitution_congruence1 {Γ na s A t B u v} :
  upper_typing Σ (Γ ,, vass na s A) t B -> upper_conversion Σ u v ->
  upper_conversion Σ (subst10 u t) (subst10 v t).
Proof.
  intros typed equal. unfold subst10. sigma.
  apply (upper_typing_substitution_congruence typed), upper_pointwise_single. assumption.
Qed.

(** Typed endpoints can have distinct but convertible types, as happens when
    reducing an argument of a dependent application. Each endpoint carries its
    own cumulative derivation; no old exact-typing premise occurs. *)
Record upper_typed_conversion Γ t A u B : Prop := {
  utc_left : upper_typing Σ Γ t A;
  utc_right : upper_typing Σ Γ u B;
  utc_terms : upper_conversion Σ t u;
  utc_types : upper_conversion Σ A B
}.

Lemma upper_typed_conversion_refl {Γ t A} : upper_typing Σ Γ t A ->
  upper_typed_conversion Γ t A t A.
Proof. intro typed. constructor; try assumption; constructor. Qed.

Lemma upper_typed_conversion_sym {Γ t A u B} : upper_typed_conversion Γ t A u B ->
  upper_typed_conversion Γ u B t A.
Proof. intros [left right terms types]. constructor; try assumption; apply uc_sym; assumption. Qed.

Lemma upper_typed_conversion_trans {Γ t A u B v C} :
  upper_typed_conversion Γ t A u B -> upper_typed_conversion Γ u B v C ->
  upper_typed_conversion Γ t A v C.
Proof.
  intros [lt lu tu ab] [ru rv uv bc]. constructor; try assumption;
    eapply uc_trans; eassumption.
Qed.

Theorem upper_typed_conversion_substitution {Γ t A u B Δ σ} :
  upper_typed_conversion Γ t A u B -> upper_substitution (Σ := Σ) Γ Δ σ ->
  upper_typed_conversion Δ t.[σ] A.[σ] u.[σ] B.[σ].
Proof.
  intros [lt ru terms types] mapping. constructor.
  - exact (upper_typing_substitution lt Δ σ mapping).
  - exact (upper_typing_substitution ru Δ σ mapping).
  - exact (upper_conversion_substitution terms σ).
  - exact (upper_conversion_substitution types σ).
Qed.

Theorem upper_typed_conversion_substitution_pair {Γ t A u B Δ σ τ} :
  upper_wf_context Σ Γ -> upper_typed_conversion Γ t A u B ->
  upper_substitution (Σ := Σ) Γ Δ σ -> upper_substitution (Σ := Σ) Γ Δ τ ->
  upper_pointwise_conversion (Σ := Σ) σ τ ->
  upper_typed_conversion Δ t.[σ] A.[σ] u.[τ] B.[τ].
Proof.
  intros valid [lt ru terms types] left right equal. constructor.
  - exact (upper_typing_substitution lt Δ σ left).
  - exact (upper_typing_substitution ru Δ τ right).
  - eapply uc_trans; [exact (upper_conversion_substitution terms σ)|].
    exact (upper_typing_substitution_congruence ru σ τ equal).
  - eapply uc_trans; [exact (upper_conversion_substitution types σ)|].
    destruct (upper_typing_validity ru valid) as [s sorted].
    exact (upper_typing_substitution_congruence sorted σ τ equal).
Qed.

Theorem upper_typed_beta {Γ na sa sb A B na' sa' sb' A' B' t u T} :
  upper_typing Σ Γ (tApp na sa sb A B (tLambda na' sa' sb' A' B' t) u) T ->
  upper_typed_conversion Γ
    (tApp na sa sb A B (tLambda na' sa' sb' A' B' t) u) T (subst10 u t) T.
Proof.
  intro typed. constructor; [exact typed|exact (upper_typing_beta typed)|apply uc_beta|constructor].
Qed.

Theorem upper_application_argument_conversion {Γ na sa sb A B f u v} :
  isSortRelOpt sa (Some (binder_relevance na)) ->
  upper_typing Σ Γ A (tSort sa) ->
  upper_typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
  upper_typing Σ Γ f (tProd na sa sb A B) ->
  upper_typing Σ Γ u A -> upper_typing Σ Γ v A -> upper_conversion Σ u v ->
  upper_typed_conversion Γ (tApp na sa sb A B f u) (subst10 u B)
    (tApp na sa sb A B f v) (subst10 v B).
Proof.
  intros relevance domain codomain fn left right equal. constructor.
  - eapply ut_app; eassumption.
  - eapply ut_app; eassumption.
  - apply uc_app; [reflexivity|apply uc_refl|apply uc_refl|apply uc_refl|exact equal].
  - exact (upper_typing_substitution_congruence1 codomain equal).
Qed.

(** For types at different upper bounds, semantic equality of those bounds
    is unnecessary. Keep the endpoint sortings separate. *)
Definition upper_type_conversion Γ A B : Prop :=
  (exists s, upper_typing Σ Γ A (tSort s)) /\
  (exists r, upper_typing Σ Γ B (tSort r)) /\ upper_conversion Σ A B.

Lemma upper_type_conversion_refl {Γ A s} : upper_typing Σ Γ A (tSort s) ->
  upper_type_conversion Γ A A.
Proof. intro typed. split; [now exists s|]. split; [now exists s|constructor]. Qed.

Lemma upper_type_conversion_sym {Γ A B} : upper_type_conversion Γ A B ->
  upper_type_conversion Γ B A.
Proof. intros [left [right equal]]. split; [exact right|]. split; [exact left|now apply uc_sym]. Qed.

Lemma upper_type_conversion_trans {Γ A B C} : upper_type_conversion Γ A B ->
  upper_type_conversion Γ B C -> upper_type_conversion Γ A C.
Proof.
  intros [left [middle ab]] [middle' [right bc]]. split; [exact left|].
  split; [exact right|eapply uc_trans; eassumption].
Qed.

Lemma upper_type_conversion_common_bound {Γ A B s r bound} :
  upper_typing Σ Γ A (tSort s) -> upper_typing Σ Γ B (tSort r) ->
  upper_conversion Σ A B -> leq_sort Σ s bound -> leq_sort Σ r bound ->
  wf_sort Σ bound -> upper_typed_conversion Γ A (tSort bound) B (tSort bound).
Proof.
  intros left right equal sl rl valid. constructor.
  - eapply ut_promote; eassumption.
  - eapply ut_promote; eassumption.
  - exact equal.
  - constructor.
Qed.

Theorem upper_type_conversion_substitution {Γ A B Δ σ} :
  upper_type_conversion Γ A B -> upper_substitution (Σ := Σ) Γ Δ σ ->
  upper_type_conversion Δ A.[σ] B.[σ].
Proof.
  intros [[s left] [[r right] equal]] mapping. split.
  - exists s. exact (upper_typing_substitution left Δ σ mapping).
  - split.
    + exists r. exact (upper_typing_substitution right Δ σ mapping).
    + exact (upper_conversion_substitution equal σ).
Qed.
End Typed.

Arguments utc_left {cf Σ Γ t A u B} _.
Arguments utc_right {cf Σ Γ t A u B} _.
Arguments utc_terms {cf Σ Γ t A u B} _.
Arguments utc_types {cf Σ Γ t A u B} _.

Section TypedInjectivity.
Context {Σ : global_env_ext}.
Corollary upper_typed_product_injectivity {cf : checker_flags} {Γ Δ na sa sb A B T na' sa' sb' A' B' T'} :
  upper_typing Σ Γ (tProd na sa sb A B) T -> upper_typing Σ Δ (tProd na' sa' sb' A' B') T' ->
  upper_conversion Σ (tProd na sa sb A B) (tProd na' sa' sb' A' B') ->
  eq_binder_annot na na' /\ upper_conversion Σ A A' /\ upper_conversion Σ B B'.
Proof.
  intros left right equal. eapply upper_conversion_product_injectivity;
    [exact (upper_typing_fragment left)|exact (upper_typing_fragment right)|exact equal].
Qed.
End TypedInjectivity.
