(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus
  PCUICUpperBoundEquality PCUICUpperBoundSubtyping PCUICUpperBoundTyping
  PCUICUpperBoundContext.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

Section Narrowing.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma upper_context_mapping_subtype_ass {Γ Δ na nb s r A B} :
  upper_context_mapping (Σ := Σ) Γ Δ -> upper_typing Σ Γ A (tSort s) ->
  upper_subtype Σ B A ->
  upper_context_mapping (Σ := Σ) (Γ ,, vass na s A) (Δ ,, vass nb r B).
Proof.
  intros mapping sorted ordered i T look. inversion look; subst.
  - eapply ut_subsume.
    + apply ut_rel. constructor.
    + exact (upper_typing_weaken nb r B (upper_context_mapping_typing mapping sorted)).
    + apply upper_subtype_substitution. exact ordered.
  - exact (upper_typing_weaken nb r B (mapping _ _ H5)).
Qed.

(** [upper_context_narrowing Γ Δ] means that Δ is the narrower destination.
    Both declarations are checked in their own prefixes; subsequent declarations
    may depend on the narrowed assumptions. This is deliberately directional. *)
Inductive upper_context_narrowing : context -> context -> Prop :=
| ucn_nil : upper_context_narrowing [] []
| ucn_ass Γ Δ na nb s r A B :
    upper_context_narrowing Γ Δ ->
    isSortRelOpt s (Some (binder_relevance na)) ->
    isSortRelOpt r (Some (binder_relevance nb)) ->
    upper_typing Σ Γ A (tSort s) -> upper_typing Σ Δ B (tSort r) ->
    eq_binder_annot na nb -> upper_subtype Σ B A ->
    upper_context_narrowing (Γ ,, vass na s A) (Δ ,, vass nb r B).

Lemma upper_context_narrowing_valid {Γ Δ} : upper_context_narrowing Γ Δ ->
  upper_wf_context Σ Γ /\ upper_wf_context Σ Δ.
Proof.
  intro narrowed. induction narrowed.
  - split; constructor.
  - destruct IHnarrowed. split; constructor; assumption.
Qed.
Lemma upper_context_narrowing_refl {Γ} : upper_wf_context Σ Γ -> upper_context_narrowing Γ Γ.
Proof. intro valid. induction valid; constructor; auto using upper_subtype_refl. Qed.
Lemma upper_context_narrowing_trans {Γ Δ} : upper_context_narrowing Γ Δ ->
  forall Ξ, upper_context_narrowing Δ Ξ -> upper_context_narrowing Γ Ξ.
Proof.
  intro first. induction first; intros Ξ second; inversion second; subst.
  - constructor.
  - econstructor; try eassumption.
    + apply IHfirst. assumption.
    + unfold eq_binder_annot in *. congruence.
    + eapply upper_subtype_trans; eassumption.
Qed.
Theorem upper_context_narrowing_mapping {Γ Δ} : upper_context_narrowing Γ Δ ->
  upper_context_mapping (Σ := Σ) Γ Δ.
Proof.
  intro narrowed. induction narrowed.
  - apply upper_context_mapping_refl.
  - eapply upper_context_mapping_subtype_ass; eassumption.
Qed.
Theorem upper_typing_narrowing {Γ Δ t A} : upper_context_narrowing Γ Δ ->
  upper_typing Σ Γ t A -> upper_typing Σ Δ t A.
Proof.
  intro narrowed. apply upper_context_mapping_typing, upper_context_narrowing_mapping. exact narrowed.
Qed.
Theorem upper_context_conversion_narrowing {Γ Δ} : upper_context_conversion (Σ := Σ) Γ Δ ->
  upper_context_narrowing Γ Δ.
Proof.
  intro equal. induction equal; constructor; try assumption.
  apply upper_subtype_conversion, uc_sym. assumption.
Qed.
End Narrowing.
