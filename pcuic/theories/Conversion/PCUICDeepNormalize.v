(* Distributed under the terms of the MIT license. *)
(** Deep normalization for the fully annotated syntax.

    The normalizer consumes an algorithmic typing derivation. Consequently
    its expected type is fixed by the subject, instead of being chosen by a
    declarative derivation. [deep_normalize] is the adapter from an arbitrary
    declarative derivation: it strips trailing cumulativity first. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICCumulativitySpec PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms
  PCUICNormalFormEquality PCUICAlgoTyping.

Set Default Goal Selector "!".

(** The first component is the normal form of the subject and the second is
    the normal form of its canonical type. *)
Class DeepNormalizer {cf : checker_flags} (Σ : global_env_ext) := {
  normalize_annotated :
    forall Γ t A, algo_typing Σ Γ t A -> normal_form * normal_form
}.

Arguments normalize_annotated {cf Σ _ Γ t A} _.

Definition deep_normalize {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizer Σ} {Γ t A} (ht : typing Σ Γ t A) :
    normal_form * normal_form :=
  normalize_annotated (typing_to_algo ht).π2.1.

Definition deep_nf {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizer Σ} {Γ t A} (ht : typing Σ Γ t A) : normal_form :=
  (deep_normalize ht).1.

Definition deep_nf_type {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizer Σ} {Γ t A} (ht : typing Σ Γ t A) : normal_form :=
  (deep_normalize ht).2.

(** Semantic contract of a deep normalizer. Completeness and soundness are
    phrased at an arbitrary declarative expected type, while computation uses
    the unique algorithmic type. The last field is the stability property
    supplied by annotated typing uniqueness. *)
Class DeepNormalizationCorrect {cf : checker_flags} (Σ : global_env_ext)
    (norm : DeepNormalizer Σ) := {
  deep_nf_complete :
    forall Γ pb t u A (ht : typing Σ Γ t A) (hu : typing Σ Γ u A),
      cumulSpec0 typing Σ Γ pb t u A ->
      normal_form_eqb Σ (deep_nf ht) (deep_nf hu) = true;
  deep_nf_sound :
    forall Γ pb t u A (ht : typing Σ Γ t A) (hu : typing Σ Γ u A),
      normal_form_eqb Σ (deep_nf ht) (deep_nf hu) = true ->
      cumulSpec0 typing Σ Γ pb t u A;
  deep_nf_type_stable :
    forall Γ t A B (ht : typing Σ Γ t A) (ht' : typing Σ Γ t B),
      normal_form_eqb Σ (deep_nf_type ht) (deep_nf_type ht') = true
}.

Arguments deep_nf_complete {cf Σ norm _ Γ pb t u A} ht hu _.
Arguments deep_nf_sound {cf Σ norm _ Γ pb t u A} ht hu _.
Arguments deep_nf_type_stable {cf Σ norm _ Γ t A B} ht ht'.

Lemma deep_nf_unique {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizer Σ} {ok : DeepNormalizationCorrect Σ norm}
    {Γ t A} (ht ht' : typing Σ Γ t A) :
  normal_form_eqb Σ (deep_nf ht) (deep_nf ht') = true.
Proof.
  apply (deep_nf_complete (pb := Conv)).
  apply cumul_Refl. exact ht.
Qed.

Lemma deep_normalize_stable {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizer Σ} {ok : DeepNormalizationCorrect Σ norm}
    {Γ t A B} (ht : typing Σ Γ t A) (ht' : typing Σ Γ t B) :
  normal_form_eqb Σ (deep_nf_type ht) (deep_nf_type ht') = true.
Proof. exact (deep_nf_type_stable ht ht'). Qed.
