(* Distributed under the terms of the MIT license. *)
(** Algorithmic conversion by deep normalization. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms
  PCUICDeepNormalize.

Set Default Goal Selector "!".

Definition algo_conv {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizer Σ} {Γ t u A}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) : bool :=
  normal_form_eqb Σ (deep_nf ht) (deep_nf hu).

Theorem algo_conv_correct {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizer Σ} {ok : DeepNormalizationCorrect Σ norm}
    {Γ pb t u A} (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
  (algo_conv ht hu = true -> cumulSpec0 typing Σ Γ pb t u A) *
  (cumulSpec0 typing Σ Γ pb t u A -> algo_conv ht hu = true).
Proof.
  split.
  - exact (deep_nf_sound ht hu).
  - exact (deep_nf_complete ht hu).
Qed.

Corollary algo_conv_sound {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizer Σ} {ok : DeepNormalizationCorrect Σ norm}
    {Γ pb t u A} (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
  algo_conv ht hu = true -> cumulSpec0 typing Σ Γ pb t u A.
Proof. exact (algo_conv_correct (pb := pb) ht hu).1. Qed.

Corollary algo_conv_complete {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizer Σ} {ok : DeepNormalizationCorrect Σ norm}
    {Γ pb t u A} (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
  cumulSpec0 typing Σ Γ pb t u A -> algo_conv ht hu = true.
Proof. exact (algo_conv_correct (pb := pb) ht hu).2. Qed.

Definition algo_conv_dec {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizer Σ} {ok : DeepNormalizationCorrect Σ norm}
    {Γ pb t u A} (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
  cumulSpec0 typing Σ Γ pb t u A +
  (cumulSpec0 typing Σ Γ pb t u A -> False).
Proof.
  destruct (algo_conv ht hu) eqn:e.
  - left. now apply (algo_conv_sound ht hu).
  - right. intro h. apply (algo_conv_complete ht hu) in h. congruence.
Defined.

Lemma algo_conv_dec_answer {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizer Σ} {ok : DeepNormalizationCorrect Σ norm}
    {Γ pb t u A} (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) :
  (match algo_conv_dec (pb := pb) ht hu with
   | inl _ => true
   | inr _ => false
   end) = algo_conv ht hu.
Proof.
  unfold algo_conv_dec.
  generalize (@algo_conv_sound cf Σ norm ok Γ pb t u A ht hu).
  generalize (@algo_conv_complete cf Σ norm ok Γ pb t u A ht hu).
  destruct (algo_conv ht hu); reflexivity.
Qed.
