(* Distributed under the terms of the MIT license. *)
(** * Type computation required by the certified normalization bridge

    [CertifiedTypeComputationAtIndex] states the remaining obligation: every
    certified type form must also have a computational derivation, at the
    same sort and with the same form. It is an explicit hypothesis of the
    conditional evaluator termination theorem.

    The combined translation reuses the type caches supplied by enclosing
    certificates. The remaining fresh cache requests are for a projection's
    inferred scrutinee type and an application spine's incoming type.
    The lemmas below handle sort reindexing once a computational cache exists. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
  PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICNormalizationCompleteness.
Set Default Goal Selector "!".

(** Translation at the sort recorded by the certified derivation. *)
Definition CertifiedTypeComputationAtIndex {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A n s, TypingCertificates.deep_type Σ Γ A n s -> deep_type Σ Γ A n s.

(** Translation at any sort at which the source type is well typed. *)
Definition CertifiedTypeComputation {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A n s requested,
    TypingCertificates.deep_type Σ Γ A n s -> typing Σ Γ A (tSort requested) ->
    deep_type Σ Γ A n requested.

(** Reindex a single computed certificate using its certified source typing. *)
Definition certified_type_computation_at_sort
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
    Γ A n s requested (cert : TypingCertificates.deep_type Σ Γ A n s)
    (normal : deep_type Σ Γ A n s) (sorted : typing Σ Γ A (tSort requested)) :
    deep_type Σ Γ A n requested.
Proof.
  apply (computational_type_at_sort Γ A n s normal requested).
  - exact (typing_wf_sort wfΣ sorted).
  - apply normal_sort_eqb_spec.
    exact (PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj
      (TypingCertificates.deep_type_has_type Σ _ _ _ _ cert) sorted).
Defined.

(** Sort coherence handles reindexing separately from computational
    normalization at the sort already recorded in the certificate. *)
Lemma certified_type_computation_reindexing
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ) :
  CertifiedTypeComputationAtIndex Σ -> CertifiedTypeComputation Σ.
Proof.
  intros bridge Γ A n s requested cert sorted.
  exact (certified_type_computation_at_sort wfΣ hNorm hInj Γ A n s requested
    cert (bridge Γ A n s cert) sorted).
Defined.
