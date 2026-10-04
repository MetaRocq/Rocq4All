(* Distributed under the terms of the MIT license. *)
(** * Normal-form comparison and declarative conversion

    The comparison is [normal_form_eqb Σ n m = true], and declarative
    conversion is [cumulSpec0 typing Σ Γ Conv t u A]. Both terms have the
    same assigned type [A]. The index [Conv] fixes declarative conversion.

    [normal_derivation_comparison_iff] states the equivalence for the
    computational [normal_derivation]. Besides well-formedness,
    normalization existence, [Property1], and [Property2App], its completeness
    direction assumes [ComputationalNormalCertification]: a well-typed
    computational normalization can be certified with the same forms.
    This bridge is an explicit hypothesis; it is not proved here.

    [certified_normal_comparison_iff] gives the equivalence for supplied
    certified derivations using the existing completeness assumptions.

    Conversion carries evidence in [Type], so [<~>] is the equivalence
    consisting of a function in each direction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalFormEquality PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalComparison.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Certification preserves both the term form and its recorded type form.
    Source typing and sorting are external premises of the computational
    relation. This contract does not assert normalization existence. *)
Definition ComputationalNormalCertification
    {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t A n nA s,
    typing Σ Γ t A ->
    typing Σ Γ A (tSort s) ->
    PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ t n A nA s) ->
    TypingCertificates.deep_normal Σ Γ t n A nA s.

Section Equivalence.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Context (hInj : Property1 Σ) (hApp : Property2App Σ).

(** The certified derivations contain the typing evidence for both terms. *)
Theorem certified_normal_comparison_iff
    {Γ t u A n m nA mA s s'}
    (ht : TypingCertificates.deep_normal Σ Γ t n A nA s)
    (hu : TypingCertificates.deep_normal Σ Γ u m A mA s') :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  split.
  - exact (deep_normal_comparison_sound wfΣ Γ t u A n m nA mA s s' ht hu).
  - exact (deep_normal_comparison_complete wfΣ hNorm hInj hApp
      Γ t u A n m nA mA s s' ht hu).
Qed.

(** Equivalence for two well-typed terms and their supplied computational
    normalizations. The stored type sorts are justified by the two sorting
    premises. The certification bridge is required for completeness. *)
Theorem normal_derivation_comparison_iff
    (hCert : ComputationalNormalCertification Σ)
    {Γ t u A n m nA mA s s'}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A)
    (hAs : typing Σ Γ A (tSort s))
    (hAs' : typing Σ Γ A (tSort s'))
    (hn : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ t n A nA s))
    (hm : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ u m A mA s')) :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  split.
  - intro e.
    eapply (ComputationalComparison.comp_deep_normal_comparison_sound
      wfΣ hInj hn hm e).
    + exact (ComputationalComparison.comp_sorted_at_here hAs).
    + exact (ComputationalComparison.comp_sorted_at_here hAs').
    + exact ht.
    + exact hu.
  - exact (deep_normal_comparison_complete wfΣ hNorm hInj hApp
      Γ t u A n m nA mA s s'
      (hCert Γ t A n nA s ht hAs hn)
      (hCert Γ u A m mA s' hu hAs' hm)).
Qed.

End Equivalence.

Print Assumptions certified_normal_comparison_iff.
Print Assumptions normal_derivation_comparison_iff.
