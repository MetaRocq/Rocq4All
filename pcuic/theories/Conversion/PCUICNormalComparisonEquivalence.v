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
    This bridge is an explicit hypothesis. [CertificationProjection] proves
    that it requires literal parameter alignment for projection redexes,
    which the computational rules do not require.

    [certified_normal_comparison_iff] gives the equivalence for supplied
    certified derivations using the existing completeness assumptions.

    Conversion carries evidence in [Type], so [<~>] is the equivalence
    consisting of a function in each direction. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalFormEquality PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalComparison.

From Stdlib Require Import ssreflect ssrbool.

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

(** A certified normalization of a projection from a constructor at a
    non-propositional type sort requires literal alignment of the projection's
    parameters with the constructor's declared result type. *)
Module CertificationProjection.
Import TypingCertificates.
Section Projection.
Context {cf : checker_flags} {Σ : global_env_ext}.
Lemma certified_projection_step_alignment {Γ p u pars s args u' v} :
  whred1 Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) v ->
  ∑ md id cd pd,
    declared_projection Σ p md id cd pd ×
    (cstr_node_type p.(proj_ind) md cd u args = tInd p.(proj_ind) u pars).
Proof.
  intro h. unfold whred1 in h. depelim h.
  all: try head_absurd.
  all: try (match goal with
  | h : tConstruct _ _ _ _ = mkApps (tCoFix _ _) _ |- _ =>
    apply (f_equal head) in h; rw head_mkApps in h; cbn in h; discriminate h
  end).
  - exists mdecl, idecl, cdecl, pdecl. exact (d, e0).
  - pose proof (step_not_value_former _ _ _ h) as e. discriminate e.
Qed.
Lemma certified_projection_not_whnf {Γ p u pars s args u'} :
  whnf Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) -> False.
Proof.
  intro h. unfold whnf in h. depelim h.
  unfold whne in h. depelim h.
  all: try head_absurd.
  pose proof (whne_not_value_former _ _ h) as e. discriminate e.
Qed.

Lemma certified_projection_normal_alignment {Γ p u pars sp args u' n A nA s} :
  Sort.is_prop s = false ->
  deep_normal Σ Γ (tProj p u pars sp (tConstruct p.(proj_ind) 0 u' args)) n A nA s ->
  ∑ md id cd pd,
    declared_projection Σ p md id cd pd ×
    (cstr_node_type p.(proj_ind) md cd u args = tInd p.(proj_ind) u pars).
Proof.
  intros hnp hn. unfold deep_normal in hn. depelim hn.
  - depelim hn2.
    match goal with
    | hr : certified_derivation _ (nj_red _ _ _) |- _ => depelim hr
    end.
    + exfalso. eapply certified_projection_not_whnf. eassumption.
    + eapply certified_projection_step_alignment. eassumption.
  - discriminate hnp.
Qed.

Theorem computational_normal_certification_requires_projection_alignment
    (hCert : ComputationalNormalCertification Σ)
    {Γ p u pars sp args u' n A nA s}
    (ht : typing Σ Γ
      (tProj p u pars sp (tConstruct p.(proj_ind) 0 u' args)) A)
    (hAs : typing Σ Γ A (tSort s))
    (hn : PCUICDeepNormal.deep_normal Σ Γ
      (tProj p u pars sp (tConstruct p.(proj_ind) 0 u' args)) n A nA s)
    (hnp : Sort.is_prop s = false) :
  ∑ md id cd pd,
    declared_projection Σ p md id cd pd ×
    (cstr_node_type p.(proj_ind) md cd u args = tInd p.(proj_ind) u pars).
Proof.
  exact (certified_projection_normal_alignment hnp
    (hCert _ _ _ _ _ _ ht hAs hn)).
Qed.

(** Computational projection reduction does not require this alignment. *)
Theorem computational_normal_certification_projection_obstruction
    {Γ p u pars sp args u' n A nA s}
    (ht : typing Σ Γ
      (tProj p u pars sp (tConstruct p.(proj_ind) 0 u' args)) A)
    (hAs : typing Σ Γ A (tSort s))
    (hn : PCUICDeepNormal.deep_normal Σ Γ
      (tProj p u pars sp (tConstruct p.(proj_ind) 0 u' args)) n A nA s)
    (hnp : Sort.is_prop s = false)
    (hmisaligned : forall md id cd pd,
      declared_projection Σ p md id cd pd ->
      cstr_node_type p.(proj_ind) md cd u args <> tInd p.(proj_ind) u pars) :
  ComputationalNormalCertification Σ -> False.
Proof.
  intro hCert.
  destruct (computational_normal_certification_requires_projection_alignment
    hCert ht hAs hn hnp) as [md [id [cd [pd [hd he]]]]].
  exact (hmisaligned md id cd pd hd he).
Qed.
End Projection.
End CertificationProjection.

Print Assumptions CertificationProjection.computational_normal_certification_projection_obstruction.
