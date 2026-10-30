(* Distributed under the terms of the MIT license. *)
(** * Normal-form comparison and declarative conversion

    The comparison is [normal_form_eqb Σ n m = true], and declarative
    conversion is [cumulSpec0 typing Σ Γ Conv t u A]. Both terms have the
    same assigned type [A]. The index [Conv] fixes declarative conversion.

    [normal_derivation_comparison_iff_from_injectivity] states the equivalence
    for computational [normal_derivation], using normalization existence,
    [Property1], and [DeclarativeComparisonInjectivity], which packages neutral
    injectivity with nonrecord coinductive constructor injectivity. The joint induction derives the
    certified application comparison contract. Computational certification
    recovers certified derivations with the same forms from source typing.
    [certify_computational_projection_step] certifies computational projection
    reduction from source typing, including convertible parameters.

    [certified_normal_comparison_iff] gives the equivalence for supplied
    certified derivations using the existing completeness assumptions.
    The structural type-valued and proof fragments instead use full
    declarative neutral injectivity, without the certified comparison
    contract. Empty SProp cases are also covered with a shared predicate,
    or shared predicate metadata and a supported left return form. Relevant
    cases are covered with a shared predicate and supported left scrutinee;
    branches may be shared or have supported left body forms and shared
    contexts up to binder names. Their target normalizations are unrestricted.

    Joinable weak-head reductions compare without a certified comparison
    contract, even when the assigned types differ and are themselves
    joinable. These results impose no restriction on the forms.

    Conversion carries evidence in [Type], so [<~>] is the equivalence
    consisting of a function in each direction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICAnnotatedProjection PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalFormEquality PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICNormalAppInjectivity PCUICNormalCaseComplete
  PCUICNormalStructuralComplete PCUICNormalReductionComplete
  PCUICComputationalNormalSound
  PCUICComputationalNormalComparison PCUICComputationalNormalCertification
  PCUICNormalComparisonInduction PCUICSortClassAgreement.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The certified application contract has the strength of general
    completeness: fresh observers give one direction, and normalization plus
    determinism turn general completeness back into neutral comparison. *)
Theorem certified_application_contract_iff_completeness
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hInj : Property1 Σ) :
  CertifiedNeutralAppComparison Σ <~> @DeepNormalComparisonComplete cf gc Σ.
Proof.
  split.
  - exact (deep_normal_comparison_complete wfΣ hNorm hInj).
  - exact (certified_neutral_app_comparison_of_completeness wfΣ hNorm hInj).
Qed.

Section Equivalence.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Context (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hApp : CertifiedNeutralAppComparison Σ).
Context (hNarrow : ConversionNarrowing Σ).
Let hSorts : SortClassAgreement Σ := sort_class_agreement wfΣ hNorm hInj.

(** The certified derivations contain the typing evidence for both terms. *)
Theorem certified_normal_comparison_iff
    {Γ t u A n m nA mA s s'}
    (ht : TypingCertificates.deep_normal Σ Γ t n A nA s)
    (hu : TypingCertificates.deep_normal Σ Γ u m A mA s') :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  split.
  - exact (deep_normal_comparison_sound wfΣ hNarrow Γ t u A n m nA mA s s' ht hu).
  - exact (deep_normal_comparison_complete wfΣ hNorm hInj hApp
      Γ t u A n m nA mA s s' ht hu).
Qed.

(** Equivalence for two well-typed terms and their supplied computational
    normalizations. The stored type sorts are justified by the two sorting
    premises. Certification is obtained from well-formedness and [Property1]. *)
Theorem normal_derivation_comparison_iff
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
      wfΣ hInj hHeads hSorts hNarrow hn hm e).
    + exact (ComputationalComparison.comp_sorted_at_here hAs).
    + exact (ComputationalComparison.comp_sorted_at_here hAs').
    + exact ht.
    + exact hu.
  - exact (deep_normal_comparison_complete wfΣ hNorm hInj hApp
      Γ t u A n m nA mA s s'
      (computational_normal_certification wfΣ hInj hHeads hSorts hNarrow Γ t A n nA s ht hAs hn)
      (computational_normal_certification wfΣ hInj hHeads hSorts hNarrow Γ u A m mA s' hu hAs' hm)).
Qed.

End Equivalence.

(** The application comparison contract is derived by the joint induction.
    The combined declarative injectivity hypothesis includes nonrecord
    coinductive constructors, which have no case eliminator. *)
Theorem certified_normal_comparison_iff_from_injectivity
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (normalizes : TypingCertificates.DeepNormalizationIn Σ)
    (injective : Property1 Σ) (narrowing : ConversionNarrowing Σ)
    (headInjectivity : DeclarativeComparisonInjectivity Σ)
    {Γ t u A n m nA mA s s'}
    (ht : TypingCertificates.deep_normal Σ Γ t n A nA s)
    (hu : TypingCertificates.deep_normal Σ Γ u m A mA s') :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  exact (certified_normal_comparison_iff wfΣ normalizes injective
    (joint_steps_certified_neutral_app wfΣ normalizes injective narrowing headInjectivity)
    narrowing ht hu).
Qed.

Theorem normal_derivation_comparison_iff_from_injectivity
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (normalizes : TypingCertificates.DeepNormalizationIn Σ)
    (injective : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
    (narrowing : ConversionNarrowing Σ)
    (headInjectivity : DeclarativeComparisonInjectivity Σ)
    {Γ t u A n m nA mA s s'}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A)
    (hAs : typing Σ Γ A (tSort s)) (hAs' : typing Σ Γ A (tSort s'))
    (hn : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ t n A nA s))
    (hm : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ u m A mA s')) :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  exact (normal_derivation_comparison_iff wfΣ normalizes injective hHeads
    (joint_steps_certified_neutral_app wfΣ normalizes injective narrowing headInjectivity)
    narrowing ht hu hAs hAs' hn hm).
Qed.

(** Computational reduction witnesses are certified from source typing;
    their common endpoints need no separately supplied typing evidence. *)
Section ReductionEquivalence.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
Context (hNarrow : ConversionNarrowing Σ).
Let hSorts : SortClassAgreement Σ := sort_class_agreement wfΣ hNorm hInj.

Definition computational_whred_joinable Γ t u : Type :=
  ∑ v, PCUICDeepNormal.normal_derivation Σ (PCUICDeepNormal.nj_red Γ t v) ×
    PCUICDeepNormal.normal_derivation Σ (PCUICDeepNormal.nj_red Γ u v).

Lemma certify_computational_joinable {Γ t u A B} :
  typing Σ Γ t A -> typing Σ Γ u B ->
  computational_whred_joinable Γ t u -> whred_joinable (Σ := Σ) Γ t u.
Proof.
  intros typed typed' [v [left right]]. exists v. split.
  - exact (ComputationalCertification.computational_derivation_certification
      wfΣ hInj hHeads hSorts hNarrow left _ typed).
  - exact (ComputationalCertification.computational_derivation_certification
      wfΣ hInj hHeads hSorts hNarrow right _ typed').
Qed.

Theorem normal_derivation_joinable_comparison
    {Γ t u A B n m nA mA s s'}
    (terms : computational_whred_joinable Γ t u)
    (types : computational_whred_joinable Γ A B)
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u B)
    (hAs : typing Σ Γ A (tSort s)) (hBs : typing Σ Γ B (tSort s'))
    (hn : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ t n A nA s))
    (hm : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ u m B mA s')) :
  normal_form_eqb Σ n m = true × normal_form_eqb Σ nA mA = true
    × Sort.is_sprop s = Sort.is_sprop s'.
Proof.
  exact (deep_normal_joinable_comparison wfΣ hNorm hInj
    (certify_computational_joinable ht hu terms)
    (certify_computational_joinable hAs hBs types)
    (computational_normal_certification wfΣ hInj hHeads hSorts hNarrow _ _ _ _ _ _ ht hAs hn)
    (computational_normal_certification wfΣ hInj hHeads hSorts hNarrow _ _ _ _ _ _ hu hBs hm)).
Qed.

Theorem normal_derivation_joinable_comparison_iff
    {Γ t u A B n m nA mA s s'}
    (terms : computational_whred_joinable Γ t u)
    (types : computational_whred_joinable Γ A B)
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u B)
    (hAs : typing Σ Γ A (tSort s)) (hBs : typing Σ Γ B (tSort s'))
    (hn : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ t n A nA s))
    (hm : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ u m B mA s')) :
  (normal_form_eqb Σ n m = true) <~> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  split.
  - intro equal.
    pose proof (computational_normal_certification wfΣ hInj hHeads hSorts hNarrow
      _ _ _ _ _ _ ht hAs hn) as left.
    pose proof (computational_normal_certification wfΣ hInj hHeads hSorts hNarrow
      _ _ _ _ _ _ hu hBs hm) as right.
    destruct types
      as [C [reducedA reducedB]].
    destruct (ComputationalCertification.computation_red_sound
      wfΣ hInj hHeads hSorts hNarrow reducedA hAs) as [hCs convA].
    destruct (ComputationalCertification.computation_red_sound
      wfΣ hInj hHeads hSorts hNarrow reducedB hBs) as [hCs' convB].
    pose proof (type_Cumul Σ Γ u B C s' hu hCs' (cumul_of_conv convB)) as huC.
    pose proof (type_Cumul Σ Γ u C A s huC hAs
      (cumul_of_conv (cumul_Sym typing Σ Γ Conv _ _ _ convA))) as huA.
    exact (normal_derivation_comparison_sound wfΣ hNarrow _ left
      Γ Γ t u A B m nA mA s s' A
      (normal_ctx_bridge_refl (typing_wf_local ht)) left right equal ht huA).
  - intros _. exact (normal_derivation_joinable_comparison terms types ht hu hAs hBs hn hm).1.
Qed.
End ReductionEquivalence.


(** The type-valued fragment now includes neutral applications rooted at
    variables or opaque constants, with structural annotations and arguments. *)
Inductive structural_type_value_form : normal_form -> Type :=
| stvf_canonical n : structural_type_form n -> structural_type_value_form n
| stvf_neutral n : structural_neutral_form n -> structural_type_value_form n.

Definition structural_type_value_formb n : bool :=
  structural_type_formb n || structural_neutral_formb n.

Lemma structural_type_value_formb_sound n :
  structural_type_value_formb n = true -> structural_type_value_form n.
Proof.
  unfold structural_type_value_formb.
  destruct (structural_type_formb n) eqn:canonical; cbn; intro shape.
  - constructor. now apply structural_type_formb_sound.
  - apply stvf_neutral. now apply structural_neutral_formb_sound.
Qed.

Section DeclarativeStructuralEquivalence.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Context (hInj : Property1 Σ) (hNeutral : DeclarativeNeutralInjectivity Σ).
Context (hNarrow : ConversionNarrowing Σ).
Let hSorts : SortClassAgreement Σ := sort_class_agreement wfΣ hNorm hInj.

(** Unlike the general equivalence above, this theorem uses declarative
    neutral injectivity instead of the certified comparison contract. Only
    the left form must belong to the supported fragment. *)
Theorem certified_structural_type_valued_comparison_iff
    {Γ t u A n m nA mA s s' R}
    (shape : structural_type_value_form n)
    (sorted : typing Σ Γ t (tSort R))
    (left : TypingCertificates.deep_normal Σ Γ t n A nA s)
    (right : TypingCertificates.deep_normal Σ Γ u m A mA s') :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  split.
  - exact (deep_normal_comparison_sound wfΣ hNarrow Γ t u A n m nA mA s s' left right).
  - intro converted. destruct shape as [n canonical|n neutral].
    + exact (deep_normal_structural_comparison wfΣ hNorm hInj
        canonical left right converted).
    + exact (structural_neutral_type_valued_comparison wfΣ hNorm hInj hNarrow hNeutral
        neutral sorted left right converted).
Qed.

Theorem normal_derivation_structural_type_valued_comparison_iff
    {Γ t u A n m nA mA s s' R}
    (shape : structural_type_value_form n)
    (sorted : typing Σ Γ t (tSort R))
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
  exact (certified_structural_type_valued_comparison_iff shape sorted
    (computational_normal_certification wfΣ hInj hNeutral hSorts hNarrow Γ t A n nA s ht hAs hn)
    (computational_normal_certification wfΣ hInj hNeutral hSorts hNarrow Γ u A m mA s' hu hAs' hm)).
Qed.

(** The supported fragment can be recognized from the computed left form. *)
Corollary normal_derivation_type_value_formb_comparison_iff
    {Γ t u A n m nA mA s s' R}
    (shape : structural_type_value_formb n = true)
    (sorted : typing Σ Γ t (tSort R))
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
  exact (normal_derivation_structural_type_valued_comparison_iff
    (structural_type_value_formb_sound n shape) sorted ht hu hAs hAs' hn hm).
Qed.

(** Equal proof forms compare their propositions, which retypes the right
    proof at the left proposition. *)
Lemma deep_normal_proof_retype {Γ t u A B n m nA mA s s'}
    (proofSort : Sort.is_sprop s = true)
    (left : TypingCertificates.deep_normal Σ Γ t n A nA s)
    (right : TypingCertificates.deep_normal Σ Γ u m B mA s') :
  normal_form_eqb Σ n m = true -> typing Σ Γ u A.
Proof.
  intro equal.
  pose proof (deep_normal_prop_form left proofSort) as en. subst n.
  destruct m; cbn [normal_form_eqb] in equal; try discriminate.
  pose proof (normal_derivation_proof_type Σ _ left nA eq_refl) as hA.
  pose proof (normal_derivation_proof_type Σ _ right m eq_refl) as hB.
  pose proof (TypingCertificates.deep_type_has_type Σ _ _ _ _ hA) as tA.
  pose proof (normal_derivation_comparison_sound wfΣ hNarrow _ hA) as hp.
  cbn [normal_comparison_property] in hp.
  pose proof (hp.1 Γ Γ A B m sSProp sSProp (normal_ctx_bridge_refl (typing_wf_local tA))
    hA hB equal _ tA (TypingCertificates.deep_type_has_type Σ _ _ _ _ hB)) as cAB.
  destruct (normal_derivation_proof_sound Σ _ right m eq_refl) as [huB _].
  eapply type_Cumul; [exact huB|exact tA|].
  now apply cumul_Sym.
Qed.

(** Proof comparison retains proposition annotations and permits the two
    certificates to use different, declaratively convertible propositions. *)
Theorem certified_structural_proof_comparison_iff
    {Γ t u A B n m nA mA s s'}
    (shape : structural_type_value_form nA)
    (proofSort : Sort.is_sprop s = true)
    (left : TypingCertificates.deep_normal Σ Γ t n A nA s)
    (right : TypingCertificates.deep_normal Σ Γ u m B mA s') :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  split.
  - intro equal.
    exact (normal_derivation_comparison_sound wfΣ hNarrow _ left
      Γ Γ t u A B m nA mA s s' A
      (normal_ctx_bridge_refl (typing_wf_local
        (TypingCertificates.deep_normal_soundness Σ (wfΣ := wfΣ) _ _ _ _ _ _ left)))
      left right equal (TypingCertificates.deep_normal_soundness Σ (wfΣ := wfΣ) _ _ _ _ _ _ left)
      (deep_normal_proof_retype proofSort left right equal)).
  - intro converted. destruct shape as [nA canonical|nA neutral].
    + exact (deep_normal_structural_proof_comparison wfΣ hNorm hInj
        canonical proofSort left right converted).
    + exact (structural_neutral_proof_comparison wfΣ hNorm hInj hNarrow hNeutral
        neutral proofSort left right converted).
Qed.

Theorem normal_derivation_structural_proof_comparison_iff
    {Γ t u A B n m nA mA s s'}
    (shape : structural_type_value_form nA)
    (proofSort : Sort.is_sprop s = true)
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u B)
    (hAs : typing Σ Γ A (tSort s))
    (hBs : typing Σ Γ B (tSort s'))
    (hn : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ t n A nA s))
    (hm : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ u m B mA s')) :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  exact (certified_structural_proof_comparison_iff shape proofSort
    (computational_normal_certification wfΣ hInj hNeutral hSorts hNarrow Γ t A n nA s ht hAs hn)
    (computational_normal_certification wfΣ hInj hNeutral hSorts hNarrow Γ u B m mA s' hu hBs hm)).
Qed.

End DeclarativeStructuralEquivalence.

(** A computational projection step can be certified from source typing.
    The source and constructor instances are compared, and parameters may be
    convertible. The field's typing and the constructor telescope are recovered
    from the source. *)
Theorem certify_computational_projection_step
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hInj : Property1 Σ)
    {Γ p u pars s args u' arg T}
    (ht : typing Σ Γ
      (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T)
    (hnth : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg)
    (eu : normal_form_eqb Σ (normal_instance u) (normal_instance u') = true) :
  TypingCertificates.whred1 Σ Γ
    (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg.
Proof.
  destruct (annotated_projection_inversion ht)
    as [md [id [cd [pd [hd [cu [hc _]]]]]]].
  eapply TypingCertificates.dn_proj.
  - exact ht.
  - exact (ComputationalSoundness.projected_field_retyping wfΣ hInj
      (sort_class_agreement wfΣ hNorm hInj)
      Γ p u pars s args u' arg hnth eu T ht).
  - exact hnth.
  - exact hd.
  - eapply (ComputationalSoundness.constructor_telescope_at_compared_instance
      wfΣ (declared_projection_constructor' hd) hc cu).
    apply (proj1 (normal_instance_eqb_spec Σ _ _)).
    exact (normal_form_eqb_sym Σ _ _ eu).
  - exact eu.
Qed.

(** Empty SProp elimination, with arbitrary proof scrutinees. These
    equivalences do not use the certified comparison contract. *)
Section EmptyCaseEquivalence.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Context (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
Context (hNarrow : ConversionNarrowing Σ).
Let hSorts : SortClassAgreement Σ := sort_class_agreement wfΣ hNorm hInj.

Theorem certified_empty_case_comparison_iff
    {Γ ci p c c' n m A nA mA s s' R md id}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (empty : id.(ind_ctors) = []) (irrelevant : id.(ind_relevance) = Irrelevant)
    (sorted : typing Σ Γ (tCase ci p c []) (tSort R))
    (left : TypingCertificates.deep_normal Σ Γ (tCase ci p c []) n A nA s)
    (right : TypingCertificates.deep_normal Σ Γ (tCase ci p c' []) m A mA s') :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv (tCase ci p c []) (tCase ci p c' []) A.
Proof.
  split.
  - exact (deep_normal_comparison_sound wfΣ hNarrow _ _ _ _ _ _ _ _ _ _ left right).
  - intro converted.
    destruct (type_conv_sort wfΣ hNorm hInj sorted
      (cumul_typing wfΣ _ _ _ _ _ converted).1) as [R0 [S0 toSort]].
    pose proof (conv_read_at_conv_type wfΣ converted toSort)
      as convertedAtSort.
    exact (deep_normal_empty_case_proof_scrutinees_comparison wfΣ hNorm hInj
      declared empty irrelevant sorted
      (cumul_typing wfΣ _ _ _ _ _ convertedAtSort).2 left right).
Qed.

Theorem normal_derivation_empty_case_comparison_iff
    {Γ ci p c c' n m A nA mA s s' R md id}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (empty : id.(ind_ctors) = []) (irrelevant : id.(ind_relevance) = Irrelevant)
    (sorted : typing Σ Γ (tCase ci p c []) (tSort R))
    (ht : typing Σ Γ (tCase ci p c []) A)
    (hu : typing Σ Γ (tCase ci p c' []) A)
    (hAs : typing Σ Γ A (tSort s)) (hAs' : typing Σ Γ A (tSort s'))
    (hn : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ (tCase ci p c []) n A nA s))
    (hm : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ (tCase ci p c' []) m A mA s')) :
  (normal_form_eqb Σ n m = true) <~>
  cumulSpec0 typing Σ Γ Conv (tCase ci p c []) (tCase ci p c' []) A.
Proof.
  exact (certified_empty_case_comparison_iff declared empty irrelevant sorted
    (computational_normal_certification wfΣ hInj hHeads hSorts hNarrow _ _ _ _ _ _ ht hAs hn)
    (computational_normal_certification wfΣ hInj hHeads hSorts hNarrow _ _ _ _ _ _ hu hAs' hm)).
Qed.

(** Predicate metadata is shared, while the return types may differ.
    Their comparison is discharged in the supported type-valued fragment. *)
Theorem certified_empty_case_return_comparison_iff
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ ci p r' c c' np nctx nret nc m A nA mA s s' R md id}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (empty : id.(ind_ctors) = []) (irrelevant : id.(ind_relevance) = Irrelevant)
    (shape : structural_type_value_form nret)
    (sorted : typing Σ Γ (tCase ci p c []) (tSort R))
    (left : TypingCertificates.deep_normal Σ Γ (tCase ci p c [])
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
        (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) A nA s)
    (right : TypingCertificates.deep_normal Σ Γ
      (tCase ci (predicate_with_return p r') c' []) m A mA s') :
  (normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) m = true) <~>
  cumulSpec0 typing Σ Γ Conv (tCase ci p c [])
    (tCase ci (predicate_with_return p r') c' []) A.
Proof.
  split.
  - exact (deep_normal_comparison_sound wfΣ hNarrow _ _ _ _ _ _ _ _ _ _ left right).
  - intro converted.
    destruct (type_conv_sort wfΣ hNorm hInj sorted
      (cumul_typing wfΣ _ _ _ _ _ converted).1) as [R0 [S0 toSort]].
    pose proof (conv_read_at_conv_type wfΣ converted toSort)
      as convertedAtSort.
    destruct (deep_normal_empty_case_neutral wfΣ hNorm hInj
      declared empty irrelevant sorted left) as [T [S neutralLeft]].
    destruct (deep_normal_empty_case_neutral wfΣ hNorm hInj
      declared empty irrelevant
      (cumul_typing wfΣ _ _ _ _ _ convertedAtSort).2 right) as [T' [S' neutralRight]].
    pose proof (neutral_case_empty_declarative_return_conversion wfΣ injective
      declared irrelevant neutralLeft neutralRight
      convertedAtSort) as returns.
    destruct shape as [nret canonical|nret neutral].
    + exact (neutral_case_empty_structural_return_comparison wfΣ hNorm hInj
        declared empty irrelevant canonical returns neutralLeft neutralRight).
    + exact (neutral_case_empty_neutral_return_comparison wfΣ hNorm hInj hNarrow injective
        declared empty irrelevant neutral returns neutralLeft neutralRight).
Qed.

Theorem normal_derivation_empty_case_return_comparison_iff
    (injective : DeclarativeNeutralInjectivity Σ)
    {Γ ci p r' c c' np nctx nret nc m A nA mA s s' R md id}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (empty : id.(ind_ctors) = []) (irrelevant : id.(ind_relevance) = Irrelevant)
    (shape : structural_type_value_form nret)
    (sorted : typing Σ Γ (tCase ci p c []) (tSort R))
    (ht : typing Σ Γ (tCase ci p c []) A)
    (hu : typing Σ Γ (tCase ci (predicate_with_return p r') c' []) A)
    (hAs : typing Σ Γ A (tSort s)) (hAs' : typing Σ Γ A (tSort s'))
    (hn : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ (tCase ci p c [])
        (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
          (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) A nA s))
    (hm : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ (tCase ci (predicate_with_return p r') c' [])
        m A mA s')) :
  (normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nfNil nc nfNil) m = true) <~>
  cumulSpec0 typing Σ Γ Conv (tCase ci p c [])
    (tCase ci (predicate_with_return p r') c' []) A.
Proof.
  exact (certified_empty_case_return_comparison_iff injective
    declared empty irrelevant shape sorted
    (computational_normal_certification wfΣ hInj hHeads hSorts hNarrow _ _ _ _ _ _ ht hAs hn)
    (computational_normal_certification wfΣ hInj hHeads hSorts hNarrow _ _ _ _ _ _ hu hAs' hm)).
Qed.

End EmptyCaseEquivalence.

(** Relevant cases whose scrutinees are already weak-head neutral. *)
Section RelevantCaseEquivalence.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Context (hInj : Property1 Σ) (injective : DeclarativeNeutralInjectivity Σ).
Context (hNarrow : ConversionNarrowing Σ).
Let hSorts : SortClassAgreement Σ := sort_class_agreement wfΣ hNorm hInj.

Theorem certified_relevant_case_comparison_iff
    {Γ ci p c c' brs np nctx nret nbs nc m A nA mA s s' R md id}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (relevant : id.(ind_relevance) = Relevant)
    (neutral : TypingCertificates.whne Σ Γ c)
    (neutral' : TypingCertificates.whne Σ Γ c')
    (shape : structural_neutral_form nc)
    (sorted : typing Σ Γ (tCase ci p c brs) (tSort R))
    (left : TypingCertificates.deep_normal Σ Γ (tCase ci p c brs)
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
        (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) A nA s)
    (right : TypingCertificates.deep_normal Σ Γ (tCase ci p c' brs) m A mA s') :
  (normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) m = true) <~>
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p c' brs) A.
Proof.
  split.
  - exact (deep_normal_comparison_sound wfΣ hNarrow _ _ _ _ _ _ _ _ _ _ left right).
  - intro converted.
    destruct (type_conv_sort wfΣ hNorm hInj sorted
      (cumul_typing wfΣ _ _ _ _ _ converted).1) as [R0 [S0 toSort]].
    pose proof (conv_read_at_conv_type wfΣ converted toSort)
      as convertedAtSort.
    destruct (deep_normal_relevant_case_neutral wfΣ hNorm hInj
      declared relevant neutral sorted left) as [T [S caseLeft]].
    destruct (deep_normal_relevant_case_neutral wfΣ hNorm hInj
      declared relevant neutral'
      (cumul_typing wfΣ _ _ _ _ _ convertedAtSort).2 right) as [T' [S' caseRight]].
    eapply (neutral_case_relevant_shared_predicate_comparison wfΣ hNorm hInj hNarrow injective);
      [exact declared|exact relevant|exact shape| |exact caseLeft|exact caseRight].
    exact (declarative_neutral_injectivity injective Γ _ _ _ (dpt_sort Σ Γ R0)
      (normal_derivation_neutral_whne wfΣ caseLeft)
      (normal_derivation_neutral_whne wfΣ caseRight) convertedAtSort).
Qed.

Theorem normal_derivation_relevant_case_comparison_iff
    {Γ ci p c c' brs np nctx nret nbs nc m A nA mA s s' R md id}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (relevant : id.(ind_relevance) = Relevant)
    (neutral : PCUICDeepNormal.normal_derivation Σ (PCUICDeepNormal.nj_whne Γ c))
    (neutral' : PCUICDeepNormal.normal_derivation Σ (PCUICDeepNormal.nj_whne Γ c'))
    (shape : structural_neutral_form nc)
    (sorted : typing Σ Γ (tCase ci p c brs) (tSort R))
    (ht : typing Σ Γ (tCase ci p c brs) A)
    (hu : typing Σ Γ (tCase ci p c' brs) A)
    (hAs : typing Σ Γ A (tSort s)) (hAs' : typing Σ Γ A (tSort s'))
    (hn : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ (tCase ci p c brs)
        (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
          (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) A nA s))
    (hm : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ (tCase ci p c' brs) m A mA s')) :
  (normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) m = true) <~>
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p c' brs) A.
Proof.
  exact (certified_relevant_case_comparison_iff declared relevant
    (ComputationalCertification.computational_derivation_certification wfΣ hInj injective hSorts hNarrow neutral
      _ (typing_case_scrutinee ht))
    (ComputationalCertification.computational_derivation_certification wfΣ hInj injective hSorts hNarrow neutral'
      _ (typing_case_scrutinee hu)) shape sorted
    (computational_normal_certification wfΣ hInj injective hSorts hNarrow _ _ _ _ _ _ ht hAs hn)
    (computational_normal_certification wfΣ hInj injective hSorts hNarrow _ _ _ _ _ _ hu hAs' hm)).
Qed.

(** Branch bodies may differ in the structural type or erased proof
    fragment; their stored contexts may differ in binder names. *)
Theorem certified_relevant_case_branches_comparison_iff
    {Γ ci p c c' brs brs' np nctx nret nbs nc m A nA mA s s' R md id}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (relevant : id.(ind_relevance) = Relevant)
    (neutral : TypingCertificates.whne Σ Γ c)
    (neutral' : TypingCertificates.whne Σ Γ c')
    (branchShape : structural_branch_forms nbs)
    (shape : structural_neutral_form nc)
    (sorted : typing Σ Γ (tCase ci p c brs) (tSort R))
    (left : TypingCertificates.deep_normal Σ Γ (tCase ci p c brs)
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
        (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) A nA s)
    (right : TypingCertificates.deep_normal Σ Γ (tCase ci p c' brs') m A mA s') :
  (normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) m = true) <~>
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p c' brs') A.
Proof.
  split.
  - exact (deep_normal_comparison_sound wfΣ hNarrow _ _ _ _ _ _ _ _ _ _ left right).
  - intro converted.
    destruct (type_conv_sort wfΣ hNorm hInj sorted
      (cumul_typing wfΣ _ _ _ _ _ converted).1) as [R0 [S0 toSort]].
    pose proof (conv_read_at_conv_type wfΣ converted toSort)
      as convertedAtSort.
    destruct (deep_normal_relevant_case_neutral wfΣ hNorm hInj
      declared relevant neutral sorted left) as [T [S caseLeft]].
    destruct (deep_normal_relevant_case_neutral wfΣ hNorm hInj
      declared relevant neutral'
      (cumul_typing wfΣ _ _ _ _ _ convertedAtSort).2 right) as [T' [S' caseRight]].
    eapply (neutral_case_relevant_structural_branches_comparison wfΣ hNorm hInj hNarrow injective);
      [exact declared|exact relevant|exact shape|exact branchShape| |exact caseLeft|exact caseRight].
    exact (declarative_neutral_injectivity injective Γ _ _ _ (dpt_sort Σ Γ R0)
      (normal_derivation_neutral_whne wfΣ caseLeft)
      (normal_derivation_neutral_whne wfΣ caseRight) convertedAtSort).
Qed.

Theorem normal_derivation_relevant_case_branches_comparison_iff
    {Γ ci p c c' brs brs' np nctx nret nbs nc m A nA mA s s' R md id}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (relevant : id.(ind_relevance) = Relevant)
    (neutral : PCUICDeepNormal.normal_derivation Σ (PCUICDeepNormal.nj_whne Γ c))
    (neutral' : PCUICDeepNormal.normal_derivation Σ (PCUICDeepNormal.nj_whne Γ c'))
    (branchShape : structural_branch_forms nbs)
    (shape : structural_neutral_form nc)
    (sorted : typing Σ Γ (tCase ci p c brs) (tSort R))
    (ht : typing Σ Γ (tCase ci p c brs) A)
    (hu : typing Σ Γ (tCase ci p c' brs') A)
    (hAs : typing Σ Γ A (tSort s)) (hAs' : typing Σ Γ A (tSort s'))
    (hn : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ (tCase ci p c brs)
        (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
          (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) A nA s))
    (hm : PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ (tCase ci p c' brs') m A mA s')) :
  (normal_form_eqb Σ
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) np nctx nret nbs nc nfNil) m = true) <~>
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p c' brs') A.
Proof.
  exact (certified_relevant_case_branches_comparison_iff declared relevant
    (ComputationalCertification.computational_derivation_certification wfΣ hInj injective hSorts hNarrow neutral
      _ (typing_case_scrutinee ht))
    (ComputationalCertification.computational_derivation_certification wfΣ hInj injective hSorts hNarrow neutral'
      _ (typing_case_scrutinee hu)) branchShape shape sorted
    (computational_normal_certification wfΣ hInj injective hSorts hNarrow _ _ _ _ _ _ ht hAs hn)
    (computational_normal_certification wfΣ hInj injective hSorts hNarrow _ _ _ _ _ _ hu hAs' hm)).
Qed.

End RelevantCaseEquivalence.
