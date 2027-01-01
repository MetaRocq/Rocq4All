(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPrimitiveFree.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
  TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateDirectCheckTrace
  TemplateDirectReconstruction TemplateStaged TemplateConversionTwoContexts
  TemplateConversionEnvironmentModel.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.

(** Declaration and environment proofs use typing after term inference
    has used the reconstruction derivation to certify recursive blocks. *)
Section Terms.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {declarations : Ast.Env.global_declarations}
    `{signature_backend : direct_signature_backend declarations}
    `{backend : template_split_backend declarations (template_universes Σ)}
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).

Local Abbreviation run :=
  (template_direct_infer_terms declarations (template_universes Σ) valid_sort valid_instance guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation check :=
  (direct_check_with declarations (template_universes Σ) valid_instance run).

Definition direct_terms_soundness :=
  forall raw Γ, wf_local Σ Γ ->
    direct_inference_correct (Σ := Σ) Γ (view raw) (run raw (trans_local Γ)) /\
    direct_check_contract (Σ := Σ) Γ (view raw) (check raw (trans_local Γ)).

Context {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (injectivity : DeepTypeCtorInjStatement Σ)
    (normalization : TypingCertificates.DeepNormalizationIn Σ)
    (comparison : DeclarativeComparisonInjectivity Σ)
    (environment : direct_environment_contract Σ declarations signature_backend)
    (conversion : direct_conversion_contract Σ declarations backend)
    (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
    (instances : forall u i, valid_instance u i = true <-> consistent_instance_ext Σ u i).

Lemma direct_terms_soundness_of_guard :
  direct_recursive_guard_spec (Σ := Σ) view guard -> direct_terms_soundness.
Proof.
  exact (template_direct_terms_view_correct wfΣ injectivity normalization comparison
    environment conversion valid_sort valid_instance sorts instances guard).
Qed.

Lemma direct_terms_soundness_of_reconstruction
    (head_reduction : direct_head_reduction_contract Σ declarations backend) :
  @DirectReconstruction.guard_spec cf gc Σ declarations signature_backend valid_instance guard ->
  direct_terms_soundness.
Proof.
  intros guarded raw Γ wfΓ.
  destruct (DirectReconstruction.terms_correct valid_sort valid_instance guard
    wfΣ injectivity normalization comparison environment conversion head_reduction
    instances sorts guarded raw Γ wfΓ) as [inferred checked].
  split.
  - now apply DirectReconstruction.forget_inference in inferred.
  - now apply DirectReconstruction.forget_check in checked.
Qed.
End Terms.

Section Environment.
Context {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (injectivity : DeepTypeCtorInjStatement Σ) (heads : DeclarativeNeutralInjectivity Σ)
    (normalization : TypingCertificates.DeepNormalizationIn Σ)
    (comparison : DeclarativeComparisonInjectivity Σ)
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
    (instances : forall u i, valid_instance u i = true <-> consistent_instance_ext Σ u i)
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).

Lemma completed_direct_terms_soundness ds
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some ds) :
  @DirectReconstruction.guard_spec cf gc Σ ds
    (completed_direct_signatures ds) valid_instance guard ->
  @direct_terms_soundness cf gc Σ ds (completed_direct_signatures ds)
    (template_completed_backend ds (template_universes Σ)) valid_sort valid_instance guard.
Proof.
  apply (direct_terms_soundness_of_reconstruction valid_sort valid_instance guard wfΣ
    injectivity normalization comparison
    (completed_direct_environment_contract wfΣ ds translated)
    (completed_direct_conversion_contract wfΣ injectivity heads normalization comparison ds translated)
    sorts instances).
  eapply direct_head_reduction_from_source; [exact wfΣ|exact normalization|].
  exact (completed_untyped_source wfΣ injectivity heads normalization comparison ds translated).
Qed.

Lemma staged_direct_terms_soundness ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds) :
  @DirectReconstruction.guard_spec cf gc Σ (staged_completed_view ds)
    (staged_direct_signatures ds) valid_instance guard ->
  @direct_terms_soundness cf gc Σ (staged_completed_view ds) (staged_direct_signatures ds)
    (staged_split_backend ds (template_universes Σ)) valid_sort valid_instance guard.
Proof.
  apply (direct_terms_soundness_of_reconstruction valid_sort valid_instance guard wfΣ
    injectivity normalization comparison
    (staged_direct_environment_contract wfΣ ds translated)
    (staged_direct_conversion_contract wfΣ injectivity heads normalization comparison ds translated)
    sorts instances).
  eapply direct_head_reduction_from_source; [exact wfΣ|exact normalization|].
  exact (staged_untyped_source wfΣ injectivity heads normalization comparison ds translated).
Qed.
End Environment.

Definition completed_direct_terms_spec {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} declarations :=
  @direct_terms_soundness cf gc Σ declarations (completed_direct_signatures declarations)
    (template_completed_backend declarations (template_universes Σ)).

Lemma legacy_completed_direct_terms
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
    (injectivity : DeepTypeCtorInjStatement Σ) (heads : DeclarativeNeutralInjectivity Σ)
    (normalization : TypingCertificates.DeepNormalizationIn Σ)
    (comparison : DeclarativeComparisonInjectivity Σ)
    declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
    valid_sort valid_instance
    (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
    (instances : forall u i, valid_instance u i = true <-> consistent_instance_ext Σ u i)
    guard :
  direct_recursive_guard_spec (Σ := Σ) (direct_cast_view declarations valid_instance) guard ->
  completed_direct_terms_spec (Σ := Σ) declarations valid_sort valid_instance guard.
Proof.
  apply (direct_terms_soundness_of_guard valid_sort valid_instance guard wfΣ
    injectivity normalization comparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ injectivity heads normalization comparison declarations translated)
    sorts instances).
Qed.
