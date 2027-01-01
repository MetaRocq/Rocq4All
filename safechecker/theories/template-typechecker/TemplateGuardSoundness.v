(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateDirectCheck
  TemplateDirectConversionModel TemplateDirectReconstruction TemplateGuardSpecification.

Import PCUICEnvironment.

(** The certificate describes the original Template block and the same
    annotated PCUIC block that typing supplies. Both checkers use this
    certificate once their proofs have constructed the annotation derivation. *)
Definition staged_reconstruction_guard_spec {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (ds : template_staged_declarations)
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) : Prop :=
  @DirectReconstruction.guard_spec cf gc Σ
    (staged_completed_view ds) (staged_direct_signatures ds)
    (direct_instanceb (global_ext_levels Σ) Σ) guard.

Class TemplateGuardSoundness {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker} := {
  template_guard_reconstruction_sound (Σ : global_env_ext) ds :
    wf Σ ->
    staged_declarations_translation Σ.1.(declarations) ds ->
    DeepTypeCtorInjStatement Σ ->
    TypingCertificates.DeepNormalizationIn Σ ->
    DeclarativeComparisonInjectivity Σ ->
    staged_reconstruction_guard_spec Σ ds
      (template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds)
}.

(** Guards with a correspondence proof for any matching typed block also
    satisfy the reconstruction-based soundness certificate. *)
Lemma template_guard_soundness_of_correspondence
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    {tgc : TemplateGuardChecker} {tgco : TemplateGuardCorrespondence}
    {tgob : TemplateGuardObligations} :
  @TemplateGuardSoundness cf gc pc pst tgc.
Proof.
  constructor. intros Σ ds well translated injectivity normalization comparison.
  unfold staged_reconstruction_guard_spec.
  eapply DirectReconstruction.restrict_guard.
  exact (template_guard_sound Σ ds translated well injectivity normalization comparison).
Qed.

#[global] Existing Instance template_guard_soundness_of_correspondence | 100.
