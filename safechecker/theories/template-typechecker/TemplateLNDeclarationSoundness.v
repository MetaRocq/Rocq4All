(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Utils Require Import MRSquash MRProd.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICPrimitiveFree PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
  TemplateDirectConversionModel TemplateDirectCheckEliminations TemplateDirectReconstruction
  TemplateDirectInductive TemplateDirectInductiveCorrectness TemplateStaged
  TemplateDirectEnvCheck TemplateDirectViewTyping.
From MetaRocq.SafeChecker Require TemplateLNKernelTyping TemplateLNKernelReadback
  TemplateLNReferenceLeaves TemplateLNHeadTrace.
From Partial Require Import Partial.

Module LN := TemplateLNKernelTyping.TemplateLNKernelTyping.
Module K := TemplateLNKernelReadback.TemplateLNKernelReadback.
Module HT := TemplateLNHeadTrace.
Module DR := TemplateDirectReconstruction.DirectReconstruction.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require TemplateLNCheckerReconstruction.

Section DeclarationSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.conversion_policy)
  (unfolds_valid : forall valid_instance,
    (forall univs inst, valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst) ->
    TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.policy_valid
      (Σ := Σ) (declarations := declarations) valid_instance unfolds).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation encoded_context Γ := (K.read_context (trans_local Γ)).
Local Abbreviation quoted Γ t := (K.read (length (trans_local Γ)) (trans t)).



Definition cast_declaration_soundness valid_sort valid_instance subject_guard :=
  forall Γ relevance rawA rawb s,
  wf_local Σ Γ ->
  LN.check_cast_declaration_with_policy declarations universes unfolds valid_sort valid_instance subject_guard
    (encoded_context Γ) relevance rawA rawb ↦ Some s ->
  ∥ { A : term & { b : option term &
      (Σ ⨾ Γ ⊢ A : tSort s) ×
      (match b with Some t => Σ ⨾ Γ ⊢ t : A | None => True end) ×
      (relevance_of_sort s = relevance) ×
      (trans A = direct_cast_view declarations valid_instance rawA) ×
      (option_map trans b = option_map (direct_cast_view declarations valid_instance) rawb) } } ∥.

Lemma cast_declaration_soundness_of_inference valid_sort valid_instance subject_guard
    (valid_instance_spec : forall u i,
       valid_instance u i = true <-> consistent_instance_ext Σ u i)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    (infer_original_positive : forall Γ raw, wf_local Σ Γ ->
      LN.positive_inference (Σ := Σ) Γ (direct_cast_view declarations valid_instance raw)
        (LN.infer_original_with_policy declarations universes unfolds valid_sort valid_instance subject_guard
          (encoded_context Γ) raw)) :
  cast_declaration_soundness valid_sort valid_instance subject_guard.
Proof.
  intros Γ relevance rawA rawb s wfΓ observed.
  unfold LN.check_cast_declaration_with_policy in observed.
  rewrite K.read_context_length in observed.
  eapply LN.check_declaration_from_inference_sound; try eassumption.
  - exact (infer_original_positive Γ rawA wfΓ).
  - destruct rawb as [raw|]; cbn [option_map]; [exact (infer_original_positive Γ raw wfΓ)|exact I].
Qed.

Lemma cast_declaration_soundness_of_reconstruction valid_sort valid_instance subject_guard
    (valid_instance_spec : forall u i,
       valid_instance u i = true <-> consistent_instance_ext Σ u i)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    (exposed_head : HT.head_with_reduction (Σ := Σ) declarations unfolds)
    (guard_sound : @DR.guard_spec cf gc Σ declarations (completed_direct_signatures declarations)
      valid_instance subject_guard) :
  cast_declaration_soundness valid_sort valid_instance subject_guard.
Proof.
  eapply cast_declaration_soundness_of_inference; try eassumption.
  intros Γ raw wfΓ.
  now eapply TemplateLNCheckerReconstruction.infer_original_reconstructed_sound.
Qed.

End DeclarationSoundness.

(** The same declaration checker is used by arity and constant checking. *)
Definition ln_cast_declarations_soundness {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    (guard : direct_environment_guard) :=
  forall (Σ : global_env_ext) decls,
    wf Σ ->
    trans_global_decls Σ.1.(declarations) = Some decls ->
    RetroknowledgeWellformed Σ ->
    let valid_instance := direct_instanceb (global_ext_levels Σ) Σ in
    let check_guard := guard (direct_raw_ext Σ decls) in
    cast_declaration_soundness (Σ := Σ)
      decls (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only check_guard)
      (direct_sortb use_sprop (global_ext_levels Σ)) valid_instance check_guard.

Lemma ln_cast_declarations_soundness_of_guard
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect}
    guard (resources : direct_inductive_resources guard) :
  ln_cast_declarations_soundness (direct_completed_guard guard).
Proof.
  intros Σ decls wfΣ translated retro.
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (guardedPrefix := guarded Σ _ wfΣ (staged_translation_completed _ _ translated)).
  apply direct_recursive_guard_spec_completed in guardedPrefix.
  exact (TemplateLNKernelTyping.TemplateLNKernelTyping.check_declaration_with_casts_sound
    wfΣ hInj hHeads hNorm hComparison decls translated
    (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only _) (fun _ _ => I) _
    (direct_recursive_guard_spec_canonical
      (completed_direct_environment_contract wfΣ decls translated)
      _ hInj hHeads hNorm _ wfΣ guardedPrefix)
    _ _ guardedPrefix (direct_instanceb_spec _ _) (direct_sortb_spec Σ)).
Qed.

Lemma ln_cast_declarations_soundness_of_reconstruction
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} guard (kernel : direct_kernel_assumptions)
    (staged : staged_terms_soundness_for guard) :
  ln_cast_declarations_soundness (direct_completed_guard guard).
Proof.
  intros Σ decls wfΣ translated retro.
  destruct (kernel.(kernel_injectivity) Σ wfΣ) as [hInj],
    (kernel.(kernel_normalization) Σ wfΣ) as [hNorm],
    (kernel.(kernel_comparison) Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (guarded := completed_reconstruction_guard_for guard staged
    Σ decls wfΣ translated hInj hNorm hComparison).
  eapply cast_declaration_soundness_of_reconstruction;
    try eassumption; try exact (fun _ _ => I);
    try apply direct_instanceb_spec; try apply direct_sortb_spec.
  now eapply TemplateLNHeadTrace.transparent_head_with_reduction.
Qed.
