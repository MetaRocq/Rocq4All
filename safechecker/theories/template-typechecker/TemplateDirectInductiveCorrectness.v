From MetaRocq.SafeChecker Require Import TemplateNatStagedContext.
From MetaRocq.SafeChecker Require Import TemplateRecursiveInstances.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require PCUICPrimitiveFree PCUICAst PCUICTyping PCUICCumulativitySpec PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICCtxInst.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate PCUICToTemplateVariance PCUICToTemplateRecArgs.
From MetaRocq.SafeChecker Require TemplateBidirectional TemplateConversionFoundations TemplateRecursiveWellformed.
From MetaRocq.SafeChecker Require TemplateDirectInductive TemplateStaged TemplateDirectArityCheck TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateGuardSpecification TemplateGuardSpecificationCompleteness TemplateDirectDeclarationCheck TemplateDirectConversionModel.
From MetaRocq.PCUIC Require PCUICEnvUniverses.
From MetaRocq.TemplatePCUIC Require TemplateEnvWalk.
From MetaRocq.PCUIC Require PCUICIndProjCheck.
From MetaRocq.SafeChecker Require TemplateDirectConstructorCheck TemplateConversionEnvironmentModel TemplateConstructorCompleteness TemplateCheckCompleteness TemplateIndCheck.
From MetaRocq.PCUIC Require PCUICTelescopeType PCUICConstructorType PCUICNestedPositivity.
From Partial Require Util Partial PFix.
From Stdlib Require ssreflect ssrbool.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningEnvTyp.

(** * TemplateDirectInductiveCorrectness *)
(** Total execution and kernel soundness of direct mutual-inductive checking. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateVariance PCUICToTemplateRecArgs.
Import TemplateDirectInductive TemplateStaged TemplateDirectArityCheck TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateGuardSpecification TemplateGuardSpecificationCompleteness TemplateDirectDeclarationCheck TemplateDirectConversionModel PCUICEnvUniverses TemplateEnvWalk PCUICIndProjCheck.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasureNormalDeterminism.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckCompleteness.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record direct_inductive_resources {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (guard : direct_staged_guard) : Prop := {
  direct_inductive_injectivity : forall Σ : global_env_ext, wf Σ -> ∥ DeepTypeCtorInjStatement Σ ∥;
  direct_inductive_normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  direct_inductive_comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥;
  direct_inductive_guard : forall (Σ : global_env_ext) ds, wf Σ ->
    staged_declarations_translation Σ.1.(declarations) ds ->
    direct_recursive_guard_spec (Σ := Σ)
      (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds)
}.

Lemma direct_finished_block_positivity {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn md completed
    (same : All2 direct_same_signature md.(ind_bodies) completed)
    (positive : Alli (fun i body => All (fun cd =>
      positive_cstr Σ kn md i [] cd.(cstr_type)) body.(ind_ctors)) 0 completed) :
  positive_inductive (PositivityCriterion := pcuic_positivity_criterion)
    Σ kn (direct_source_finished_block md completed).
Proof.
  change (Alli (fun i body => All (fun cd =>
    comparison_positive_constructor (convSpec0 typing) Σ kn
      (direct_source_finished_block md completed) i [] cd.(cstr_type)) body.(ind_ctors))
    0 completed).
  assert (same_arities : All2 (fun body body' => Box (ind_realargs body = ind_realargs body'))
    md.(ind_bodies) completed).
  { eapply All2_impl; [exact same|]. intros body body' equal.
    apply box. now apply direct_same_signature_realargs. }
  eapply Alli_impl; [exact positive|]. intros i body typed.
  eapply All_impl; [exact typed|]. intros cd constructor_positive.
  eapply (PCUICNestedPositivity.comparison_positive_constructor_block_transport
    (convSpec0 typing) Σ kn md (direct_source_finished_block md completed)).
  - reflexivity.
  - exact same_arities.
  - exact (positive_constructor_is_comparison_nested (convSpec0 typing) _ _ _ _ _ _
      constructor_positive).
Qed.

(** The finished block keeps the signature's telescopes, which carry no root
    lift, and its typed constructors give the index clause (TO_REVIEW.md, 54). *)
Lemma direct_finished_block_surface {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (Σ : global_env_ext) kn md completed (wfAr : wf (arities_env Σ kn md))
    (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md)) (hInj : DeepTypeCtorInjStatement (arities_env Σ kn md))
    (surfaceMd : forall b, In b md.(ind_bodies) ->
      Forall (fun d => not_up d.(decl_type)) (md.(ind_params) ,,, b.(ind_indices)))
    (same : All2 direct_same_signature md.(ind_bodies) completed)
    (formed : Alli (on_ind_body (lift_typing typing) Σ kn md) 0 completed) :
  inductive_surface (direct_source_finished_block md completed).
Proof.
  intros b hin. cbn in hin |- *. split.
  - clear formed. induction same as [|b0 b' sig rest same tl ih]; [destruct hin|].
    destruct hin as [<-|hin]; [|apply ih; [intros b1 h1; apply surfaceMd; now right|exact hin]].
    have e : b0.(ind_indices) = b'.(ind_indices) by exact (f_equal ind_indices same).
    rw -e. apply surfaceMd. now left.
  - clear same. set (k0 := 0) in formed. clearbody k0.
    induction formed as [k|k b' rest ob formed ih]; [destruct hin|].
    destruct hin as [<-|hin]; [|exact (ih hin)].
    exact (on_ind_body_constructor_surface Σ kn md wfAr hNorm hInj k b' ob).
Qed.

(** Only two environments can occur during this call. The second
    exposes the new arities while the bodies are checked. *)
Theorem direct_inductive_sound_at {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (guard : direct_staged_guard)
    (Σ : global_env_ext) decls
    (injectivity : forall Θ : global_env_ext, wf Θ -> ∥ DeepTypeCtorInjStatement Θ ∥)
    (normalization : forall Θ : global_env_ext, wf Θ -> ∥ TypingCertificates.DeepNormalizationIn Θ ∥)
    (comparison : forall Θ : global_env_ext, wf Θ -> ∥ DeclarativeComparisonInjectivity Θ ∥)
    (guarded : forall (Θ : global_env_ext) ds,
      (Θ = Σ \/ exists name md, Θ = arities_env Σ name md) ->
      wf Θ -> staged_declarations_translation Θ.1.(declarations) ds ->
      direct_recursive_guard_spec (Σ := Θ)
        (guard Θ.1.(universes) Θ.2 Θ.1.(retroknowledge) ds))
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn raw (own : raw.(Ast.Env.ind_universes) = Σ.2) {hretroW : RetroknowledgeWellformed Σ} :
  exists result, direct_inductive_with_flags cf guard (direct_raw_ext Σ decls) kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ completed,
        on_inductive (lift_typing typing) Σ kn completed *
        (trans_minductive_body kn completed = Some checked) * (completed.(ind_universes) = Σ.2) *
        inductive_surface completed ∥
    end.
Proof.
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  pose proof (guarded Σ _ (or_introl eq_refl) wfΣ prefix) as guardPrefix.
  unfold direct_inductive_with_flags, direct_raw_ext, direct_prefix. cbn.
  unfold direct_prepared_arities_worker_with_cumulativity. rw direct_arities_with_prepared_universes. rw own.
