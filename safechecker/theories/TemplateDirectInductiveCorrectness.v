(* Distributed under the terms of the MIT license. *)
(** Total execution and kernel soundness of direct mutual-inductive checking. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveAssembly TemplateDirectInductiveCheck
  TemplateDirectInductiveTyping TemplateStagedEnvironment TemplateDirectArityCheck
  TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckRecursive TemplateDirectCheckAcceptanceHelpers
  TemplateDirectConversionModel TemplateFenv TemplateStagedFenv.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record direct_inductive_resources {cf : checker_flags} {gc : GuardChecker} (guard : direct_sfenv_guard) : Prop := {
  direct_inductive_injectivity : forall Σ : global_env_ext, wf Σ -> ∥ Property1 Σ ∥;
  direct_inductive_normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  direct_inductive_comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥;
  direct_inductive_guard : forall (Σ : global_env_ext) se, wf Σ -> fenv_built se.(se_env) ->
    staged_declarations_translation Σ.1.(declarations) (se_list se) ->
    ∥ direct_recursive_guard_spec (Σ := Σ)
        (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) se) ∥
}.

Theorem direct_inductive_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (Σ : global_env_ext) decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn raw (own : raw.(Ast.Env.ind_universes) = Σ.2) {hretroW : RetroknowledgeWellformed Σ} :
  exists result, direct_inductive use_sprop guard (fenv_of decls) (direct_raw_ext Σ decls) kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ completed,
        on_inductive (lift_typing typing) Σ kn completed *
        (trans_minductive_body kn completed = Some checked) * (completed.(ind_universes) = Σ.2) ∥
    end.
Proof.
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  rewrite <- se_list_of in prefix.
  destruct (guarded Σ (se_of (fenv_of decls)) wfΣ (fenv_built_of decls) prefix) as [guardPrefix].
  unfold direct_inductive, direct_raw_ext, direct_prefix. cbn. rw own.
  unfold direct_arities_worker, direct_prepared_arities_worker. rw own.
  destruct (direct_arities_correct wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
    (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
    (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (se_of (fenv_of decls))) guardPrefix kn raw own)
    as [[signature|] [computed accepted]].
  all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated); try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_nat_ops_translated _ _ translated).
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct accepted as [[md [[wfAr erased] sameUniverses]]]. subst signature.
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  rewrite <- se_list_push in pending.
  destruct (injectivity _ wfAr) as [hInjAr], (normalization _ wfAr) as [hNormAr],
    (comparison _ wfAr) as [hComparisonAr], (guarded _ (se_push (fenv_of decls) kn _) wfAr (fenv_built_of decls) pending) as [guardPending].
  pose proof (hQuotAr := comparison_neutral_injectivity hComparisonAr).
  destruct (direct_inductive_bodies_correct Σ kn md wfΣ wfAr sameUniverses
    hInjAr hQuotAr hNormAr hComparisonAr _ pending _ (se_direct_environment_contract wfAr (se_push (fenv_of decls) kn _) (fenv_built_of decls) pending)
    (se_split_model _) (se_split_contract wfAr hInjAr hQuotAr hNormAr hComparisonAr (se_push (fenv_of decls) kn _) (fenv_built_of decls) pending)
    (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md)))
    (direct_sortb_spec (arities_env Σ kn md)) _ guardPending 0 md.(ind_bodies)
    raw.(Ast.Env.ind_bodies) (direct_all_bodies_selected md.(ind_bodies)))
    as [[bodies|] [checked valid]].
  2: { exists None. split; [eapply direct_bind_some; [exact computed|now apply direct_bind_none]|exact I]. }
  eexists. split.
  - eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact checked|apply hasdef_ret].
  - destruct valid as [[completed [[[same formed] erased] readback]]].
    apply sq. exists (direct_source_finished_block md completed). split; [split|].
    + exact (direct_finished_block_correct Σ kn md completed same
        (direct_arities_formation Σ kn md sameUniverses wfAr) formed).
    + exact (direct_finished_block_erasure kn md completed bodies same erased).
    + exact sameUniverses.
Qed.

Inductive direct_inductive_certificate {gc : GuardChecker} sprop guard fe env raw : Prop :=
| certify_direct_inductive {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) decls :
    sprop = use_sprop -> direct_inductive_resources guard -> ∥ wf Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ ->
    trans_global_decls Σ.1.(declarations) = Some decls ->
    fe = fenv_of decls -> env = direct_raw_ext Σ decls -> raw.(Ast.Env.ind_universes) = Σ.2 ->
    direct_inductive_certificate sprop guard fe env raw.

Definition direct_inductive_domain {gc : GuardChecker} sprop guard fe env kn raw
    (certificate : direct_inductive_certificate sprop guard fe env raw) :
  defined (direct_inductive sprop guard fe env kn raw).
Proof.
  destruct certificate as [cf gcc Σ decls -> resources [wfΣ] [hretroW] translated -> -> own].
  destruct (direct_inductive_sound guard resources Σ decls wfΣ translated kn raw own (hretroW := hretroW))
    as [result [[domain computed] sound]]. exact domain.
Qed.

Definition check_template_direct_inductive {gc : GuardChecker} sprop guard fe env kn raw certificate :=
  value (direct_inductive sprop guard fe env kn raw)
    (direct_inductive_domain sprop guard fe env kn raw certificate).

Theorem check_template_direct_inductive_sound {gc : GuardChecker} sprop guard fe env kn raw certificate checked :
  check_template_direct_inductive sprop guard fe env kn raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) decls completed,
      (env = direct_raw_ext Σ decls) * (trans_global_decls Σ.1.(declarations) = Some decls) *
      on_inductive (lift_typing (@typing cf gc)) Σ kn completed *
      (trans_minductive_body kn completed = Some checked) * (completed.(ind_universes) = Σ.2) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted).
  destruct certificate as [cf gcc Σ decls -> resources [wfΣ] [hretroW] translated -> -> own].
  destruct (direct_inductive_sound guard resources Σ decls wfΣ translated kn raw own (hretroW := hretroW))
    as [result [actual sound]].
  pose proof (same := direct_hasdef_unique _ _ _ actual computed). subst result.
  destruct sound as [[completed [[typed erased] univs]]].
  apply sq. exists cf, Σ, decls, completed. repeat first [assumption | reflexivity | split].
Qed.
