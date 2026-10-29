(* Distributed under the terms of the MIT license. *)
(** A concrete recovery-free environment checker, including inductives. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck
  TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck
  TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel TemplateStagedEnvironment
  TemplateEnvUniverses  TemplateEnvWalk TemplateDirectArityCheck PCUICEqualityDec.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The kernel environment checker running the conversion engine [engine]:
    its completed model on constant declarations, its staged model on the
    constructor types of inductive blocks ([direct_inductive_with]; arities
    stay on the completed split step). *)
Definition direct_kernel_environment_with (engine : conversion_engine) sprop guard :=
  direct_global_environment (engine_model engine) sprop (direct_completed_guard guard)
    (direct_inductive_with (engine_staged_model engine) sprop guard).

Definition direct_kernel_environment sprop guard :=
  direct_kernel_environment_with old_engine sprop guard.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (engine : conversion_engine) guard (resources : direct_inductive_resources guard)
  (assumed : engine_resources engine) (univs : ContextSet.t) (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_kernel_declaration_correct ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw :
  exists result,
    direct_global_declaration (engine_model engine) use_sprop (direct_completed_guard guard) (direct_inductive_with (engine_staged_model engine) use_sprop guard)
      univs retro decls kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ d,
        on_global_decls_data (lift_typing typing) univs retro ds kn d *
        (trans_global_decl kn d = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) ∥
    end.
Proof.
  unfold direct_global_declaration.
  destruct (direct_freshb kn decls) eqn:fresh.
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  apply (direct_freshb_spec _ _ _ translated) in fresh.
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [udecl|bad].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  pose (Σ := (mk_global_env univs ds retro, raw_universes_decl raw) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (hunivs, wfds).
  destruct resources as [injectivity normalization comparison guardCorrect].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  destruct (guardCorrect Σ _ wfΣ (staged_translation_completed _ _ translated)) as [guarded].
  destruct raw as [rawc|rawm].
  - destruct (direct_registered_tags retro kn) as [|tag tags] eqn:registered.
    2: { destruct (forallb (fun tag => direct_primitive_shape tag rawc) (tag :: tags)) eqn:shapes.
         2: { exists None. split; [apply hasdef_ret|exact I]. }
         exists (Some (Ast.Env.ConstantDecl rawc)). split; [apply hasdef_ret|].
         assert (shape : forall tag', In tag' (tag :: tags) -> direct_primitive_shape tag' rawc = true).
         { intros tag' hin. exact (proj1 (forallb_forall _ _) shapes tag' hin). }
         destruct (direct_primitive_shape_sound (mk_global_env univs ds retro) kn tag rawc (shape tag (or_introl eq_refl)))
           as [d [typed [erased invs]]].
         apply sq. exists (ConstantDecl d).
         assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
         { exact (f_equal Ast.Env.cst_universes erased). }
         split; [split|].
         - refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           + cbn. now rw equal.
           + cbn. rw equal. exact typed.
         - cbn. now rw erased.
         - apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc e. injection e as <-.
           rw direct_primitive_constant_env in hc.
           apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc.
           exact (invs _ (shape _ hc)). }
    pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
    destruct (direct_constant_declaration_correct wfΣ hInj hNorm hComparison
      (completed_direct_environment_contract wfΣ decls translated)
      (engine_contract engine wfΣ retroI hInj hNorm hComparison (assumed _ wfΣ) decls translated)
      (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
      (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _ guarded kn rawc)
      as [[s|] [computed sound]].
    + eexists. split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). eapply direct_bind_some; [exact computed|apply hasdef_ret].
      * destruct sound as [[d [typed erased]]]. apply sq. exists (ConstantDecl d).
        assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
        { exact (f_equal Ast.Env.cst_universes erased). }
        split; [split|].
        -- refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           ++ cbn. now rw equal.
           ++ cbn. rw equal. exact typed.
        -- cbn. now rw erased.
        -- apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc _. exfalso.
           rw direct_primitive_constant_env in hc.
           apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc. exact hc.
    + try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). exists None. split; [now apply direct_bind_none|exact I].
  - assert (res : direct_inductive_resources guard) by (constructor; assumption).
    destruct (direct_inductive_with_sound engine guard res assumed Σ decls wfΣ translated kn rawm eq_refl (hretroW := retroknowledge_wellformed_of_env Σ hretro))
      as [[checked|] [computed sound]].
    + exists (Some (Ast.Env.InductiveDecl checked)). split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). eapply direct_bind_some; [exact computed|apply hasdef_ret].
      * destruct sound as [[m [[typed erased] equal]]]. apply sq. exists (InductiveDecl m). split; [split|].
        -- refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           ++ cbn. rw equal. exact udecl.
           ++ cbn. rw equal. exact typed.
        -- cbn. now rw erased.
        -- apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl _ e. discriminate e.
    + try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). exists None. split; [now apply direct_bind_none|exact I].
Qed.

Theorem direct_kernel_declarations_correct raws :
  exists result,
    direct_global_declarations (engine_model engine) use_sprop (direct_completed_guard guard) (direct_inductive_with (engine_staged_model engine) use_sprop guard)
      univs retro raws ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ ds,
        on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ds retro) ∥
    end.
Proof.
  induction raws as [|[kn raw] rest ih].
  - exists (Some []). split; [apply hasdef_ret|]. apply sq. exists [].
    split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil].
  - destruct ih as [[decls|] [computed sound]].
    all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). 2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct sound as [[ds [[wfds translated] hretro]]].
    destruct (direct_kernel_declaration_correct ds decls wfds translated hretro kn raw)
      as [[checked|] [accepted sound]].
    + exists (Some ((kn, checked) :: decls)). split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact accepted|apply hasdef_ret].
      * destruct sound as [[d [[typed erased] hretro']]]. apply sq. exists ((kn, d) :: ds). split; [split|exact hretro'].
        -- constructor; assumption.
        -- now apply trans_global_declarations_cons.
    + try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|now apply direct_bind_none].
Qed.
End Correctness.

Theorem direct_kernel_environment_with_correct {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} engine guard
    (resources : direct_inductive_resources guard) (assumed : engine_resources engine) raw :
  exists result, direct_kernel_environment_with engine use_sprop guard raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  unfold direct_kernel_environment_with, direct_global_environment.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|invalid].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (direct_kernel_declarations_correct engine guard resources assumed raw.(Ast.Env.universes)
    raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations)) as [[ds|] [computed sound]].
  - try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). eexists. split; [eapply direct_bind_some; [exact computed|apply hasdef_ret]|].
    destruct sound as [[decls [[wfdecls translated] hretro]]]. apply sq.
    exists (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge)). split; [split|exact hretro].
    + exact (univs, wfdecls).
    + unfold trans_global_env. cbn [declarations universes retroknowledge]. now rw translated.
  - try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). exists None. split; [now apply direct_bind_none|exact I].
Qed.

Theorem direct_kernel_environment_correct {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) raw :
  exists result, direct_kernel_environment use_sprop guard raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥
    end.
Proof. exact (direct_kernel_environment_with_correct old_engine guard resources old_engine_resources raw). Qed.

(** What the checker assumes besides the guard, whose coincidence with the
    PCUIC guard [TemplateGuardSpecification] states as a class hypothesis. *)
Record direct_kernel_assumptions {cf : checker_flags} {gc : GuardChecker} : Prop := {
  kernel_injectivity : forall Σ : global_env_ext, wf Σ -> ∥ Property1 Σ ∥;
  kernel_normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  kernel_comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥
}.

Lemma template_guard_resources {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {tgc : TemplateGuardChecker} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations}
    (assumptions : direct_kernel_assumptions) :
  direct_inductive_resources template_recursive_guard.
Proof.
  destruct assumptions as [injectivity normalization comparison].
  constructor; [exact injectivity|exact normalization|exact comparison|].
  intros Σ ds wfΣ translated. destruct (injectivity Σ wfΣ) as [hInj].
  exact (sq (template_guard_sound Σ ds translated wfΣ hInj)).
Qed.

(** The guard checkers are parameters, as everywhere; the flags, the
    correctness of the PCUIC guard and the coincidence of the Template guard
    with it are part of the certificate, since they depend on the flags.
    The certificate of the checker running [engine] also carries the
    engine's assumptions of every well-formed environment
    ([engine_resources engine], under the same flags); for [old_engine]
    they are [True]. *)
Inductive direct_kernel_environment_certificate_with {gc : GuardChecker} {tgc : TemplateGuardChecker}
    (engine : conversion_engine) sprop : Prop :=
| certify_direct_kernel_environment_with {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations} :
    sprop = use_sprop -> direct_kernel_assumptions -> engine_resources engine ->
    direct_kernel_environment_certificate_with engine sprop.

(** The certificate of the default checker: [old_engine]'s. *)
Definition direct_kernel_environment_certificate {gc : GuardChecker} {tgc : TemplateGuardChecker} (sprop : bool) : Prop :=
  direct_kernel_environment_certificate_with old_engine sprop.

Definition certify_direct_kernel_environment {gc : GuardChecker} {tgc : TemplateGuardChecker}
    {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations} sprop
    (flags : sprop = use_sprop) (assumptions : direct_kernel_assumptions) : direct_kernel_environment_certificate sprop :=
  certify_direct_kernel_environment_with old_engine sprop flags assumptions old_engine_resources.

Definition direct_kernel_environment_with_domain {gc : GuardChecker} {tgc : TemplateGuardChecker} engine sprop raw
    (certificate : direct_kernel_environment_certificate_with engine sprop) :
  defined (direct_kernel_environment_with engine sprop template_recursive_guard raw).
Proof.
  destruct certificate as [cf gcc tgco tgob -> assumptions assumed].
  destruct (direct_kernel_environment_with_correct engine template_recursive_guard (template_guard_resources assumptions) assumed raw)
    as [r [[domain computed] sound]]. exact domain.
Qed.

Definition direct_kernel_environment_domain {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw
    (certificate : direct_kernel_environment_certificate sprop) :
  defined (direct_kernel_environment sprop template_recursive_guard raw) :=
  direct_kernel_environment_with_domain old_engine sprop raw certificate.

(** The checker running the conversion engine [engine] and the Template
    guard it is given. *)
Definition check_template_kernel_environment_with {gc : GuardChecker} {tgc : TemplateGuardChecker}
    (engine : conversion_engine) sprop raw (certificate : direct_kernel_environment_certificate_with engine sprop) :=
  value (direct_kernel_environment_with engine sprop template_recursive_guard raw)
    (direct_kernel_environment_with_domain engine sprop raw certificate).

(** The checker the pipeline extracts by default: [old_engine]. *)
Definition check_template_kernel_environment {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw
    (certificate : direct_kernel_environment_certificate sprop) :=
  check_template_kernel_environment_with old_engine sprop raw certificate.

Theorem check_template_kernel_environment_with_sound {gc : GuardChecker} {tgc : TemplateGuardChecker} engine sprop raw certificate checked :
  check_template_kernel_environment_with engine sprop raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) Σ, @wf _ cf gc Σ * (trans_global_env Σ = Some checked) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted).
  destruct certificate as [cf gcc tgco tgob -> assumptions assumed].
  destruct (direct_kernel_environment_with_correct engine template_recursive_guard (template_guard_resources assumptions) assumed raw)
    as [result [actual sound]].
  pose proof (same := direct_hasdef_unique _ _ _ actual computed). subst result.
  destruct sound as [[Σ sound]]. apply sq. exists cf, Σ. exact (fst sound).
Qed.

Theorem check_template_kernel_environment_sound {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) Σ, @wf _ cf gc Σ * (trans_global_env Σ = Some checked) ∥.
Proof. exact (check_template_kernel_environment_with_sound old_engine sprop raw certificate checked). Qed.
