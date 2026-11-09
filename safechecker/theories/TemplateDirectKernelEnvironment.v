(* Distributed under the terms of the MIT license. *)
(** A concrete recovery-free environment checker, including inductives. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateFenv TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck
  TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck
  TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel TemplateStagedEnvironment
  TemplateEnvUniverses  TemplateEnvWalk TemplateDirectArityCheck PCUICEqualityDec.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_kernel_environment sprop guard :=
  direct_global_environment sprop (direct_completed_guard guard) (direct_inductive sprop guard).

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (univs : ContextSet.t) (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_kernel_declaration_correct ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw :
  exists result,
    direct_global_declaration use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
      univs retro (fenv_of decls) kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ d,
        on_global_decls_data (lift_typing typing) univs retro ds kn d *
        (trans_global_decl kn d = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) ∥
    end.
Proof using resources hunivs.
Admitted. (* PROTO-ADMIT: S2.  As [direct_global_declaration_correct]. *)

Theorem direct_kernel_declarations_correct raws :
  exists result,
    direct_global_declarations use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
      univs retro raws ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ ds,
        on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ds retro) ∥
    end.
Proof.
  induction raws as [|[kn raw] rest ih].
  - exists (Some []). split; [now apply direct_global_declarations_nil|]. apply sq. exists [].
    split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil].
  - destruct ih as [[decls|] [computed sound]].
    all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated); try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_nat_ops_translated _ _ translated). 2: { exists None. split; [apply direct_global_declarations_cons; try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated); try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_nat_ops_translated _ _ translated); now apply direct_bind_none|exact I]. }
    destruct sound as [[ds [[wfds translated] hretro]]].
    destruct (direct_kernel_declaration_correct ds decls wfds translated hretro kn raw)
      as [[checked|] [accepted sound]].
    + exists (Some ((kn, checked) :: decls)). split.
      * apply direct_global_declarations_cons. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated); try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_nat_ops_translated _ _ translated). eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact accepted|apply hasdef_ret].
      * destruct sound as [[d [[typed erased] hretro']]]. apply sq. exists ((kn, d) :: ds). split; [split|exact hretro'].
        -- constructor; assumption.
        -- now apply trans_global_declarations_cons.
    + exists None. split; [|exact I]. apply direct_global_declarations_cons. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated); try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_nat_ops_translated _ _ translated). eapply direct_bind_some; [exact computed|now apply direct_bind_none].
Qed.
End Correctness.

Theorem direct_kernel_environment_correct {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) raw :
  exists result, direct_kernel_environment use_sprop guard raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  unfold direct_kernel_environment, direct_global_environment.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|invalid].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (direct_kernel_declarations_correct guard resources raw.(Ast.Env.universes)
    raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations)) as [[ds|] [computed sound]].
  - try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated); try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_nat_ops_translated _ _ translated). eexists. split; [eapply direct_bind_some; [exact computed|apply hasdef_ret]|].
    destruct sound as [[decls [[wfdecls translated] hretro]]]. apply sq.
    exists (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge)). split; [split|exact hretro].
    + exact (univs, wfdecls).
    + unfold trans_global_env. cbn [declarations universes retroknowledge]. now rw translated.
  - try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated); try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_nat_ops_translated _ _ translated). exists None. split; [now apply direct_bind_none|exact I].
Qed.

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
  intros Σ se wfΣ built translated. destruct (injectivity Σ wfΣ) as [hInj].
  exact (sq (template_guard_sound Σ se built translated wfΣ hInj)).
Qed.

(** The guard checkers are parameters, as everywhere; the flags, the
    correctness of the PCUIC guard and the coincidence of the Template guard
    with it are part of the certificate, since they depend on the flags. *)
Inductive direct_kernel_environment_certificate {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop : Prop :=
| certify_direct_kernel_environment {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations} :
    sprop = use_sprop -> direct_kernel_assumptions -> direct_kernel_environment_certificate sprop.

Definition direct_kernel_environment_domain {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw
    (certificate : direct_kernel_environment_certificate sprop) :
  defined (direct_kernel_environment sprop template_recursive_guard raw).
Proof.
  destruct certificate as [cf gcc tgco tgob -> assumptions].
  destruct (direct_kernel_environment_correct template_recursive_guard (template_guard_resources assumptions) raw)
    as [r [[domain computed] sound]]. exact domain.
Qed.

(** The checker the pipeline extracts, running the Template guard it is given
    together with the kernel's restrictions on recursive blocks. *)
Definition check_template_kernel_environment {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw certificate :=
  value (direct_kernel_environment sprop template_recursive_guard raw) (direct_kernel_environment_domain sprop raw certificate).

Theorem check_template_kernel_environment_sound {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) Σ, @wf _ cf gc Σ * (trans_global_env Σ = Some checked) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted).
  destruct certificate as [cf gcc tgco tgob -> assumptions].
  destruct (direct_kernel_environment_correct template_recursive_guard (template_guard_resources assumptions) raw)
    as [result [actual sound]].
  pose proof (same := direct_hasdef_unique _ _ _ actual computed). subst result.
  destruct sound as [[Σ sound]]. apply sq. exists cf, Σ. exact (fst sound).
Qed.
