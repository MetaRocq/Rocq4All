(* Distributed under the terms of the MIT license. *)
(** The direct environment checker. Each inductive block is checked by the
    direct worker and then, before it enters the environment, its recorded
    uniform-parameter prefix is checked constructor by constructor
    ([declaration_uniform_block]). Accepted environments are therefore well
    formed at the uniform comparison criterion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICUniformParameters PCUICGuardSpecification PCUICPrimitiveFree
  PCUICPositivityDefault PCUICComparisonPositivity PCUICWeakeningEnvTyp PCUICUniformDeclaration.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Export TemplateDirectInductiveCorrectness.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductiveCorrectness TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectCheckCompleteness TemplateDirectConversionModel TemplateStaged.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateDirectArityCheck TemplateGuardSoundness.
From MetaRocq.PCUIC Require Import PCUICIndProjCheck.
From MetaRocq.SafeChecker Require Import TemplateUniformityPrimitives TemplateDeclarationUniformity TemplateDeclarationUniformityKernel.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Read the global constraints and primitive registrations of the checked
    Template prefix. On [direct_raw_ext Σ decls] this gives
    [template_positivity_environment_of Σ.1]. *)
Definition direct_uniform_environment_with_cumulativity cumulative (env : Ast.Env.global_env)
    : template_positivity_environment :=
  {|
    positivity_use_cumulativity := cumulative;
    positivity_global_constraints := env.(Ast.Env.universes).2;
    positivity_retroknowledge := env.(Ast.Env.retroknowledge)
  |}.

Definition direct_uniform_environment := direct_uniform_environment_with_cumulativity true.

(** The inductive worker: the direct block checks, then the uniform-parameter
    check of the checked block against the prefix. *)
Definition direct_uniform_inductive_with_flags (flags : checker_flags) guard : direct_inductive_worker :=
  fun env kn raw =>
    direct_bind (direct_inductive_with_flags flags guard env kn raw) (fun out =>
      p_bind (declaration_uniform_block env.1.(Ast.Env.declarations)
        (direct_uniform_environment_with_cumulativity (@use_cumulativity flags) env.1) kn out)
        (fun accepted => p_ret (if accepted then Some out else None))).

Definition direct_uniform_inductive sprop :=
  direct_uniform_inductive_with_flags (cumulative_checker_flags sprop).

(** Check an environment with the direct inductive checker and the declared
    recursive parameter uniformity check. *)
Definition direct_kernel_environment_with_flags flags guard :=
  direct_global_environment_with_flags flags (direct_completed_guard guard)
    (direct_uniform_inductive_with_flags flags guard).

Definition direct_kernel_environment sprop :=
  direct_kernel_environment_with_flags (cumulative_checker_flags sprop).

(** The base direct checker, without the uniform-parameter check; only used
    by regression tests to show what the uniform check adds. *)
Definition direct_base_kernel_environment_with_flags flags guard :=
  direct_global_environment_with_flags flags (direct_completed_guard guard)
    (direct_inductive_with_flags flags guard).

Definition direct_base_kernel_environment sprop :=
  direct_base_kernel_environment_with_flags (cumulative_checker_flags sprop).

(** The per-declaration part of [uniform_declaration_certificates]. *)
Definition direct_uniform_certificate {cf : checker_flags} {gc : GuardChecker} univs retro ds kn (d : global_decl) : Prop :=
  match d with
  | ConstantDecl _ => True
  | InductiveDecl md => forall i body, nth_error md.(ind_bodies) i = Some body ->
      forall cd, In cd body.(ind_ctors) ->
      ∥ constructor_uniform (convSpec0 typing) (mk_global_env univs ds retro, md.(ind_universes)) kn md cd.(cstr_type) ∥
  end.

Lemma direct_constant_declaration_shape flags guard check_ind univs retro decls kn c checked :
  direct_global_declaration_with_flags flags guard check_ind univs retro decls kn (Ast.Env.ConstantDecl c) ↦ Some checked ->
  exists c', checked = Ast.Env.ConstantDecl c'.
Proof.
  cbv beta zeta delta [direct_global_declaration_with_flags].
  destruct (direct_freshb kn decls); [|intro h; apply uniform_return_observation in h; discriminate].
  match goal with |- (if ?b then _ else _) ↦ _ -> _ => destruct b end;
    [|intro h; apply uniform_return_observation in h; discriminate].
  destruct (direct_registered_tags retro kn).
  - intro h. unfold direct_bind in h. apply uniform_bind_observation in h as [[a|] [_ h]];
      apply uniform_return_observation in h; [injection h as <-; eauto|discriminate].
  - destruct forallb; intro h; apply uniform_return_observation in h; [injection h as <-; eauto|discriminate].
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
  (kernel : direct_kernel_assumptions) (staged : staged_terms_soundness_for guard)
  (univs : ContextSet.t) (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_uniform_inductive_sound_using ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn rawm
    (fresh : fresh_global kn ds)
    (udecl : on_udecl univs (raw_universes_decl (Ast.Env.InductiveDecl rawm))) :
  let Σ := (mk_global_env univs ds retro, raw_universes_decl (Ast.Env.InductiveDecl rawm)) : global_env_ext in
  exists result,
    direct_uniform_inductive_with_flags cf guard (direct_raw_ext Σ decls) kn rawm ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ m,
        on_inductive (lift_typing typing) Σ kn m *
        (trans_minductive_body kn m = Some checked) * (m.(ind_universes) = Σ.2) *
        inductive_surface m *
        (forall i body, nth_error m.(ind_bodies) i = Some body ->
         forall cd, In cd body.(ind_ctors) ->
         ∥ constructor_uniform (convSpec0 typing) (mk_global_env univs ds retro, m.(ind_universes)) kn m cd.(cstr_type) ∥) ∥
    end.
Proof.
  intro Σ.
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  destruct (direct_inductive_sound_using guard kernel staged Σ decls wfΣ translated kn rawm eq_refl
    (hretroW := retroknowledge_wellformed_of_env Σ hretro)) as [[checked|] [computed sound]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct sound as [[m [[[typed erased] equal] surfaceM]]].
  assert (formed : wf (arities_env (mk_global_env univs ds retro, m.(ind_universes)) kn m)).
  { eapply wf_arities_env; try eassumption. all: cbn; rw equal; assumption. }
  pose proof (retroknowledge_wellformed_of_env
    (mk_global_env univs ds retro, m.(ind_universes)) hretro) as prefix_retro.
  destruct (kernel.(kernel_injectivity) _ formed) as [injective], (kernel.(kernel_normalization) _ formed) as [normal],
    (kernel.(kernel_comparison) _ formed) as [comparable].
  assert (typed' : on_inductive (lift_typing typing) (mk_global_env univs ds retro, m.(ind_universes)) kn m)
    by (rw equal; exact typed).
  assert (retroW : RetroknowledgeWellformed (arities_env (mk_global_env univs ds retro, m.(ind_universes)) kn m))
    by (apply retroknowledge_wellformed_arities_env; exact prefix_retro).
  destruct (declaration_checked_block_total (mk_global_env univs ds retro) decls kn m checked
    translated erased (onNpars typed') formed (hretroW := retroW) injective normal comparable typed')
    as [answer block].
  exists (if answer then Some checked else None). split.
  - eapply direct_bind_some; [exact computed|]. eapply hasdef_bind; [exact block|apply hasdef_ret].
  (* MERGE-CHECK: the added inductive_surface conjunct (from direct_inductive_sound) is expected to close by try assumption *)
  - destruct answer; [|exact I]. apply sq. exists m. split; [split; [split; [split|]|]|]; try assumption.
    exact (declaration_checked_block_sound (mk_global_env univs ds retro) decls kn m checked
      translated erased (onNpars typed') formed (hretroW := retroW) injective normal comparable typed' block).
Qed.


Lemma direct_kernel_declaration_correct_using ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro))
    (surface : surface_inductives (mk_global_env univs ds retro)) kn raw :
  exists result,
    direct_global_declaration_with_flags cf (direct_completed_guard guard) (direct_uniform_inductive_with_flags cf guard)
      univs retro decls kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ d,
        on_global_decls_data (lift_typing typing) univs retro ds kn d *
        (trans_global_decl kn d = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) *
        (direct_uniform_certificate univs retro ds kn d *
         surface_inductives (mk_global_env univs ((kn, d) :: ds) retro)) ∥
    end.
Proof.
  destruct raw as [rawc|rawm].
  - destruct (direct_kernel_constant_reconstruction_correct guard kernel staged (direct_uniform_inductive_with_flags cf guard)
      univs retro hunivs ds decls wfds translated hretro surface kn rawc) as [result [computed sound]].
    exists result. split; [exact computed|]. destruct result as [checked|]; [|exact I].
    destruct (direct_constant_declaration_shape _ _ _ _ _ _ _ _ _ computed) as [c' ->].
    destruct sound as [[d [[[data erased] retro'] surface']]]. apply sq. exists d.
    split; [split; [split|]|]; try assumption.
    split; [|exact surface'].
    destruct d as [|md]; [exact I|].
    cbn in erased. destruct (trans_minductive_body kn md); cbn in erased; discriminate.
  - unfold direct_global_declaration_with_flags. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs).
    destruct (direct_freshb kn decls) eqn:fresh.
    2: { exists None. split; [apply hasdef_ret|exact I]. }
    apply (direct_freshb_spec _ _ _ translated) in fresh.
    destruct (on_udecl_dec univs (raw_universes_decl (Ast.Env.InductiveDecl rawm))) as [udecl|bad].
    2: { exists None. split; [apply hasdef_ret|exact I]. }
    destruct (direct_uniform_inductive_sound_using ds decls wfds translated hretro kn rawm fresh udecl)
      as [[checked|] [computed sound]].
    + exists (Some (Ast.Env.InductiveDecl checked)). split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
        eapply direct_bind_some; [exact computed|apply hasdef_ret].
      * destruct sound as [[m [[[[typed erased] equal] surfaceM] certificates]]]. apply sq. exists (InductiveDecl m).
        split; [split; [split|]|].
        -- refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           ++ cbn. rw equal. exact udecl.
           ++ cbn. rw equal. exact typed.
        -- cbn. now rw erased.
        -- apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl _ e. discriminate e.
        -- split; [exact certificates|].
           apply surface_inductives_cons; [exact surface|now intros ? [= <-]].
    + try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
      exists None. split; [now apply direct_bind_none|exact I].
Qed.

Theorem direct_kernel_declarations_correct_using raws :
  exists result,
    direct_global_declarations_with_flags cf (direct_completed_guard guard) (direct_uniform_inductive_with_flags cf guard)
      univs retro raws ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ ds,
        on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ds retro) *
        (uniform_declaration_certificates univs retro ds *
         surface_inductives (mk_global_env univs ds retro)) ∥
    end.
Proof.
  induction raws as [|[kn raw] rest ih].
  - exists (Some []). split; [apply hasdef_ret|]. apply sq. exists [].
    split; [split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil]|].
    split; [exact I|]. intros kn' m. discriminate.
  - destruct ih as [[decls|] [computed sound]].
    all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). 2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct sound as [[ds [[[wfds translated] hretro] [certificates surface]]]].
    destruct (direct_kernel_declaration_correct_using ds decls wfds translated hretro surface kn raw)
      as [[checked|] [accepted sound]].
    + exists (Some ((kn, checked) :: decls)). split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact accepted|apply hasdef_ret].
      * destruct sound as [[d [[[typed erased] hretro'] [certificate surface']]]]. apply sq. exists ((kn, d) :: ds).
        split; [split; [split|exact hretro']|split; [|exact surface']].
        -- constructor; assumption.
        -- now apply trans_global_declarations_cons.
        -- split; [exact certificates|]. destruct d; exact certificate.
    + exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|now apply direct_bind_none].
Qed.
End Correctness.

Section LegacyCorrectness.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
  (resources : direct_inductive_resources guard)
  (univs : ContextSet.t) (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Local Definition legacy_kernel := kernel_assumptions_of_inductive_resources guard resources.
Local Definition legacy_staged := staged_terms_soundness_for_legacy guard resources.

Definition direct_uniform_inductive_sound :=
  direct_uniform_inductive_sound_using guard legacy_kernel legacy_staged univs retro hunivs.
Definition direct_kernel_declaration_correct :=
  direct_kernel_declaration_correct_using guard legacy_kernel legacy_staged univs retro hunivs.
Definition direct_kernel_declarations_correct :=
  direct_kernel_declarations_correct_using guard legacy_kernel legacy_staged univs retro hunivs.
End LegacyCorrectness.

(** Accepted environments are well formed at the uniform criterion. *)
Theorem direct_kernel_environment_uniform_correct_using {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (kernel : direct_kernel_assumptions) (staged : staged_terms_soundness_for guard) raw :
  exists result, direct_kernel_environment_with_flags cf guard raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ *
        (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  unfold direct_kernel_environment_with_flags, direct_global_environment_with_flags.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|invalid].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (direct_kernel_declarations_correct_using guard kernel staged raw.(Ast.Env.universes)
    raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations)) as [[ds|] [computed sound]].
  - eexists. split; [eapply direct_bind_some; [exact computed|apply hasdef_ret]|].
    destruct sound as [[decls [[[wfdecls translated] hretro] [certificates _]]]].
    destruct (uniform_global_environment (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge))
      (box univs, wfdecls) certificates) as [uniform].
    apply sq. exists (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge)).
    split; [split|exact hretro].
    + exact uniform.
    + unfold trans_global_env. cbn [declarations universes retroknowledge]. now rw translated.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Theorem direct_kernel_environment_uniform_correct {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) raw :
  exists result, direct_kernel_environment_with_flags cf guard raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ *
        (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  exact (direct_kernel_environment_uniform_correct_using guard
    (kernel_assumptions_of_inductive_resources guard resources)
    (staged_terms_soundness_for_legacy guard resources) raw).
Qed.

(** Uniform well-formedness implies production well-formedness. *)
Lemma direct_wf_uniform_production {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) :
  @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ ->
  @wf pcuic_positivity_criterion cf gc Σ.
Proof.
  apply on_global_env_criterion_transfer. intros Σ' kn md positive.
  eapply Alli_impl; [exact positive|]. intros i body constructors.
  eapply All_impl; [exact constructors|]. exact (fun _ certificate => fst certificate).
Qed.

Theorem direct_kernel_environment_correct {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) raw :
  exists result, direct_kernel_environment_with_flags cf guard raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  destruct (direct_kernel_environment_uniform_correct guard resources raw) as [result [computed sound]].
  exists result. split; [exact computed|]. destruct result as [checked|]; [|exact I].
  destruct sound as [[Σ [[uniform translated] hretro]]]. apply sq. exists Σ.
  split; [split|]; [exact (direct_wf_uniform_production Σ uniform)|assumption|assumption].
Qed.

(** The partial run of the public checker. *)
Definition run_template_kernel_environment_with_flags {tgc : TemplateGuardChecker} flags raw :=
  direct_kernel_environment_with_flags flags template_recursive_guard raw.

Definition run_template_kernel_environment {tgc : TemplateGuardChecker} sprop :=
  run_template_kernel_environment_with_flags (cumulative_checker_flags sprop).

Section ReconstructionCorrectness.
Context {gc : GuardChecker} {tgc : TemplateGuardChecker}
  (cf : checker_flags) (raw : Ast.Env.global_env)
  (certificate : reconstruction_kernel_environment_certificate_with_flags cf).

Local Lemma direct_kernel_environment_reconstruction_correct :
  exists result, run_template_kernel_environment_with_flags cf raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, @wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
        (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  destruct certificate as [gcc guard_sound assumptions].
  exact (direct_kernel_environment_uniform_correct_using template_recursive_guard assumptions
    (@template_guard_reconstruction_sound cf gc _ _ tgc guard_sound) raw).
Qed.

Definition direct_kernel_environment_domain_with_flags_reconstruction :
  defined (run_template_kernel_environment_with_flags cf raw).
Proof.
  destruct direct_kernel_environment_reconstruction_correct as [result [[domain computed] sound]].
  exact domain.
Qed.

Definition check_template_kernel_environment_with_flags_reconstruction : option Ast.Env.global_env :=
  value (run_template_kernel_environment_with_flags cf raw)
    direct_kernel_environment_domain_with_flags_reconstruction.

Theorem run_template_kernel_environment_with_flags_reconstruction_sound checked :
  run_template_kernel_environment_with_flags cf raw ↦ Some checked ->
  ∥ ∑ Σ, @wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
    (trans_global_env Σ = Some checked) ∥.
Proof.
  intro observed.
  destruct direct_kernel_environment_reconstruction_correct as [result [computed sound]].
  pose proof (same := direct_hasdef_unique _ _ _ computed observed). subst result.
  destruct sound as [[Σ [[uniform translated] _]]]. apply sq. exists Σ. exact (uniform, translated).
Qed.

Theorem check_template_kernel_environment_with_flags_reconstruction_sound checked :
  check_template_kernel_environment_with_flags_reconstruction = Some checked ->
  ∥ ∑ Σ, @wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
    (trans_global_env Σ = Some checked) ∥.
Proof.
  intro accepted.
  exact (run_template_kernel_environment_with_flags_reconstruction_sound checked
    (proj2 (hasdef_equiv _ _ _) accepted)).
Qed.

End ReconstructionCorrectness.

Definition direct_kernel_environment_domain_with_flags
    {gc : GuardChecker} {tgc : TemplateGuardChecker} cf raw
    (certificate : direct_kernel_environment_certificate_with_flags cf) :
  defined (direct_kernel_environment_with_flags cf template_recursive_guard raw).
Proof.
  exact (direct_kernel_environment_domain_with_flags_reconstruction cf raw
    (reconstruction_kernel_environment_certificate_of_legacy cf certificate)).
Qed.

Definition direct_kernel_environment_domain
    {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop :=
  @direct_kernel_environment_domain_with_flags gc tgc (cumulative_checker_flags sprop).

Definition check_template_kernel_environment_with_flags
    {gc : GuardChecker} {tgc : TemplateGuardChecker} cf raw certificate :=
  value (direct_kernel_environment_with_flags cf template_recursive_guard raw)
    (direct_kernel_environment_domain_with_flags cf raw certificate).

Definition check_template_kernel_environment
    {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop :=
  @check_template_kernel_environment_with_flags gc tgc (cumulative_checker_flags sprop).

Theorem run_template_kernel_environment_with_flags_uniform_sound
    {gc : GuardChecker} {tgc : TemplateGuardChecker}
    cf raw (certificate : direct_kernel_environment_certificate_with_flags cf) checked :
  run_template_kernel_environment_with_flags cf raw ↦ Some checked ->
  ∥ ∑ Σ, @wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
    (trans_global_env Σ = Some checked) ∥.
Proof.
  exact (run_template_kernel_environment_with_flags_reconstruction_sound cf raw
    (reconstruction_kernel_environment_certificate_of_legacy cf certificate) checked).
Qed.

Theorem run_template_kernel_environment_uniform_sound {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop raw (certificate : direct_kernel_environment_certificate sprop) checked :
  run_template_kernel_environment sprop raw ↦ Some checked ->
  ∥ ∑ (cf : checker_flags) Σ,
    @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ *
    (trans_global_env Σ = Some checked) ∥.
Proof.
  intro execution.
  destruct (run_template_kernel_environment_with_flags_uniform_sound
    (cumulative_checker_flags sprop) raw certificate checked execution) as [[Σ sound]].
  apply sq. exists (cumulative_checker_flags sprop), Σ. exact sound.
Qed.

Theorem check_template_kernel_environment_with_flags_sound
    {gc : GuardChecker} {tgc : TemplateGuardChecker} cf raw certificate checked :
  check_template_kernel_environment_with_flags cf raw certificate = Some checked ->
  ∥ ∑ Σ, @wf (uniform_comparison_positivity_criterion (@convSpec0 cf gc (@typing cf gc))) cf gc Σ *
    (trans_global_env Σ = Some checked) ∥.
Proof.
  intro accepted.
  exact (run_template_kernel_environment_with_flags_uniform_sound cf raw certificate checked
    (proj2 (hasdef_equiv _ _ _) accepted)).
Qed.

Theorem check_template_kernel_environment_sound {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) Σ,
    @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ * (trans_global_env Σ = Some checked) ∥.
Proof.
  intro accepted.
  exact (run_template_kernel_environment_uniform_sound sprop raw certificate checked
    (proj2 (hasdef_equiv _ _ _) accepted)).
Qed.

(** The kernel's checks certify the production criterion, so an accepted
    environment is well formed for every criterion that accepts at least as
    much, just as it is for every [GuardChecker] the executable guard meets. *)
Theorem check_template_kernel_environment_criterion_sound {gc : GuardChecker} {tgc : TemplateGuardChecker}
    {pc : PositivityCriterion} (accepts : forall cf, @accepts_production_positivity cf gc pc)
    sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) Σ, @wf pc cf gc Σ * (trans_global_env Σ = Some checked) ∥.
Proof.
  intro accepted.
  destruct (check_template_kernel_environment_sound sprop raw certificate checked accepted) as [[cf [Σ [wfΣ translated]]]].
  apply sq. exists cf, Σ.
  split; [exact (wf_production_transfer (accepts cf) Σ (direct_wf_uniform_production Σ wfΣ))|exact translated].
Qed.

Theorem check_template_kernel_environment_with_flags_reconstruction_agrees
    {gc : GuardChecker} {tgc : TemplateGuardChecker} cf raw
    (certificate : reconstruction_kernel_environment_certificate_with_flags cf)
    (legacy : direct_kernel_environment_certificate_with_flags cf) :
  check_template_kernel_environment_with_flags_reconstruction cf raw certificate =
  check_template_kernel_environment_with_flags cf raw legacy.
Proof.
  change (value (run_template_kernel_environment_with_flags cf raw)
      (direct_kernel_environment_domain_with_flags_reconstruction cf raw certificate) =
    value (run_template_kernel_environment_with_flags cf raw)
      (direct_kernel_environment_domain_with_flags cf raw legacy)).
  eapply direct_hasdef_unique.
  - apply (proj2 (hasdef_equiv _ _ (direct_kernel_environment_domain_with_flags_reconstruction cf raw certificate))).
    reflexivity.
  - apply (proj2 (hasdef_equiv _ _ (direct_kernel_environment_domain_with_flags cf raw legacy))).
    reflexivity.
Qed.
