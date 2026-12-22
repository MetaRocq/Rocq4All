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

Theorem direct_inductive_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (Σ : global_env_ext) decls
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
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  pose proof (guarded Σ _ wfΣ prefix) as guardPrefix.
  unfold direct_inductive_with_flags, direct_raw_ext, direct_prefix. cbn.
  unfold direct_prepared_arities_worker_with_cumulativity. rw direct_arities_with_prepared_universes. rw own.
  destruct (direct_arities_correct wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
    (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
    (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls)) guardPrefix kn raw own)
    as [[signature|] [computed accepted]].
  all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct accepted as [[md [[[wfAr erased] sameUniverses] surfaceMd]]]. subst signature.
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  destruct (injectivity _ wfAr) as [hInjAr], (normalization _ wfAr) as [hNormAr],
    (comparison _ wfAr) as [hComparisonAr].
  pose proof (guarded _ _ wfAr pending) as guardPending.
  pose proof (hQuotAr := comparison_neutral_injectivity hComparisonAr).
  destruct (direct_inductive_bodies_correct Σ kn md wfΣ wfAr sameUniverses
    hInjAr hQuotAr hNormAr hComparisonAr _ pending
    (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md)))
    (direct_sortb_spec (arities_env Σ kn md)) _ guardPending 0 md.(ind_bodies)
    raw.(Ast.Env.ind_bodies) (direct_all_bodies_selected md.(ind_bodies)))
    as [[bodies|] [checked valid]].
  2: { exists None. split; [eapply direct_bind_some; [exact computed|now apply direct_bind_none]|exact I]. }
  destruct (template_inductive_formation_okb kn (direct_finished_block (trans_mutual_signature md) bodies)) eqn:formation.
  2: { exists None. split; [|exact I].
       eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact checked|].
       cbv beta. rw formation. apply hasdef_ret. }
  eexists. split.
  - eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact checked|].
    cbv beta. rw formation. apply hasdef_ret.
  - destruct valid as [[completed [[[[same formed] erased] readback] positive]]].
    pose proof (finished := direct_finished_block_erasure kn md completed bodies same erased).
    apply andb_true_iff in formation as [formation instances].
    apply andb_true_iff in formation as [variance independence].
    apply sq. exists (direct_source_finished_block md completed). split; [split; [split|]|].
    + refine (direct_finished_block_correct Σ kn md completed same
        (direct_arities_formation Σ kn md sameUniverses wfAr) formed _ _
        (direct_finished_block_positivity Σ kn md completed same positive) _).
      * now rw -(template_variance_okb_trans _ _ _ finished).
      * now rw -(template_rec_args_independentb_trans _ _ _ finished).
      * exact (direct_finished_block_recursive_instances kn md completed bodies same erased instances).
    + exact finished.
    + exact sameUniverses.
    + exact (direct_finished_block_surface Σ kn md completed wfAr hNormAr hInjAr surfaceMd same formed).
Qed.

Inductive direct_inductive_certificate_with_flags {gc : GuardChecker} (cf : checker_flags) guard env raw : Prop :=
| certify_direct_inductive_with_flags {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf gc} (Σ : global_env_ext) decls :
    @direct_inductive_resources cf gc _ _ guard -> ∥ @wf _ cf gc Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ ->
    trans_global_decls Σ.1.(declarations) = Some decls ->
    env = direct_raw_ext Σ decls -> raw.(Ast.Env.ind_universes) = Σ.2 ->
    direct_inductive_certificate_with_flags cf guard env raw.

Definition direct_inductive_domain_with_flags {gc : GuardChecker} cf guard env kn raw
    (certificate : direct_inductive_certificate_with_flags cf guard env raw) :
  defined (direct_inductive_with_flags cf guard env kn raw).
Proof.
  destruct certificate as [gcc Σ decls resources [wfΣ] [hretroW] translated -> own].
  destruct (direct_inductive_sound guard resources Σ decls wfΣ translated kn raw own (hretroW := hretroW))
    as [result [[domain computed] sound]]. exact domain.
Qed.

Definition check_template_direct_inductive_with_flags {gc : GuardChecker} cf guard env kn raw certificate :=
  value (direct_inductive_with_flags cf guard env kn raw)
    (direct_inductive_domain_with_flags cf guard env kn raw certificate).

Theorem check_template_direct_inductive_with_flags_sound {gc : GuardChecker} cf guard env kn raw certificate checked :
  check_template_direct_inductive_with_flags cf guard env kn raw certificate = Some checked ->
  ∥ ∑ (Σ : global_env_ext) decls completed,
      (env = direct_raw_ext Σ decls) * (trans_global_decls Σ.1.(declarations) = Some decls) *
      on_inductive (lift_typing (@typing cf gc)) Σ kn completed *
      (trans_minductive_body kn completed = Some checked) * (completed.(ind_universes) = Σ.2) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted).
  destruct certificate as [gcc Σ decls resources [wfΣ] [hretroW] translated -> own].
  destruct (direct_inductive_sound guard resources Σ decls wfΣ translated kn raw own (hretroW := hretroW))
    as [result [actual sound]].
  pose proof (same := direct_hasdef_unique _ _ _ actual computed). subst result.
  destruct sound as [[completed [[[typed erased] univs] _]]].
  apply sq. exists Σ, decls, completed. repeat first [assumption | reflexivity | split].
Qed.

Definition direct_inductive_certificate {gc : GuardChecker} sprop :=
  @direct_inductive_certificate_with_flags gc (cumulative_checker_flags sprop).

Definition direct_inductive_domain {gc : GuardChecker} sprop :=
  @direct_inductive_domain_with_flags gc (cumulative_checker_flags sprop).

Definition check_template_direct_inductive {gc : GuardChecker} sprop :=
  @check_template_direct_inductive_with_flags gc (cumulative_checker_flags sprop).

Theorem check_template_direct_inductive_sound
    {gc : GuardChecker} sprop guard env kn raw certificate checked :
  check_template_direct_inductive sprop guard env kn raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) decls completed,
      (env = direct_raw_ext Σ decls) * (trans_global_decls Σ.1.(declarations) = Some decls) *
      on_inductive (lift_typing (@typing cf gc)) Σ kn completed *
      (trans_minductive_body kn completed = Some checked) * (completed.(ind_universes) = Σ.2) ∥.
Proof.
  intro accepted.
  destruct (check_template_direct_inductive_with_flags_sound
    (cumulative_checker_flags sprop) guard env kn raw certificate checked accepted)
    as [[Σ [decls [completed evidence]]]].
  apply sq. exists (cumulative_checker_flags sprop), Σ, decls, completed. exact evidence.
Qed.

(** The constant case of declaration checking never runs the inductive
    worker, so it is sound for any positivity criterion and any worker. *)
Section ConstantCorrectness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard) (check_ind : direct_inductive_worker)
  (univs : ContextSet.t) (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_kernel_constant_correct_with ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro))
    (surface : surface_inductives (mk_global_env univs ds retro)) kn rawc :
  exists result,
    direct_global_declaration_with_flags cf (direct_completed_guard guard) check_ind
      univs retro decls kn (Ast.Env.ConstantDecl rawc) ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ d,
        on_global_decls_data (lift_typing typing) univs retro ds kn d *
        (trans_global_decl kn d = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) *
        surface_inductives (mk_global_env univs ((kn, d) :: ds) retro) ∥
    end.
Proof.
  unfold direct_global_declaration_with_flags. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs).
  destruct (direct_freshb kn decls) eqn:fresh.
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  apply (direct_freshb_spec _ _ _ translated) in fresh.
  destruct (on_udecl_dec univs (raw_universes_decl (Ast.Env.ConstantDecl rawc))) as [udecl|bad].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  pose (Σ := (mk_global_env univs ds retro, raw_universes_decl (Ast.Env.ConstantDecl rawc)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  destruct resources as [injectivity normalization comparison guardCorrect].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (guardCorrect Σ _ wfΣ (staged_translation_completed _ _ translated)) as guarded.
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
         split; [split; [split|]|]; cycle 3.
         { apply surface_inductives_cons; [exact surface|discriminate]. }
         - refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           + cbn. now rw equal.
           + cbn. rw equal. exact typed.
         - cbn. now rw erased.
         - apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc e. injection e as <-.
           rw direct_primitive_constant_env in hc.
           apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc.
           exact (invs _ (shape _ hc)). }
    pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
    destruct (direct_arithmetic_constant_check_correct wfΣ hInj hHeads hNorm hComparison
      decls translated
      (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
      (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _ guarded
      (surface_inductives_quot_eq _ (Retroknowledge.retro_eq retro) surface) kn rawc)
      as [[s|] [computed sound]].
    + eexists. split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). eapply direct_bind_some; [exact computed|apply hasdef_ret].
      * destruct sound as [sound ->]. destruct sound as [[d [typed erased]]]. apply sq. exists (ConstantDecl d).
        assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
        { exact (f_equal Ast.Env.cst_universes erased). }
        split; [split; [split|]|]; cycle 3.
        { apply surface_inductives_cons; [exact surface|discriminate]. }
        -- refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           ++ cbn. now rw equal.
           ++ cbn. rw equal. exact typed.
        -- cbn. rw direct_constant_view_shared_eq. now rw erased.
        -- apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc _. exfalso.
           rw direct_primitive_constant_env in hc.
           apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc. exact hc.
    + try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). exists None. split; [now apply direct_bind_none|exact I].
Qed.
End ConstantCorrectness.

(** The kernel supplies these facts for every well-formed environment.
    Typed guard correspondence reuses them when recovering annotations. *)
Record direct_kernel_assumptions {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} : Prop := {
  kernel_injectivity : forall Σ : global_env_ext, wf Σ -> ∥ DeepTypeCtorInjStatement Σ ∥;
  kernel_normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  kernel_comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥
}.

Lemma template_guard_resources {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {tgc : TemplateGuardChecker} {tgco : TemplateGuardCorrespondence} {tgob : TemplateGuardObligations}
    (assumptions : direct_kernel_assumptions) :
  direct_inductive_resources template_recursive_guard.
Proof.
  destruct assumptions as [injectivity normalization comparison].
  constructor; [exact injectivity|exact normalization|exact comparison|].
  intros Σ ds wfΣ translated. destruct (injectivity Σ wfΣ) as [hInj].
  destruct (normalization Σ wfΣ) as [hNorm].
  destruct (comparison Σ wfΣ) as [hComparison].
  exact (template_guard_sound Σ ds translated wfΣ hInj hNorm hComparison).
Qed.

(** A shared annotated witness for the erased block at each recursive
    call. This is a soundness condition only. Completeness still uses
    the reverse implication of typed correspondence. *)
Definition direct_kernel_blocks {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {tgc : TemplateGuardChecker} : Prop :=
  forall (Σ : global_env_ext) ds, wf Σ ->
    staged_declarations_translation Σ.1.(declarations) ds ->
    forall Γ co raw, direct_recursive_witness_at (Σ := Σ)
      (template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds) Γ co raw.

Lemma block_guard_resources {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker}
    (blocks : direct_kernel_blocks) (assumptions : direct_kernel_assumptions) :
    direct_inductive_resources template_recursive_guard.
Proof.
  destruct assumptions as [inj norm cmp].
  constructor; [exact inj|exact norm|exact cmp|].
  intros Σ ds well tr. apply direct_recursive_guard_blocks. exact (blocks Σ ds well tr).
Qed.

Inductive direct_kernel_environment_certificate_with_flags
    {gc : GuardChecker} {tgc : TemplateGuardChecker} (cf : checker_flags) : Prop :=
| certify_direct_blocks
    {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf gc} :
    @direct_kernel_blocks cf gc _ tgc ->
    @direct_kernel_assumptions cf gc _ _ ->
    direct_kernel_environment_certificate_with_flags cf.

Definition direct_kernel_environment_certificate
    {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop :=
  @direct_kernel_environment_certificate_with_flags gc tgc (cumulative_checker_flags sprop).

(** The guard equivalence is conditional on a derivation. For the
    environment checker we also need to recover a typed block for each
    successful input. Here [raw] is already the block seen by the guard.
    The original [source] may contain casts, and its direct view must
    give [raw]. Only the chosen block needs typed obligations. Neither
    guard acceptance on PCUIC nor typing of the outer fixpoint is assumed. *)
Section BidirectionalGuards.
Import TemplateConversionFoundations.TemplateConversionContexts TemplateRecursiveWellformed.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {tgc : TemplateGuardChecker}.

Definition direct_kernel_reannotations : Prop :=
  forall (Σ : global_env_ext) ds (well : wf Σ)
    (inj : DeepTypeCtorInjStatement Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
    (cmp : DeclarativeComparisonInjectivity Σ),
    staged_declarations_translation Σ.1.(declarations) ds ->
    forall Γ co raw initial,
    map template_erased_definition initial = raw ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) initial ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context initial) Γ) initial ->
    template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds co
      (trans_local Γ) raw = true ->
    ∥ ∑ source : TemplateBasicAst.mfixpoint Ast.term, ∑ out : mfixpoint, ProofProduct
        (template_guard_view Σ ds source = raw /\ map template_erased_definition out = raw)
        (TemplateBidirectional.annotation_derivation well inj
           (comparison_neutral_injectivity cmp) norm cmp
           (TemplateBidirectional.ej_mfix Γ (fix_context out) source out) *
         All (on_def_type (lift_typing1 (typing Σ)) Γ) out *
         All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out *
         (if co return Type then unit else All (on_obligation (typing Σ) Γ) (guard_obligations Σ out))) ∥.

Lemma bidirectional_guard_blocks {compat : TemplateGuardCompatibility}
    (recover : direct_kernel_reannotations) (assumptions : direct_kernel_assumptions) :
    direct_kernel_blocks.
Proof.
  intros Σ ds well tr Γ co raw initial erased local types bodies accepted.
  destruct (kernel_injectivity assumptions Σ well) as [inj].
  destruct (kernel_normalization assumptions Σ well) as [norm].
  destruct (kernel_comparison assumptions Σ well) as [cmp].
  destruct (recover Σ ds well inj norm cmp tr Γ co raw initial erased local types bodies accepted)
    as [[source [out [[view same] [[[trace sigs] defs] obs]]]]].
  apply Bool.andb_true_iff in accepted as [guarded shape].
  rw -view in guarded.
  pose proof (gd := proj1 (template_guard_iff Σ ds co Γ source out well inj
    (comparison_neutral_injectivity cmp) norm cmp tr local trace) guarded).
  apply sq. exists out. split; [now rw erased|].
  intros n d sel. rw -same in shape. destruct co.
  - exact (type_CoFix Σ Γ out n d local gd sel (All_def_type_c_of sigs)
      (All_def_body_c_of defs) (direct_wf_cofixpoint_sound well inj norm tr sigs shape)).
  - exact (type_Fix Σ Γ out n d local gd sel (All_def_type_c_of sigs)
      (All_def_body_c_of defs) (direct_wf_fixpoint_sound well inj norm tr sigs defs shape) obs).
Qed.
End BidirectionalGuards.

Lemma certify_bidirectional_kernel_environment {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {compat : TemplateGuardCompatibility} :
    direct_kernel_reannotations -> sprop = use_sprop -> direct_kernel_assumptions ->
    direct_kernel_environment_certificate sprop.
Proof.
  intros recover flags assumptions.
  exact (certify_direct_blocks sprop (bidirectional_guard_blocks recover assumptions) flags assumptions).
Qed.

(** Existing correspondence and obligation proofs give a certificate by
    choosing the annotations produced by the two recursive passes. *)
Lemma certify_direct_kernel_environment {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {tgco : TemplateGuardCorrespondence} {tgob : TemplateGuardObligations} :
    sprop = use_sprop -> direct_kernel_assumptions -> direct_kernel_environment_certificate sprop.
Proof.
  intros flags assumptions. subst sprop. destruct cf as [sprop []]; [|].
  - eapply certify_direct_blocks; [|exact assumptions].
  intros Σ ds well tr. apply direct_recursive_guard_blocks.
  exact (direct_inductive_guard _ (template_guard_resources assumptions) Σ ds well tr).
Qed.
