From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** A complete environment-checking path using container-nested positivity.
    This module proves soundness of accepted partial executions; definedness
    of every execution is a separate termination obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedInductiveCorrectness TemplateNestedInductiveCheck
 TemplateNestedInductiveTyping TemplateDirectKernelEnvironment TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck
 TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers
 TemplateDirectConversionModel TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk
 TemplateNestedPositivityLinks TemplateNestedPositivityTypedGeneric TemplateNestedPositivityRawSoundness.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICComparisonPositivity.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Definition nested_kernel_environment sprop guard positivity :=
 direct_global_environment sprop (direct_completed_guard guard) (nested_inductive sprop guard positivity).

Section Correctness.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard)
 positivity (psound:nested_positivity_sound positivity) (univs:ContextSet.t) (retro:Retroknowledge.t)
 (hunivs:on_global_univs univs).
Lemma nested_kernel_declaration_sound ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls)
 (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw checked
 (execution:direct_global_declaration use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard positivity)
   univs retro decls kn raw ↦ Some checked) :
 ∥ ∑ d,on_global_decls_data (lift_typing typing) univs retro ds kn d *
   (trans_global_decl kn d=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) ∥.
Proof.
 destruct raw as [rawc|rawm].
 - destruct (direct_kernel_constant_correct_with guard resources (nested_inductive use_sprop guard positivity) univs retro hunivs
     ds decls wfds translated hretro kn rawc) as [result [computed sound]].
   assert (same : result = Some checked).
   { eapply direct_hasdef_unique; [exact computed|exact execution]. }
   now subst result.
 - unfold direct_global_declaration in execution. try rw direct_declaration_universes_prepare in execution. fold (on_udecl_dec univs) in execution.
   destruct(direct_freshb kn decls) eqn:fresh.
   2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
   apply(direct_freshb_spec _ _ _ translated) in fresh.
   destruct(on_udecl_dec univs(raw_universes_decl (Ast.Env.InductiveDecl rawm))) as [udecl|bad].
   2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
   pose(Σ:=(mk_global_env univs ds retro,raw_universes_decl (Ast.Env.InductiveDecl rawm)):global_env_ext).
   assert(wfΣ:wf Σ) by exact(box hunivs,wfds).
   apply nested_direct_bind_some_inv in execution as [result [computed returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct(nested_inductive_sound guard resources positivity psound Σ decls wfΣ translated kn rawm result eq_refl
     (hretroW:=retroknowledge_wellformed_of_env Σ hretro) computed)
     as [[md [[typed erased] equal]]].
   apply sq. exists(InductiveDecl md). split; [split|].
   + refine {|kn_fresh:=fresh; on_udecl_udecl:=_; on_global_decl_d:=_|}.
     * cbn. rw equal. exact udecl.
     * cbn. rw equal. exact typed.
   + cbn. now rw erased.
   + apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro).
     intros tag cdecl _ e. discriminate e.
Qed.
Theorem nested_kernel_declarations_sound raws checked
 (execution:direct_global_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard positivity)
   univs retro raws ↦ Some checked) :
 ∥ ∑ ds,on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ds retro) ∥.
Proof.
 induction raws as [|[kn raw] rest ih] in checked,execution |- *.
 - destruct execution as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   apply sq. exists []; split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil].
 - cbn[direct_global_declarations] in execution.
   apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
   apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct(ih decls computed) as [[ds [[wfds translated] hretro]]].
   destruct(nested_kernel_declaration_sound ds decls wfds translated hretro kn raw head accepted) as [[d [[typed erased] hretro']]].
   apply sq. exists((kn,d)::ds). split; [split; [constructor;assumption|now apply trans_global_declarations_cons]|exact hretro'].
Qed.
End Correctness.
Theorem nested_kernel_environment_sound {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) positivity (psound:nested_positivity_sound positivity) raw checked
 (execution:nested_kernel_environment use_sprop guard positivity raw ↦ Some checked) :
 ∥ ∑ Σ,(wf Σ * (trans_global_env Σ=Some checked)) * retroknowledge_wellformed_env Σ ∥.
Proof.
 unfold nested_kernel_environment,direct_global_environment in execution.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
 destruct(nested_kernel_declarations_sound guard resources positivity psound raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge)
   univs raw.(Ast.Env.declarations) decls computed) as [[sources [[wfdecls translated] hretro]]].
 apply sq. exists(mk_global_env raw.(Ast.Env.universes) sources raw.(Ast.Env.retroknowledge)). split; [split|exact hretro].
 - exact(box univs,wfdecls).
 - unfold trans_global_env. cbn[declarations universes retroknowledge]. now rw translated.
Qed.

(** The generic core is retained for criterion-parametric proofs; public
    execution additionally enforces the nonuniform-parameter policy below. *)
Definition nested_kernel_environment_unfiltered sprop guard :=
 nested_kernel_environment sprop guard template_nested_positivity_check.
Theorem nested_kernel_environment_unfiltered_sound {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) raw checked
 (execution:nested_kernel_environment_unfiltered use_sprop guard raw ↦ Some checked) :
 ∥ ∑ Σ,(wf Σ * (trans_global_env Σ=Some checked)) * retroknowledge_wellformed_env Σ ∥.
Proof.
 exact (nested_kernel_environment_sound guard resources template_nested_positivity_check
   template_nested_positivity_sound raw checked execution).
Qed.

(** The older positivity relation is retained as a typing/proof component.
    Public acceptance additionally enforces generic nonuniform opening. The
    ordinary checker is a fast path, preserving every ordinary acceptance. *)
Definition nested_kernel_environment_checked sprop guard raw :=
 p_bind (direct_kernel_environment sprop guard raw) (fun ordinary =>
   match ordinary with
   | Some checked => p_ret (Some checked)
   | None => p_bind (nested_kernel_environment_unfiltered sprop guard raw) (fun nested =>
       match nested with
       | None => p_ret None
       | Some checked => p_bind (nested_typed_generic_environment checked)
           (fun accepted => p_ret (if accepted then Some checked else None))
       end)
   end).

Lemma nested_kernel_environment_acceptance sprop guard raw checked :
 nested_kernel_environment_checked sprop guard raw ↦ Some checked ->
 direct_kernel_environment sprop guard raw ↦ Some checked \/
 (nested_kernel_environment_unfiltered sprop guard raw ↦ Some checked /\
  nested_typed_generic_environment checked ↦ true).
Proof.
 intro execution. unfold nested_kernel_environment_checked in execution.
 apply nested_partial_bind_inv in execution as [[ordinary|] [direct remaining]].
 - destruct remaining as [domain equal]. specialize (equal domain). cbn in equal.
   injection equal as <-. now left.
 - apply nested_partial_bind_inv in remaining as [[nested|] [computed remaining]].
   + apply nested_partial_bind_inv in remaining as [accepted [generic returned]].
     destruct accepted; destruct returned as [domain equal]; specialize (equal domain); cbn in equal.
     * injection equal as <-. right; now split.
     * discriminate.
   + destruct remaining as [domain equal]. specialize (equal domain). discriminate equal.
Qed.
Lemma nested_kernel_environment_direct sprop guard raw checked :
 direct_kernel_environment sprop guard raw ↦ Some checked ->
 nested_kernel_environment_checked sprop guard raw ↦ Some checked.
Proof. intro computed. unfold nested_kernel_environment_checked. eapply hasdef_bind; [exact computed|apply hasdef_ret]. Qed.

(** Rejection by the generic pass cannot be bypassed after ordinary checking
    has refused the input. These are execution statements, not termination
    assumptions or a completeness claim for the older positivity criterion. *)
Lemma nested_kernel_environment_generic_rejects sprop guard raw checked
 (ordinary : direct_kernel_environment sprop guard raw ↦ None)
 (nested : nested_kernel_environment_unfiltered sprop guard raw ↦ Some checked)
 (generic : nested_typed_generic_environment checked ↦ false) :
 nested_kernel_environment_checked sprop guard raw ↦ None.
Proof.
 unfold nested_kernel_environment_checked. eapply hasdef_bind; [exact ordinary|].
 eapply hasdef_bind; [exact nested|]. eapply hasdef_bind; [exact generic|apply hasdef_ret].
Qed.
Lemma nested_kernel_environment_generic_accepts sprop guard raw checked
 (ordinary : direct_kernel_environment sprop guard raw ↦ None)
 (nested : nested_kernel_environment_unfiltered sprop guard raw ↦ Some checked)
 (generic : nested_typed_generic_environment checked ↦ true) :
 nested_kernel_environment_checked sprop guard raw ↦ Some checked.
Proof.
 unfold nested_kernel_environment_checked. eapply hasdef_bind; [exact ordinary|].
 eapply hasdef_bind; [exact nested|]. eapply hasdef_bind; [exact generic|apply hasdef_ret].
Qed.
Lemma nested_kernel_environment_generic_required sprop guard raw checked
 (ordinary : direct_kernel_environment sprop guard raw ↦ None)
 (accepted : nested_kernel_environment_checked sprop guard raw ↦ Some checked) :
 nested_typed_generic_environment checked ↦ true.
Proof.
 apply nested_kernel_environment_acceptance in accepted as [direct|[nested generic]].
 - pose proof (same := direct_hasdef_unique _ _ _ ordinary direct). discriminate same.
 - exact generic.
Qed.

Theorem nested_kernel_environment_checked_sound {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) raw checked
 (execution:nested_kernel_environment_checked use_sprop guard raw ↦ Some checked) :
 ∥ ∑ Σ,(wf Σ * (trans_global_env Σ=Some checked)) * retroknowledge_wellformed_env Σ ∥.
Proof.
 apply nested_kernel_environment_acceptance in execution as [ordinary|[nested generic]].
 - destruct (direct_kernel_environment_correct guard resources raw) as [result [computed sound]].
   pose proof (same := direct_hasdef_unique _ _ _ computed ordinary). subst result. exact sound.
 - exact (nested_kernel_environment_unfiltered_sound guard resources raw checked nested).
Qed.

From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment.
(** Public partial API. Running the checker does not require a kernel
    certificate or a proof that this input terminates. Correctness resources
    belong to the acceptance theorem, not to the executable interface.
    [None] is a completed refusal; absence of a result is not [None]. *)
Definition run_template_nested_kernel_environment {tgc:TemplateGuardChecker}
 sprop raw : partial (option Ast.Env.global_env) :=
 nested_kernel_environment_checked sprop template_recursive_guard raw.

Theorem run_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro computed. destruct certificate as [cf gcc tgco tgob -> assumptions].
 destruct(nested_kernel_environment_checked_sound template_recursive_guard (template_guard_resources assumptions)
   raw checked computed)
   as [[Σ [[wellformed translated] hretro]]].
 apply sq. exists cf,Σ. now split.
Qed.

(** Criterion-generic acceptance: see
    [check_template_kernel_environment_criterion_sound]. *)
Theorem run_template_nested_kernel_environment_criterion_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 {pc:PositivityCriterion} (accepts:forall cf,@accepts_production_positivity cf gc pc)
 sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,@wf pc cf gc Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro computed.
 destruct(run_template_nested_kernel_environment_sound sprop raw certificate checked computed) as [[cf [Σ [wfΣ translated]]]].
 apply sq. exists cf,Σ. split;[exact(wf_production_transfer(accepts cf) Σ wfΣ)|exact translated].
Qed.

(** Compatibility value API for callers that already have definedness of
    this particular run. This is not the entry point for arbitrary inputs;
    erasing its proof arguments does not discharge their logical obligations. *)
Definition check_template_nested_kernel_environment {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw (_:direct_kernel_environment_certificate sprop)
 (terminates:defined(nested_kernel_environment_checked sprop template_recursive_guard raw)) : option Ast.Env.global_env :=
 value (run_template_nested_kernel_environment sprop raw) terminates.
Theorem check_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate terminates checked :
 check_template_nested_kernel_environment sprop raw certificate terminates=Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ terminates) accepted).
 exact(run_template_nested_kernel_environment_sound sprop raw certificate checked computed).
Qed.
