From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** A complete environment-checking path using container-nested positivity.
    This module proves soundness of accepted partial executions; definedness
    of every execution is a separate termination obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateFenv TemplateDirectEnvCheck TemplateNestedInductiveCorrectness TemplateNestedInductiveCheck
 TemplateNestedInductiveTyping TemplateDirectKernelEnvironment TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck
 TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers
 TemplateDirectConversionModel TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Definition nested_kernel_environment sprop guard :=
 direct_global_environment sprop (direct_completed_guard guard) (nested_inductive sprop guard).

Section Correctness.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) (univs:ContextSet.t) (retro:Retroknowledge.t)
 (hunivs:on_global_univs univs).
Lemma nested_kernel_declaration_sound ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls)
 (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw checked
 (execution:direct_global_declaration use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard)
   univs retro (fenv_of decls) kn raw ↦ Some checked) :
 ∥ ∑ d,on_global_decls_data (lift_typing typing) univs retro ds kn d *
   (trans_global_decl kn d=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) ∥.
Proof using gcc resources hunivs.
Admitted. (* PROTO-ADMIT: S2.  As [direct_global_declaration_correct]: the inductive branch now requires [natlit_registered_shapeb]; needs the head's [natlit_decl_wellformed]. *)
Theorem nested_kernel_declarations_sound raws checked
 (execution:direct_global_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard)
   univs retro raws ↦ Some checked) :
 ∥ ∑ ds,on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ds retro) ∥.
Proof.
 induction raws as [|[kn raw] rest ih] in checked,execution |- *.
 - apply direct_global_declarations_nil in execution. injection execution as ->.
   apply sq. exists []; split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil].
 - apply direct_global_declarations_cons in execution.
   apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
   apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct(ih decls computed) as [[ds [[wfds translated] hretro]]].
   destruct(nested_kernel_declaration_sound ds decls wfds translated hretro kn raw head accepted) as [[d [[typed erased] hretro']]].
   apply sq. exists((kn,d)::ds). split; [split; [constructor;assumption|now apply trans_global_declarations_cons]|exact hretro'].
Qed.
End Correctness.
Theorem nested_kernel_environment_sound {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) raw checked
 (execution:nested_kernel_environment use_sprop guard raw ↦ Some checked) :
 ∥ ∑ Σ,(wf Σ * (trans_global_env Σ=Some checked)) * retroknowledge_wellformed_env Σ ∥.
Proof.
 unfold nested_kernel_environment,direct_global_environment in execution.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
 destruct(nested_kernel_declarations_sound guard resources raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge)
   univs raw.(Ast.Env.declarations) decls computed) as [[sources [[wfdecls translated] hretro]]].
 apply sq. exists(mk_global_env raw.(Ast.Env.universes) sources raw.(Ast.Env.retroknowledge)). split; [split|exact hretro].
 - exact(univs,wfdecls).
 - unfold trans_global_env. cbn[declarations universes retroknowledge]. now rw translated.
Qed.

From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment.
(** Public partial API. Running the checker does not require a kernel
    certificate or a proof that this input terminates. Correctness resources
    belong to the acceptance theorem, not to the executable interface.
    [None] is a completed refusal; absence of a result is not [None]. *)
Definition run_template_nested_kernel_environment {tgc:TemplateGuardChecker}
 sprop raw : partial (option Ast.Env.global_env) :=
 nested_kernel_environment sprop template_recursive_guard raw.

Theorem run_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro computed. destruct certificate as [cf gcc tgco tgob -> assumptions].
 destruct(nested_kernel_environment_sound template_recursive_guard (template_guard_resources assumptions) raw checked computed)
   as [[Σ [[wellformed translated] hretro]]].
 apply sq. exists cf,Σ. now split.
Qed.

(** Compatibility value API for callers that already have definedness of
    this particular run. This is not the entry point for arbitrary inputs;
    erasing its proof arguments does not discharge their logical obligations. *)
Definition check_template_nested_kernel_environment {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw (_:direct_kernel_environment_certificate sprop)
 (terminates:defined(nested_kernel_environment sprop template_recursive_guard raw)) : option Ast.Env.global_env :=
 value (run_template_nested_kernel_environment sprop raw) terminates.
Theorem check_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate terminates checked :
 check_template_nested_kernel_environment sprop raw certificate terminates=Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ terminates) accepted).
 exact(run_template_nested_kernel_environment_sound sprop raw certificate checked computed).
Qed.
