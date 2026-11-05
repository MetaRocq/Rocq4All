(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedKernel *)

(** The production environment checker with container-nested positivity.
    Recorded-prefix uniform parameters are checked per inductive body,
    behind the same positivity link as nested positivity
    ([TemplateNestedUniformPositivity]); soundness concludes
    well-formedness for [uniform_comparison_positivity_criterion]. This
    module proves soundness of accepted partial executions; definedness of
    every execution is a separate termination obligation. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedInductive TemplateNestedPositivityLinks
  TemplateDirectKernelCore TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck
  TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck
  TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel TemplateStagedEnvironment
  TemplateEnvUniverses TemplateEnvWalk.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICUniformParameters PCUICGuardSpecification PCUICPrimitiveFree
 PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformityKernel
  TemplateDeclarationUniformity TemplateGuardSpecification TemplateDirectCheck
  TemplateDirectKernelCore TemplateNestedPositivityLinks.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateKernelView TemplateDirectInductiveCheck TemplateDirectEnvCheck TemplateDirectArityCheck TemplateStagedEnvironment TemplateEnvUniverses TemplateDirectKernelCompleteness TemplateDirectInductiveCompleteness TemplateDirectInductiveCorrectness TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel TemplateEnvWalk PCUICEqualityDec TemplateNestedInductive TemplateNestedPositivitySoundness TemplateNestedPositivityChecker TemplateDirectKernelEnvironment.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateVariance.
From Partial Require PFix.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
From MetaRocq.SafeChecker Require Import TemplateNestedUniformPositivity.
From MetaRocq.PCUIC Require Import PCUICUniformPositivity.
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


(** ** Uniform simulation

    An accepted run of the base check whose output passes the
    recorded-prefix uniform-parameter validation is also an accepted run of
    the uniform check, with the same output. The uniform check is applied to
    exactly the constructors the output block records, against the same
    prefix, constraints and staged signature. *)
From MetaRocq.SafeChecker Require Import TemplateUniformityPrimitives.
Import PCUICToTemplateVariance TemplateDirectInductiveCheck TemplateDirectCheck TemplateDirectEnvCheck TemplateStagedEnvironment
  TemplateDeclarationUniformity TemplateNestedUniformPositivity.

Section UniformSimulation.
Context (base:nested_positivity_check).

Lemma nested_finish_output_shape positivity ds env prepared kn signature rawmd i body raw datas out :
 nested_prepared_finish_constructor_checks positivity ds env prepared kn signature rawmd i body raw datas ↦ Some out ->
 out=direct_finished_body body raw datas.
Proof.
 unfold nested_prepared_finish_constructor_checks. intro execution.
 apply uniform_bind_observation in execution as [positive [_ rest]].
 unfold direct_prepared_finish_constructor_metadata in rest.
 destruct (_ && _ && _); apply uniform_return_observation in rest; [now injection rest|discriminate].
Qed.

Lemma nested_uniform_finish_simulation ds env prepared kn signature rawmd i body raw datas out
 (execution:nested_prepared_finish_constructor_checks base ds env prepared kn signature rawmd i body raw datas ↦ Some out)
 (accepted:declaration_uniform_signature_constructors (staged_completed_view ds) env kn signature i
   out.(Ast.Env.ind_ctors) ↦ true) :
 nested_prepared_finish_constructor_checks (nested_uniform_positivity_check base) ds env prepared kn signature rawmd i
   body raw datas ↦ Some out.
Proof.
 pose proof (nested_finish_output_shape _ _ _ _ _ _ _ _ _ _ _ _ execution) as shape. subst out.
 unfold nested_prepared_finish_constructor_checks in execution |- *.
 apply uniform_bind_observation in execution as [[|] [first rest]].
 2:{ unfold direct_prepared_finish_constructor_metadata in rest. cbn in rest.
     apply uniform_return_observation in rest. discriminate. }
 eapply hasdef_bind; [|exact rest].
 unfold nested_uniform_positivity_check. eapply hasdef_bind; [exact first|exact accepted].
Qed.

Lemma nested_body_output_shape positivity ds env levels prepared valid_sort guard kn signature rawmd i body raw out :
 nested_prepared_inductive_body positivity ds env levels prepared valid_sort guard kn signature rawmd i body raw ↦ Some out ->
 completed_inductive_signature out=body.
Proof.
 unfold nested_prepared_inductive_body. intro execution.
 apply nested_direct_bind_some_inv in execution as [datas [_ finish]].
 rw (nested_finish_output_shape _ _ _ _ _ _ _ _ _ _ _ _ finish). now destruct body.
Qed.

Lemma nested_uniform_body_simulation ds env levels prepared valid_sort guard kn signature rawmd i body raw out
 (execution:nested_prepared_inductive_body base ds env levels prepared valid_sort guard kn signature rawmd i body raw ↦ Some out)
 (accepted:declaration_uniform_signature_constructors (staged_completed_view ds) env kn signature i
   out.(Ast.Env.ind_ctors) ↦ true) :
 nested_prepared_inductive_body (nested_uniform_positivity_check base) ds env levels prepared valid_sort guard kn
   signature rawmd i body raw ↦ Some out.
Proof.
 unfold nested_prepared_inductive_body in execution |- *.
 apply nested_direct_bind_some_inv in execution as [datas [typed finish]].
 eapply direct_bind_some; [exact typed|].
 exact (nested_uniform_finish_simulation _ _ _ _ _ _ _ _ _ _ _ finish accepted).
Qed.

Lemma nested_bodies_output_shape positivity ds env levels prepared valid_sort guard kn signature rawmd i bodies raws outs :
 nested_prepared_inductive_bodies positivity ds env levels prepared valid_sort guard kn signature rawmd i bodies raws ↦ Some outs ->
 map completed_inductive_signature outs=bodies.
Proof.
 induction bodies as [|body bodies ih] in i, raws, outs |- *; destruct raws as [|raw raws];
   cbn [nested_prepared_inductive_bodies]; intro execution;
   try (apply uniform_return_observation in execution; injection execution as <-; reflexivity);
   try (apply uniform_return_observation in execution; discriminate).
 apply nested_direct_bind_some_inv in execution as [out [head tail]].
 apply nested_direct_bind_some_inv in tail as [rest [tail returned]].
 apply uniform_return_observation in returned. injection returned as <-.
 cbn. rw (nested_body_output_shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ head) (ih _ _ _ tail). reflexivity.
Qed.

Lemma nested_uniform_bodies_simulation ds env levels prepared valid_sort guard kn signature rawmd i bodies raws outs
 (execution:nested_prepared_inductive_bodies base ds env levels prepared valid_sort guard kn signature rawmd i bodies raws ↦ Some outs)
 (accepted:forall j out,nth_error outs j=Some out ->
   declaration_uniform_signature_constructors (staged_completed_view ds) env kn signature (i+j)
     out.(Ast.Env.ind_ctors) ↦ true) :
 nested_prepared_inductive_bodies (nested_uniform_positivity_check base) ds env levels prepared valid_sort guard kn
   signature rawmd i bodies raws ↦ Some outs.
Proof.
 induction bodies as [|body bodies ih] in i, raws, outs, execution, accepted |- *; destruct raws as [|raw raws];
   cbn [nested_prepared_inductive_bodies] in execution |- *; try exact execution.
 apply nested_direct_bind_some_inv in execution as [out [head tail]].
 apply nested_direct_bind_some_inv in tail as [rest [tail returned]].
 apply uniform_return_observation in returned. injection returned as <-.
 eapply direct_bind_some.
 { apply (nested_uniform_body_simulation _ _ _ _ _ _ _ _ _ _ _ _ _ head).
   pose proof (accepted 0 out eq_refl) as first. now rw Nat.add_0_r in first. }
 eapply direct_bind_some; [|apply hasdef_ret].
 apply (ih (S i) raws rest tail). intros j member found.
 pose proof (accepted (S j) member found) as next. rw Nat.add_succ_r in next. exact next.
Qed.

Lemma completed_finished_block signature bodies
 (shape:map completed_inductive_signature bodies=signature.(signature_bodies)) :
 completed_mutual_signature (direct_finished_block signature bodies)=signature.
Proof. destruct signature. cbn in *. unfold completed_mutual_signature. cbn. now rw shape. Qed.

Lemma declaration_uniform_constructors_signature_accept declarations environment kn md i constructors :
 declaration_uniform_constructors declarations environment kn md i constructors ↦ true ->
 declaration_uniform_signature_constructors declarations environment kn (completed_mutual_signature md) i
   constructors ↦ true.
Proof.
 intro execution. apply declaration_uniform_signature_constructors_accept. intros cd present.
 rw -declaration_uniform_constructor_signature.
 exact (declaration_uniform_constructors_observations _ _ _ _ _ _ execution cd present).
Qed.

Lemma nested_uniform_inductive_simulation sprop guard (env:Ast.Env.global_env_ext) kn raw out
 (fresh:direct_freshb kn env.1.(Ast.Env.declarations)=true)
 (execution:nested_inductive sprop guard base env kn raw ↦ Some out)
 (accepted:declaration_uniform_block env.1.(Ast.Env.declarations)
   {| nested_global_constraints:=env.1.(Ast.Env.universes).2;
      nested_retroknowledge:=env.1.(Ast.Env.retroknowledge) |} kn out ↦ true) :
 nested_inductive sprop guard (nested_uniform_positivity_check base) env kn raw ↦ Some out.
Proof.
 unfold nested_inductive in execution |- *. cbv zeta in execution |- *.
 apply nested_direct_bind_some_inv in execution as [signature [arity rest]].
 apply nested_direct_bind_some_inv in rest as [bodies [checked final]].
 destruct (template_variance_okb (direct_finished_block signature bodies)) eqn:variance;
   apply uniform_return_observation in final; [|discriminate]. injection final as <-.
 pose proof (nested_bodies_output_shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked) as shape.
 eapply direct_bind_some; [exact arity|].
 eapply (direct_bind_some _ _ bodies); [apply (nested_uniform_bodies_simulation _ _ _ _ _ _ _ _ _ _ _ _ _ checked)|cbv beta; rw variance; apply hasdef_ret].
 intros j out member. rw (nested_staged_completed_prefix _ kn signature fresh).
 unfold declaration_uniform_block in accepted. cbn [Ast.Env.ind_npars_rec Ast.Env.ind_npars direct_finished_block] in accepted.
 destruct (Nat.leb _ _); [|apply uniform_return_observation in accepted; discriminate].
 pose proof (declaration_uniform_bodies_observed _ _ _ _ _ _ accepted j out member) as constructors.
 apply declaration_uniform_constructors_signature_accept in constructors.
 rw (completed_finished_block signature bodies shape) in constructors. exact constructors.
Qed.

Lemma nested_uniform_declaration_simulation sprop guard iguard univs retro decls kn raw out
 (execution:direct_global_declaration sprop guard (nested_inductive sprop iguard base) univs retro decls kn raw ↦ Some out)
 (accepted:match out with
   | Ast.Env.InductiveDecl md =>
     declaration_uniform_block decls {| nested_global_constraints:=univs.2; nested_retroknowledge:=retro |} kn md ↦ true
   | Ast.Env.ConstantDecl _ => True end) :
 direct_global_declaration sprop guard (nested_inductive sprop iguard (nested_uniform_positivity_check base))
   univs retro decls kn raw ↦ Some out.
Proof.
 unfold direct_global_declaration in execution |- *. cbv zeta in execution |- *.
 revert execution. destruct (direct_freshb kn decls) eqn:fresh;
   [|intros [domain impossible]; discriminate (impossible domain)].
 match goal with |- context[if ?test then _ else _] => destruct test end;
   [|intros [domain impossible]; discriminate (impossible domain)].
 destruct raw as [rawc|rawm]; [exact id|]. intro execution.
 apply nested_direct_bind_some_inv in execution as [checked [computed returned]].
 apply uniform_return_observation in returned. injection returned as <-.
 eapply direct_bind_some; [|apply hasdef_ret].
 exact (nested_uniform_inductive_simulation _ _ (direct_prefix univs retro decls, raw_universes_decl (Ast.Env.InductiveDecl rawm)) _ _ _ fresh computed accepted).
Qed.

Lemma nested_uniform_declarations_simulation sprop guard iguard univs retro raws outs
 (execution:direct_global_declarations sprop guard (nested_inductive sprop iguard base) univs retro raws ↦ Some outs)
 (accepted:declaration_uniform_environment_observations
   {| nested_global_constraints:=univs.2; nested_retroknowledge:=retro |} outs) :
 direct_global_declarations sprop guard (nested_inductive sprop iguard (nested_uniform_positivity_check base))
   univs retro raws ↦ Some outs.
Proof.
 induction raws as [|[kn raw] rest ih] in outs, execution, accepted |- *; [exact execution|].
 cbn [direct_global_declarations] in execution |- *.
 apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
 apply nested_direct_bind_some_inv in remaining as [head [declared returned]].
 apply uniform_return_observation in returned. injection returned as <-.
 destruct accepted as [prefix current].
 eapply direct_bind_some; [exact (ih decls computed prefix)|].
 eapply direct_bind_some; [|apply hasdef_ret].
 apply (nested_uniform_declaration_simulation _ _ _ _ _ _ _ _ _ declared).
 destruct head; exact current.
Qed.

Theorem nested_uniform_environment_simulation sprop guard raw checked
 (execution:nested_kernel_environment sprop guard base raw ↦ Some checked)
 (validated:validate_declaration_uniformity checked ↦ Some checked) :
 nested_kernel_environment sprop guard (nested_uniform_positivity_check base) raw ↦ Some checked.
Proof.
 unfold nested_kernel_environment, direct_global_environment in execution |- *.
 revert execution. destruct (on_global_univs_dec _);
   [|intros [domain impossible]; discriminate (impossible domain)]. intro execution.
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 apply uniform_return_observation in returned. injection returned as <-.
 eapply direct_bind_some; [|apply hasdef_ret].
 apply (nested_uniform_declarations_simulation _ _ _ _ _ _ _ computed).
 unfold validate_declaration_uniformity in validated.
 apply uniform_bind_observation in validated as [[|] [accepted returned]];
   [|apply uniform_return_observation in returned; discriminate].
 exact (declaration_uniform_environment_observed _ _ accepted).
Qed.
End UniformSimulation.

(** ** Public partial API

    The production kernel checks nested positivity and recorded-prefix
    uniform parameters in one per-body positivity link
    ([template_uniform_positivity_check]). Running the checker does not
    require a kernel certificate or a proof that this input terminates.
    [None] is a completed refusal; absence of a result is not [None]. *)
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelCore.
(** The Template guard specifications do not read the positivity criterion. *)
Definition uniform_guard_coincide {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}{tgc:TemplateGuardChecker}
 (tgco:@TemplateGuardCoincide cf gc pcuic_positivity_criterion _ tgc) :
 @TemplateGuardCoincide cf gc (uniform_comparison_positivity_criterion (cumulSpec0 typing))
   uniform_comparison_positivity_stable tgc.
Proof.
 destruct tgco as [[fixes] [cofixes]]. constructor; constructor; [exact fixes|exact cofixes].
Defined.
Definition uniform_guard_obligations {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}{tgc:TemplateGuardChecker}
 (tgob:@TemplateGuardObligations cf gc pcuic_positivity_criterion _ tgc) :
 @TemplateGuardObligations cf gc (uniform_comparison_positivity_criterion (cumulSpec0 typing))
   uniform_comparison_positivity_stable tgc.
Proof. destruct tgob as [obligations]. constructor. exact obligations. Defined.

Definition run_template_nested_kernel_environment {tgc:TemplateGuardChecker}
 sprop raw : partial (option Ast.Env.global_env) :=
 nested_kernel_environment sprop template_recursive_guard template_uniform_positivity_check raw.

Theorem run_template_nested_kernel_environment_uniform_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥∑ (cf:checker_flags)Σ,
 @wf (uniform_comparison_positivity_criterion(cumulSpec0 typing)) cf gc Σ *
 (trans_global_env Σ=Some checked)∥.
Proof.
 intro computed. destruct certificate as [cf gcc tgco tgob -> assumptions].
 destruct(nested_kernel_environment_sound (pc:=uniform_comparison_positivity_criterion (cumulSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) template_recursive_guard
   (template_guard_resources (pc:=uniform_comparison_positivity_criterion (cumulSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_coincide tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
   template_uniform_positivity_check template_uniform_positivity_sound raw checked computed)
   as [[Σ [[wellformed translated] hretro]]].
 apply sq. exists cf,Σ. now split.
Qed.

Theorem run_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro computed.
 destruct(run_template_nested_kernel_environment_uniform_sound sprop raw certificate checked computed)
   as [[cf [Σ [wellformed translated]]]].
 apply sq. exists cf,Σ. split; [exact (wf_uniform_production _ wellformed)|exact translated].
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
 (terminates:defined(run_template_nested_kernel_environment sprop raw)) : option Ast.Env.global_env :=
 value (run_template_nested_kernel_environment sprop raw) terminates.
Theorem check_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate terminates checked :
 check_template_nested_kernel_environment sprop raw certificate terminates=Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ terminates) accepted).
 exact(run_template_nested_kernel_environment_sound sprop raw certificate checked computed).
Qed.

(** Acceptance of the production kernel, through its base check. *)
Theorem run_template_nested_kernel_environment_acceptance {tgc:TemplateGuardChecker} sprop raw checked:
 nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw ↦ Some checked ->
 validate_declaration_uniformity checked ↦ Some checked ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof. exact (nested_uniform_environment_simulation _ sprop _ raw checked). Qed.

(** * TemplateNestedKernelView *)

(** Successful nested checks have the same syntactic view as ordinary checks.
    Only the acceptance predicate for positivity changes. No termination
    hypothesis is needed to invert an accepted partial execution. *)
Import utils.
Import config BasicAst Universes.
Import TemplateKernelView TemplateNestedPositivityLinks TemplateDirectInductiveCheck TemplateDirectEnvCheck TemplateDirectArityCheck TemplateDirectCheck TemplateStagedEnvironment TemplateGuardSpecification TemplateEnvUniverses.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICToTemplateVariance.
Import TemplateDeclarationUniformity.
Set Default Goal Selector "!".

Lemma nested_kernel_inductive_bodies_inv positivity ds prefix levels constraints valid_sort guard kn signature rawmd i
    bodies raws checked :
  nested_inductive_bodies positivity ds prefix levels constraints valid_sort guard kn signature rawmd i bodies raws ↦ Some checked ->
  checked = kernel_bodies_view ds (direct_instanceb levels constraints) kn
    #|signature.(signature_bodies)| #|signature.(signature_params)|
    (Instance.of_level_instance (abstract_instance signature.(signature_universes))) bodies raws.
Proof.
  induction bodies as [|body bodies ih] in i, raws, checked |- *; destruct raws as [|raw raws];
    cbn [nested_inductive_bodies kernel_bodies_view]; intros h;
    try kernel_none.
  - apply kernel_ret_inv in h. now injection h as <-.
  - apply kernel_direct_bind_inv in h as [one [hone h]].
    apply kernel_direct_bind_inv in h as [rest [hrest h]].
    apply kernel_ret_inv in h. injection h as <-. f_equal; [|exact (ih _ _ _ hrest)].
    unfold nested_inductive_body in hone.
    apply kernel_direct_bind_inv in hone as [datas [hdatas hone]].
    unfold nested_finish_constructor_checks in hone.
    apply kernel_bind_inv in hone as [positive [_ hone]].
    unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in hone.
    destruct (_ && _ && _); [|kernel_none].
    apply kernel_ret_inv in hone. injection hone as <-.
    unfold direct_finished_body, kernel_body_view. f_equal.
    exact (kernel_staged_constructors_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdatas).
Qed.

Lemma nested_kernel_inductive_inv sprop guard positivity (env : Ast.Env.global_env_ext) kn raw checked :
  nested_inductive sprop guard positivity env kn raw ↦ Some checked ->
  checked = kernel_inductive_view env.1.(Ast.Env.universes) env.1.(Ast.Env.declarations) kn raw /\
  kernel_decl_ok (Ast.Env.InductiveDecl raw).
Proof.
  unfold nested_inductive. cbv zeta.
  unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. intros h.
  apply kernel_direct_bind_inv in h as [signature [hsignature h]].
  apply kernel_arities_inv in hsignature as [-> hok].
  apply kernel_direct_bind_inv in h as [bodies [hbodies h]].
  rw nested_prepared_inductive_bodies_prepare in hbodies.
  destruct (template_variance_okb _); [|kernel_none].
  apply kernel_ret_inv in h. injection h as <-.
  apply (nested_kernel_inductive_bodies_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _) in hbodies as ->. split; [reflexivity|exact hok].
Qed.

Lemma nested_kernel_global_declaration_inv sprop guard iguard positivity univs retro decls kn raw d :
  direct_global_declaration sprop guard (nested_inductive sprop iguard positivity) univs retro decls kn raw ↦ Some d ->
  d = kernel_decl_view univs retro decls kn raw /\ kernel_decl_ok raw.
Proof.
  unfold direct_global_declaration. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs). intros h.
  destruct (direct_freshb _ _); [|kernel_none].
  destruct (on_udecl_dec _ _); [|kernel_none].
  destruct raw as [c|m].
  - cbn [kernel_decl_view]. destruct (direct_registered_tags retro kn).
    + apply kernel_direct_bind_inv in h as [? [_ h]].
      apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|exact I].
    + destruct forallb; [|kernel_none].
      apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|exact I].
  - apply kernel_direct_bind_inv in h as [checked [hchecked h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply nested_kernel_inductive_inv in hchecked as [-> hok]. split; [reflexivity|exact hok].
Qed.

Lemma nested_kernel_global_declarations_inv sprop guard iguard positivity univs retro raws ds :
  direct_global_declarations sprop guard (nested_inductive sprop iguard positivity) univs retro raws ↦ Some ds ->
  ds = kernel_decls_view univs retro raws /\ Forall (fun kd => kernel_decl_ok kd.2) raws.
Proof.
  induction raws as [|[kn raw] rest ih] in ds |- *; cbn [direct_global_declarations kernel_decls_view].
  - intros h. apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|constructor].
  - intros h. apply kernel_direct_bind_inv in h as [decls [hdecls h]].
    apply ih in hdecls as [-> hok].
    apply kernel_direct_bind_inv in h as [d [hd h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply nested_kernel_global_declaration_inv in hd as [-> hd]. split; [reflexivity|now constructor].
Qed.

Lemma nested_kernel_environment_inv sprop guard positivity raw Σt :
  nested_kernel_environment sprop guard positivity raw ↦ Some Σt -> Σt = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
  unfold nested_kernel_environment, direct_global_environment. intros h.
  destruct (on_global_univs_dec _); [|kernel_none].
  apply kernel_direct_bind_inv in h as [ds [hds h]].
  apply kernel_ret_inv in h. injection h as <-.
  apply nested_kernel_global_declarations_inv in hds as [-> hok]. split; [reflexivity|exact hok].
Qed.


Theorem run_template_nested_kernel_environment_view {tgc : TemplateGuardChecker}
    sprop raw checked :
  run_template_nested_kernel_environment sprop raw ↦ Some checked ->
  checked = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
 intro computed. exact (nested_kernel_environment_inv _ _ _ _ _ computed).
Qed.

(** * TemplateNestedKernelExecution *)

(** Completed checking of a well-formed nested environment returns its exact
    erasure. The public API also requires successful recorded-prefix validation.
    The core completeness result is retained separately. Definedness is supplied separately; all typing/normalization and guard
    resources are the existing kernel contract. *)
Import PCUICPrimitiveFree.
Import TemplateDirectKernelCompleteness.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICToTemplate.
Import TemplateGuardSpecification TemplateDirectKernelCore TemplateDirectInductiveCompleteness TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck TemplateDirectEnvCheck TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk PCUICEqualityDec.
Import Util Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateNestedInductive TemplateNestedPositivityLinks TemplateNestedPositivitySoundness TemplateNestedPositivityChecker.
Import PCUICCumulativitySpec.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.

(** Completeness of a positivity check is relative to a condition on the
    inductive blocks, checked at their own prefix ([nested_env_condition]).
    For the production check the condition is fixpoint-freedom with
    decreasing openings ([nested_env_fixfree]). *)
Definition nested_decl_condition {cf : checker_flags} (condition : nested_positivity_condition) univs retro ds kn d : Type :=
  match d with
  | InductiveDecl md =>
      match trans_global_decls ds with
      | Some decls => nested_block_condition condition
          (mk_global_env univs ds retro, universes_decl_of_decl (InductiveDecl md)) kn md
          (nested_checked_declarations decls kn md)
      | None => unit
      end
  | ConstantDecl _ => unit
  end.
Fixpoint nested_decls_condition {cf : checker_flags} condition univs retro (ds : global_declarations) : Type :=
  match ds with
  | [] => unit
  | (kn, d) :: ds => nested_decl_condition condition univs retro ds kn d * nested_decls_condition condition univs retro ds
  end.
Definition nested_env_condition {cf : checker_flags} condition (Σ : global_env) : Type :=
  nested_decls_condition condition Σ.(universes) Σ.(retroknowledge) Σ.(declarations).
Definition nested_env_fixfree {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env) : Type :=
  nested_env_condition nested_fixfree_condition Σ.

(** The recorded-prefix validation of a checked environment discharges the
    uniform part of the completeness condition of the production check. *)
Import TemplateNestedUniformPositivity.

Lemma nested_All_In_pair {A} {P:A->Type} {Q:A->Prop} l :
 All P l -> (forall x,In x l -> Q x) -> All (fun x=>(P x*Q x)%type) l.
Proof.
 induction 1 as [|x l head tail ih]; intro each; constructor.
 - split; [exact head|exact (each x (or_introl eq_refl))].
 - exact (ih (fun y present=>each y (or_intror present))).
Qed.

Lemma nested_validated_decls_condition {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 univs retro ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls)
 (observed:declaration_uniform_environment_observations
   {| nested_global_constraints:=univs.2; nested_retroknowledge:=retro |} decls)
 (fixfree:nested_decls_condition nested_fixfree_condition univs retro ds) :
 nested_decls_condition (nested_uniform_condition nested_fixfree_condition) univs retro ds.
Proof.
 induction ds as [|[kn d] ds ih] in decls, wfds, translated, observed, fixfree |- *; [exact tt|].
 inversion wfds as [|? ? ? wftail data]; subst.
 unfold trans_global_decls in translated. cbn [map map_option_out fst snd] in translated.
 destruct (trans_global_decl kn d) as [rd|] eqn:head; [|discriminate].
 fold (trans_global_decls ds) in translated.
 destruct (trans_global_decls ds) as [tail|] eqn:rest; [|discriminate].
 injection translated as <-. destruct observed as [prefix current].
 destruct fixfree as [free frees]. split; [|exact (ih tail wftail eq_refl prefix frees)].
 destruct d as [c|md]; [exact tt|]. cbn [nested_decl_condition] in free |- *. rw rest in free |- *.
 cbn in head. destruct (trans_minductive_body kn md) as [rawmd|] eqn:erased; [|discriminate].
 injection head as <-.
 assert (fresh:direct_freshb kn tail=true) by (apply (proj2 (direct_freshb_spec _ _ _ rest)); destruct data; assumption).
 intros i body member. apply nested_All_In_pair; [exact (free i body member)|]. intros cd present.
 unfold nested_checked_declarations. rw (nested_staged_completed_prefix _ kn _ fresh).
 unfold declaration_uniform_block in current.
 destruct (Nat.leb _ _); [|apply uniform_return_observation in current; discriminate].
 destruct (All2_nth_error_Some _ _ (declaration_uniform_translated_bodies kn md rawmd erased) member)
   as [rawbody [rawmember encoded]].
 pose proof (declaration_uniform_bodies_observed _ _ _ _ _ _ current i rawbody rawmember) as constructors.
 rw (declaration_uniform_translated_constructors _ _ _ _ _ _ encoded) in constructors.
 pose proof (declaration_uniform_constructors_observations _ _ _ _ _ _ constructors _ (in_map _ _ _ present)) as accepted.
 rw declaration_uniform_constructor_signature (completed_mutual_signature_trans kn md rawmd erased) in accepted.
 exact accepted.
Qed.

Lemma nested_validated_uniform_condition {cf:checker_flags}{gc:GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
 Σ raw (valid:wf Σ) (erased:trans_global_env Σ=Some raw) (fixfree:nested_env_fixfree Σ)
 (uniform:validate_declaration_uniformity raw ↦ Some raw) :
 nested_env_condition (nested_uniform_condition nested_fixfree_condition) Σ.
Proof.
 destruct Σ as [univs ds retro].
 change(option_map(fun decls=>{|Ast.Env.universes:=univs;Ast.Env.declarations:=decls;Ast.Env.retroknowledge:=retro|})
   (trans_global_decls ds)=Some raw)in erased.
 destruct(trans_global_decls ds)as[decls|]eqn:translated;[|discriminate]. cbn in erased. injection erased as <-.
 assert (observed:declaration_uniform_environment_observations
   {| nested_global_constraints:=univs.2; nested_retroknowledge:=retro |} decls).
 { unfold validate_declaration_uniformity in uniform.
   apply uniform_bind_observation in uniform as [[|] [accepted returned]];
     [|apply uniform_return_observation in returned; discriminate].
   exact (declaration_uniform_environment_observed _ _ accepted). }
 exact (nested_validated_decls_condition univs retro ds decls valid.2 translated observed fixfree).
Qed.

Section Complete.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  positivity condition (pcomplete : nested_positivity_complete positivity condition)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma nested_kernel_declaration_execution_complete ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (fixfree : nested_decl_condition condition univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (hinv : forall tag cdecl, direct_primitive_constant retro tag = Some kn -> d = ConstantDecl cdecl ->
      primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hprefix : retroknowledge_wellformed_env (mk_global_env univs ds retro)) :
  forall result,direct_global_declaration use_sprop(direct_completed_guard guard)(nested_inductive use_sprop guard positivity)
    univs retro decls kn raw ↦ result -> result=Some raw.
Proof.
 intros result execution.
  destruct d as [cd|md].
  - pose proof (computed := direct_kernel_declaration_complete guard resources complete univs retro hunivs
      ds decls wfds translated kn (ConstantDecl cd) raw valid tt erased hinv hprefix).
    cbn in erased. injection erased as <-.
    eapply direct_hasdef_unique; [exact execution|exact computed].
  - rename md into d.
  destruct valid as [fresh own universesValid valid].
  assert (freshb : direct_freshb kn decls = true) by (now apply (direct_freshb_spec _ _ _ translated)).
  assert (universes : raw_universes_decl raw = universes_decl_of_decl (InductiveDecl d)).
  { cbn in erased.
    destruct (trans_minductive_body kn d) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. exact (f_equal signature_universes (completed_mutual_signature_trans _ _ _ body)). }
  unfold direct_global_declaration in execution. try rw direct_declaration_universes_prepare in execution. fold (on_udecl_dec univs) in execution. rw freshb in execution.
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [udecl|bad].
  2: { exfalso. apply bad. now rw universes. }
  pose (Σ := (mk_global_env univs ds retro, universes_decl_of_decl (InductiveDecl d)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  cbn in erased. destruct (trans_minductive_body kn d) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. cbn[raw_universes_decl]in execution.
    unfold direct_bind in execution. apply nested_partial_bind_inv in execution as[value[checked returned]].
    assert(value=Some rawmd).
    { eapply(nested_inductive_execution_complete guard resources complete positivity condition pcomplete (hretroW := retroknowledge_wellformed_of_env Σ hprefix) Σ decls wfΣ translated
        kn d rawmd value eq_refl fresh universesValid valid (ltac:(cbn in fixfree; rw translated in fixfree; exact fixfree)) body). exact checked. }
    subst value. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.

Theorem nested_kernel_declarations_execution_complete ds raws
 (valid:on_global_decls(lift_typing typing)univs retro ds)
 (erased:trans_global_decls ds=Some raws)
 (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
   d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
 (fixfree:nested_decls_condition condition univs retro ds):
 forall result,direct_global_declarations use_sprop(direct_completed_guard guard)(nested_inductive use_sprop guard positivity)
  univs retro raws ↦ result->result=Some raws.
Proof.
 induction valid as[|ds kn d formed ih valid]in raws,erased,hretro,fixfree|-*;intros result execution.
 - cbn in erased. injection erased as <-. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact execution].
 - destruct fixfree as [here there].
   change(match option_map(fun d=>(kn,d))(trans_global_decl kn d),trans_global_decls ds with
     Some kd,Some ds=>Some(kd::ds)|_,_=>None end=Some raws)in erased.
   destruct(trans_global_decl kn d)as[raw|]eqn:decl,(trans_global_decls ds)as[rest|]eqn:tail;try discriminate.
   injection erased as <-. cbn[direct_global_declarations]in execution. unfold direct_bind at 1 in execution.
   apply nested_partial_bind_inv in execution as[prefix[checked_tail remaining]].
   assert(prefix=Some rest)by(exact(ih rest eq_refl (fun kn' d' hin => hretro kn' d' (or_intror hin)) there prefix checked_tail)). subst prefix.
   cbn in remaining. unfold direct_bind in remaining.
   apply nested_partial_bind_inv in remaining as[head[checked_head returned]].
   assert(head=Some raw).
   { eapply nested_kernel_declaration_execution_complete; try eassumption.
     - exact (hretro kn d (or_introl eq_refl)).
     - exact (retroknowledge_wellformed_env_of_decls _ _ _ (fun kn' d' hin => hretro kn' d' (or_intror hin))). }
   subst head.
   symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.
End Complete.

Theorem nested_kernel_environment_execution_complete
 {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}guard
 (resources:direct_inductive_resources guard)(complete:direct_inductive_guard_complete guard)
 positivity condition (pcomplete:nested_positivity_complete positivity condition)
 Σ raw result(valid:wf Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ)
 (fixfree:nested_env_condition condition Σ):
 nested_kernel_environment use_sprop guard positivity raw ↦ result->result=Some raw.
Proof.
 intro execution. pose proof (hdecls := retroknowledge_wellformed_decls Σ hretro). destruct Σ as[univs ds retro].
 change(option_map(fun decls=>{|Ast.Env.universes:=univs;Ast.Env.declarations:=decls;Ast.Env.retroknowledge:=retro|})
   (trans_global_decls ds)=Some raw)in erased.
 destruct(trans_global_decls ds)as[decls|]eqn:translated;[|discriminate]. cbn in erased. injection erased as <-.
 unfold nested_kernel_environment,direct_global_environment in execution. cbn in execution.
 destruct(on_global_univs_dec univs)as[universes|bad];[|exact(False_rect _(bad (unbox valid.1)))].
 unfold direct_bind in execution. apply nested_partial_bind_inv in execution as[checked[computed returned]].
 assert(checked=Some decls).
 { exact(nested_kernel_declarations_execution_complete guard resources complete positivity condition pcomplete univs retro (unbox valid.1)
     ds decls valid.2 translated hdecls fixfree checked computed). }
 subst checked. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.



Import TemplateDeclarationUniformity.

Theorem check_template_nested_kernel_environment_complete
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 Σ raw(valid:wf Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ)
 (fixfree:nested_env_fixfree Σ)(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(run_template_nested_kernel_environment use_sprop raw))
 (uniform:validate_declaration_uniformity raw ↦ Some raw):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw.
Proof.
 eapply(nested_kernel_environment_execution_complete template_recursive_guard(template_guard_resources assumptions)
  (fun Σ ds valid translated=>sq(template_guard_complete Σ ds translated valid))
  template_uniform_positivity_check (nested_uniform_condition nested_fixfree_condition)
  (nested_uniform_positivity_complete _ _ template_nested_positivity_complete) Σ raw _ valid erased hretro
  (nested_validated_uniform_condition Σ raw valid erased fixfree uniform)).
 exact(proj2(hasdef_equiv _ _ terminates)eq_refl).
Qed.

Theorem check_template_nested_kernel_environment_correct
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 raw(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(run_template_nested_kernel_environment use_sprop raw)):
 (check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw ->
  ∥ ∑ Σ,(wf Σ*(trans_global_env Σ=Some raw))*retroknowledge_wellformed_env Σ ∥) /\
 (∥ ∑ Σ,(wf Σ*(trans_global_env Σ=Some raw))*retroknowledge_wellformed_env Σ*nested_env_fixfree Σ*
     (validate_declaration_uniformity raw ↦ Some raw) ∥ ->
  check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw).
Proof.
 split.
 - intro accepted. pose proof(proj2(hasdef_equiv _ _ _)accepted)as computed.
   destruct(nested_kernel_environment_sound (pc:=uniform_comparison_positivity_criterion (cumulSpec0 typing))
     (pst:=uniform_comparison_positivity_stable) template_recursive_guard
     (template_guard_resources (pc:=uniform_comparison_positivity_criterion (cumulSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_coincide tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
     template_uniform_positivity_check template_uniform_positivity_sound raw raw computed)
     as [[Σ [[wellformed translated] hretro]]].
   apply sq. exists Σ. split; [split; [exact (wf_uniform_production _ wellformed)|exact translated]|exact hretro].
 - intros[[Σ[[[[valid erased] hretro] fixfree] uniform]]].
   exact(check_template_nested_kernel_environment_complete assumptions Σ raw valid erased hretro fixfree certificate terminates uniform).
Qed.

Theorem check_template_nested_kernel_environment_rejects
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 raw(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(run_template_nested_kernel_environment use_sprop raw)):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=None ->
 ~∥ ∑ Σ,(wf Σ*(trans_global_env Σ=Some raw))*retroknowledge_wellformed_env Σ*nested_env_fixfree Σ*
     (validate_declaration_uniformity raw ↦ Some raw) ∥.
Proof.
 intros rejected wellformed.
 pose proof(proj2(check_template_nested_kernel_environment_correct assumptions raw certificate terminates)wellformed)as accepted.
 congruence.
Qed.

(** * TemplateNestedKernelRefinement *)

(** The nested environment path preserves every successful ordinary execution,
    including its exact checked output. *)
Import PCUICPrimitiveFree.
Import TemplateNestedPositivityLinks.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
Import PCUICToTemplate.
Import TemplateNestedInductive TemplateNestedPositivityLinks TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck TemplateDirectKernelCore TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk TemplateGuardSpecification TemplateDirectKernelCompleteness TemplateDirectInductiveCompleteness.
Import TemplateDirectKernelEnvironment TemplateDeclarationUniformity.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Declarations.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) (univs:ContextSet.t) (retro:Retroknowledge.t)
 (hunivs:on_global_univs univs).
Lemma nested_declaration_preserves_direct_acceptance ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls) (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw checked
 (execution:direct_global_declaration use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
   univs retro decls kn raw ↦ Some checked) :
 direct_global_declaration use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard template_nested_positivity_check)
   univs retro decls kn raw ↦ Some checked.
Proof.
 unfold direct_global_declaration in execution |- *. try rw direct_declaration_universes_prepare in execution |- *. fold (on_udecl_dec univs) in execution |- *.
 destruct(direct_freshb kn decls).
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 destruct(on_udecl_dec univs(raw_universes_decl raw)) as [udecl|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 destruct raw as [rawc|rawm]; [exact execution|].
 apply nested_direct_bind_some_inv in execution as [result [computed returned]].
 pose(Σ:=(mk_global_env univs ds retro,rawm.(Ast.Env.ind_universes)):global_env_ext).
 assert(wfΣ:wf Σ) by exact(box hunivs,wfds).
 eapply direct_bind_some; [|exact returned].
 exact(nested_inductive_preserves_direct_acceptance guard resources (hretroW := retroknowledge_wellformed_of_env Σ hretro) Σ decls wfΣ translated
   kn rawm result eq_refl computed).
Qed.
Theorem nested_declarations_preserve_direct_acceptance raws checked
 (execution:direct_global_declarations use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
   univs retro raws ↦ Some checked) :
 direct_global_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard template_nested_positivity_check)
   univs retro raws ↦ Some checked.
Proof.
 induction raws as [|[kn raw] rest ih] in checked,execution |- *; [exact execution|].
 cbn[direct_global_declarations] in execution |- *.
 apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
 apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
 pose proof(ih decls computed) as nested_tail.
 destruct(nested_kernel_declarations_sound guard resources template_nested_positivity_check template_nested_positivity_sound univs retro hunivs rest decls nested_tail)
   as [[ds [[wfds translated] hretro]]].
 eapply direct_bind_some; [exact nested_tail|].
 eapply direct_bind_some; [|exact returned].
 exact(nested_declaration_preserves_direct_acceptance ds decls wfds translated hretro kn raw head accepted).
Qed.
End Declarations.
Theorem nested_kernel_preserves_direct_acceptance {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) raw checked
 (execution:direct_kernel_environment use_sprop guard raw ↦ Some checked) :
 nested_kernel_environment use_sprop guard template_nested_positivity_check raw ↦ Some checked.
Proof.
 unfold direct_kernel_environment,nested_kernel_environment,direct_global_environment in execution |- *.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 eapply direct_bind_some; [|exact returned].
 exact(nested_declarations_preserve_direct_acceptance guard resources raw.(Ast.Env.universes)
   raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations) decls computed).
Qed.
Theorem nested_kernel_executes_on_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw ↦ Some checked.
Proof.
 intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ _) accepted).
 apply with_declaration_uniformity_observed in computed as[computed validated].
 destruct certificate as [cf gcc tgco tgob -> assumptions].
 exact(nested_kernel_preserves_direct_acceptance template_recursive_guard (template_guard_resources assumptions)
   raw checked computed).
Qed.
Corollary nested_kernel_defined_on_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 defined(nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw).
Proof.
 intro accepted. destruct(nested_kernel_executes_on_direct_acceptance sprop raw certificate checked accepted)
   as [domain computed]. exact domain.
Qed.
Theorem run_template_nested_preserves_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 intro accepted.
 pose proof(proj2(hasdef_equiv _ _ _)accepted)as execution.
 apply with_declaration_uniformity_observed in execution as[computed validated].
 exact(nested_uniform_environment_simulation _ _ _ raw checked
   (nested_kernel_executes_on_direct_acceptance sprop raw certificate checked accepted) validated).
Qed.
Theorem check_template_nested_preserves_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate terminates checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 check_template_nested_kernel_environment sprop raw certificate terminates=Some checked.
Proof.
 intro accepted. apply(proj1(hasdef_equiv _ _ _)).
 exact(run_template_nested_preserves_direct_acceptance sprop raw certificate checked accepted).
Qed.

(** Declarative completeness and termination for the ordinary fragment follow
    from the existing checker, without a nested-inspection premise. *)
Corollary nested_kernel_environment_ordinary_complete {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 guard (resources:direct_inductive_resources guard) (complete:direct_inductive_guard_complete guard)
 Σ raw (valid:wf Σ) (ordinary:direct_environment_ordinary_positivity Σ)
 (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ) :
 nested_kernel_environment use_sprop guard template_nested_positivity_check raw ↦ Some raw.
Proof.
 apply(nested_kernel_preserves_direct_acceptance guard resources).
 exact(direct_kernel_environment_complete guard resources complete Σ raw valid ordinary erased hretro).
Qed.
Corollary nested_kernel_environment_ordinary_terminates {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 guard (resources:direct_inductive_resources guard) (complete:direct_inductive_guard_complete guard)
 Σ raw (valid:wf Σ) (ordinary:direct_environment_ordinary_positivity Σ)
 (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ) :
 defined(nested_kernel_environment use_sprop guard template_nested_positivity_check raw).
Proof.
 destruct(nested_kernel_environment_ordinary_complete guard resources complete Σ raw valid ordinary erased hretro)
   as [domain computed]. exact domain.
Qed.
Theorem check_template_nested_kernel_environment_ordinary_complete {cf:checker_flags} {gc:GuardChecker}
 {gcc:GuardCheckerCorrect} {tgc:TemplateGuardChecker} {tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}
 (assumptions:direct_kernel_assumptions) Σ raw (valid:wf Σ)
 (ordinary:direct_environment_ordinary_positivity Σ) (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ)
 (certificate:direct_kernel_environment_certificate use_sprop) terminates
 (uniform:validate_declaration_uniformity raw ↦ Some raw) :
 check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw.
Proof.
 pose proof(nested_kernel_environment_ordinary_complete template_recursive_guard (template_guard_resources assumptions)
   (fun Σ ds valid translated=>sq(template_guard_complete Σ ds translated valid)) Σ raw valid ordinary erased hretro)as computed.
 apply(proj1(hasdef_equiv _ _ _)). exact(nested_uniform_environment_simulation _ _ _ raw raw computed uniform).
Qed.
