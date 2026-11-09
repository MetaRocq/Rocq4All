(* Distributed under the terms of the MIT license. *)
(** Completed checking of a well-formed nested environment returns its exact
    erasure. The public API characterizes well-formed erasures and cannot reject
    them. Definedness is supplied separately; all typing/normalization and guard
    resources are the existing kernel contract. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelCompleteness.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateFenv TemplateDirectEnvCheck TemplateGuardSpecification TemplateDirectKernelEnvironment TemplateDirectInductiveCompleteness
  TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck TemplateDirectEnvCheck
  TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness
  TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel
  TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk PCUICEqualityDec.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateNestedInductiveExecution TemplateNestedInductiveCheck
 TemplateNestedKernelEnvironment TemplateNestedPositivityRawSoundness.
Section Complete.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma nested_kernel_declaration_execution_complete ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (hinv : forall tag cdecl, direct_primitive_constant retro tag = Some kn -> d = ConstantDecl cdecl ->
      primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hprefix : retroknowledge_wellformed_env (mk_global_env univs ds retro)) :
  forall result,direct_global_declaration use_sprop(direct_completed_guard guard)(nested_inductive use_sprop guard)
    univs retro (fenv_of decls) kn raw ↦ result -> result=Some raw.
Proof using gcc resources complete hunivs.
Admitted. (* PROTO-ADMIT: S2.  As [direct_global_declaration_complete]: the inductive branch now requires [natlit_registered_shapeb]; needs the head's [natlit_decl_wellformed]. *)

Theorem nested_kernel_declarations_execution_complete ds raws
 (valid:on_global_decls(lift_typing typing)univs retro ds)
 (erased:trans_global_decls ds=Some raws)
 (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
   d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None):
 forall result,direct_global_declarations use_sprop(direct_completed_guard guard)(nested_inductive use_sprop guard)
  univs retro raws ↦ result->result=Some raws.
Proof using gcc resources complete hunivs.
Admitted. (* PROTO-ADMIT: S2.  As [direct_kernel_declarations_complete]: the cons step needs [natlit_wellformed] of the prefix for [retroknowledge_wellformed_env_of_decls], which the unstaged retroknowledge does not give. *)
End Complete.

Theorem nested_kernel_environment_execution_complete
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}guard
 (resources:direct_inductive_resources guard)(complete:direct_inductive_guard_complete guard)
 Σ raw result(valid:wf Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ):
 nested_kernel_environment use_sprop guard raw ↦ result->result=Some raw.
Proof.
 intro execution. pose proof (hdecls := retroknowledge_wellformed_decls Σ hretro). destruct Σ as[univs ds retro].
 change(option_map(fun decls=>{|Ast.Env.universes:=univs;Ast.Env.declarations:=decls;Ast.Env.retroknowledge:=retro|})
   (trans_global_decls ds)=Some raw)in erased.
 destruct(trans_global_decls ds)as[decls|]eqn:translated;[|discriminate]. cbn in erased. injection erased as <-.
 unfold nested_kernel_environment,direct_global_environment in execution. cbn in execution.
 destruct(on_global_univs_dec univs)as[universes|bad];[|exact(False_rect _(bad valid.1))].
 unfold direct_bind in execution. apply nested_partial_bind_inv in execution as[checked[computed returned]].
 assert(checked=Some decls).
 { exact(nested_kernel_declarations_execution_complete guard resources complete univs retro valid.1
     ds decls valid.2 translated hdecls checked computed). }
 subst checked. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.

Theorem check_template_nested_kernel_environment_complete
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 Σ raw(valid:wf Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ)
 (certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(nested_kernel_environment use_sprop template_recursive_guard raw)):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw.
Proof.
 eapply(nested_kernel_environment_execution_complete template_recursive_guard(template_guard_resources assumptions)
  (fun Σ se valid built translated=>sq(template_guard_complete Σ se built translated valid))Σ raw _ valid erased hretro).
 exact(proj2(hasdef_equiv _ _ terminates)eq_refl).
Qed.

Theorem check_template_nested_kernel_environment_iff
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 raw(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(nested_kernel_environment use_sprop template_recursive_guard raw)):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw <->
 ∥ ∑ Σ,(wf Σ*(trans_global_env Σ=Some raw))*retroknowledge_wellformed_env Σ ∥.
Proof.
 split.
 - intro accepted. apply(nested_kernel_environment_sound template_recursive_guard(template_guard_resources assumptions)raw raw).
   exact(proj2(hasdef_equiv _ _ terminates)accepted).
 - intros[[Σ[[valid erased] hretro]]].
   exact(check_template_nested_kernel_environment_complete assumptions Σ raw valid erased hretro certificate terminates).
Qed.

Theorem check_template_nested_kernel_environment_rejects
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 raw(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(nested_kernel_environment use_sprop template_recursive_guard raw)):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=None ->
 ~∥ ∑ Σ,(wf Σ*(trans_global_env Σ=Some raw))*retroknowledge_wellformed_env Σ ∥.
Proof.
 intros rejected wellformed.
 pose proof(proj2(check_template_nested_kernel_environment_iff assumptions raw certificate terminates)wellformed)as accepted.
 congruence.
Qed.
