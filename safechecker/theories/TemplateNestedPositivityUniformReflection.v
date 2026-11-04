(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateDirectPositivityReflection TemplateDirectPositivityReduction
 PCUICPositivityTypedReduction TemplateNestedPositivity TemplateNestedPositivityUniform.
From Partial Require Import Util Partial PFix.
Import TemplateConversionEnvironment.
Local Open Scope type_scope.

Section TypedUniformReduction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (view : template_positivity_view Σ declarations).

Theorem nested_uniform_reduction_simulate Γ t result
 (reduces : positivity_reduction Σ Γ t result) :
 forall T, typing Σ Γ t T ->
 nested_uniform_reduction declarations (trans t) (trans result).
Proof.
 induction reduces as [t|t next result step rest ih]; intros T typed.
 - constructor.
 - eapply nur_step.
   + exact (direct_positivity_step_trans wfΣ view _ _ _ step _ typed).
   + apply (ih T). exact (positivity_step_typing wfΣ hInj hHeads _ _ _ step _ typed).1.
Qed.
End TypedUniformReduction.
