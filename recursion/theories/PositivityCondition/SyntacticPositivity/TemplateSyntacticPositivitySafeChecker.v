(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectKernelCore
  TemplateNestedInductiveCheck TemplateNestedPositivityLinks
  TemplateNestedPositivityTypedCorrectness.
From MetaRocq.Recursion.Specification Require Import TemplatePositivityCoincideSpecification.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivityCorrect TemplateSyntacticPositivityCoincide.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require
  TemplateSyntacticPositivity.
From Partial Require Import Util Partial PFix.

Import PCUICEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** The kernel asks for positivity after typing and assembling the block.
    Syntactic positivity needs only this completed Template declaration. *)
Definition template_syntactic_positivity_check : nested_positivity_check :=
  fun _ _ kn mib => p_ret (TemplateSyntacticPositivity.check_syntactic_positivity kn mib).

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.

Local Lemma syntactic_positivity_constructor_inputs (Σ : global_env_ext) kn mib
    (checked : Ast.Env.mutual_inductive_body)
    (inputs : All2i (fun i raw body =>
      All2 (nested_typed_constructor_input (Σ := Σ) kn mib i)
        raw.(Ast.Env.ind_ctors) body.(ind_ctors))
      0 checked.(Ast.Env.ind_bodies) mib.(ind_bodies)) :
  forall i body j ctor,
    nth_error mib.(ind_bodies) i = Some body ->
    nth_error body.(ind_ctors) j = Some ctor ->
    welltyped (arities_env Σ kn mib) [] ctor.(cstr_type).
Proof.
  intros i body j ctor found_body found_ctor.
  destruct (All2i_nth_error_r _ _ _ i body 0 inputs found_body)
    as [raw_body [_ related_ctors]].
  destruct (All2_nth_error_Some_r j ctor related_ctors found_ctor)
    as [raw_ctor [_ [[[ty typed] _] _]]].
  exact (iswelltyped typed).
Qed.

Local Lemma syntactic_positivity_checked_block (Σ : global_env_ext) kn mib declarations checked :
  wf (arities_env Σ kn mib) ->
  direct_kernel_assumptions ->
  trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations ->
  trans_minductive_body kn mib = Some checked ->
  All2i (fun i raw body =>
    All2 (nested_typed_constructor_input (Σ := Σ) kn mib i)
      raw.(Ast.Env.ind_ctors) body.(ind_ctors))
    0 checked.(Ast.Env.ind_bodies) mib.(ind_bodies) ->
  mib.(ind_universes) = Σ.2 ->
  ∥ reflectT (positive_inductive Σ kn mib)
      (TemplateSyntacticPositivity.check_syntactic_positivity kn checked) ∥.
Proof.
  intros wf_arities kernel translated erased inputs own.
  destruct (kernel_injectivity kernel _ wf_arities) as [injectivity].
  pose (template_env :=
    (Ast.Env.mk_global_env Σ.1.(universes) declarations Σ.1.(retroknowledge), Σ.2)).
  assert (translated_env : trans_global Σ = Some template_env).
  { unfold trans_global, trans_global_env, template_env. now rewrite translated. }
  assert (same_env : (Σ.1, mib.(ind_universes)) = Σ).
  { destruct Σ as [env udecl]. cbn in own |- *. now subst udecl. }
  assert (reference_wf : wf (arities_env (Σ.1, mib.(ind_universes)) kn mib)).
  { now rewrite same_env. }
  apply sq.
  refine (@template_syntactic_positivity_coincides cf gc gcc Σ template_env kn mib
    checked translated_env erased reference_wf _ _).
  - rewrite same_env. exact injectivity.
  - rewrite same_env. exact (syntactic_positivity_constructor_inputs Σ kn mib checked inputs).
Qed.

Lemma template_syntactic_positivity_sound :
  nested_positivity_sound template_syntactic_positivity_check.
Proof.
  intros Σ wfΣ retro kernel kn mib wf_arities fresh declarations translated
    checked erased inputs own count shapes execution.
  pose proof (direct_hasdef_unique _ _ _ execution (hasdef_ret bool _)) as verdict.
  cbn in verdict.
  destruct (syntactic_positivity_checked_block Σ kn mib declarations checked
    wf_arities kernel translated erased inputs own) as [agreement].
  apply sq. destruct agreement as [positive|negative]; [exact positive|discriminate].
Qed.

(** The completeness theorem uses the positivity certificate stored on a
    completed PCUIC declaration. Pending arity signatures are handled separately. *)
Definition syntactic_positivity_condition : nested_positivity_condition :=
  fun Σ _ kn mib => positive_inductive Σ kn mib.

Lemma template_syntactic_positivity_complete :
  nested_positivity_complete template_syntactic_positivity_check syntactic_positivity_condition.
Proof.
  intros Σ wfΣ retro kernel kn mib wf_arities fresh declarations translated
    checked erased inputs own result positive execution.
  pose proof (direct_hasdef_unique _ _ _ execution (hasdef_ret bool _)) as verdict.
  cbn in verdict.
  destruct (syntactic_positivity_checked_block Σ kn mib declarations checked
    wf_arities kernel translated erased inputs own) as [agreement].
  destruct agreement as [accepted|negative]; [exact verdict|contradiction].
Qed.

End Correctness.
