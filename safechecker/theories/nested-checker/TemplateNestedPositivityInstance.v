(* Distributed under the terms of the MIT license. *)

(** Soundness and completeness of the Template checker for nested positivity. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICAst PCUICTyping
  PCUICGuardSpecification PCUICCumulativitySpec PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplatePositivitySpecification
  TemplateDirectInductive TemplateStaged TemplateDirectInductiveCorrectness
  TemplateDirectArityCheck
  TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker
  TemplateNestedPositivitySoundness TemplateNestedPositivityCompleteness
  TemplateConversion TemplateConversionFoundations.
From Partial Require Import Util Partial.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** Run the typed nested positivity checker on the completed mutual block. *)
Definition template_nested_positivity_check : template_positivity_check :=
  template_nested_typed_positive_block.

(** The nested completeness proof uses constructor derivations that avoid
    opening fixpoints inside containers. *)
Definition nested_fixfree_constructor_condition {cf : checker_flags} {gc : GuardChecker} :
    template_positivity_constructor_condition :=
  fun Σ declarations kn md i cd =>
    nested_cfixfree_constructor (convSpec0 typing) Σ kn md declarations i [] cd.(cstr_type).

(** Require fixpoint-free positivity evidence for each constructor of the block. *)
Definition nested_fixfree_condition {cf : checker_flags} {gc : GuardChecker} :
    template_positivity_condition :=
  fun Σ declarations kn md =>
    template_positivity_block_condition nested_fixfree_constructor_condition Σ kn md declarations.

(** Convert constructor evidence indexed by lookup to the whole-block condition. *)
Lemma nested_block_fixfree_condition {cf : checker_flags} {gc : GuardChecker} Σ kn md declarations :
  nested_block_fixfree (convSpec0 typing) Σ kn md declarations ->
  nested_fixfree_condition Σ declarations kn md.
Proof.
  intro fixfree. now apply forall_nth_error_Alli.
Qed.

(** Read the instance, component count and arity counts from the exact
    completed Template translation. *)
Lemma nested_checked_block_signature {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md checked :
  on_inductive (lift_typing typing) Σ kn (arities_decl md) ->
  trans_minductive_body kn md = Some checked ->
  (nested_template_instance checked = abstract_ind_instance md) /\
  (#|checked.(Ast.Env.ind_bodies)| = #|md.(ind_bodies)|) /\
  (map (fun body => (checked.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices))%nat)
    checked.(Ast.Env.ind_bodies) = map ind_realargs md.(ind_bodies)).
Proof.
  intros formed erased.
  pose proof (completed_mutual_signature_trans kn md checked erased) as signature.
  pose proof (f_equal signature_universes signature) as universes.
  pose proof (f_equal signature_bodies signature) as bodies.
  pose proof (f_equal signature_npars signature) as parameters.
  change (checked.(Ast.Env.ind_universes) = md.(ind_universes)) in universes.
  change (map completed_inductive_signature checked.(Ast.Env.ind_bodies) =
    map trans_inductive_signature md.(ind_bodies)) in bodies.
  change (checked.(Ast.Env.ind_npars) = md.(ind_npars)) in parameters.
  split; [unfold nested_template_instance, abstract_ind_instance; now rewrite universes|].
  split.
  - pose proof (f_equal (@length _) bodies) as size. now rewrite !length_map in size.
  - pose proof (f_equal
      (fun signature => map (direct_signature_realargs signature.(signature_params))
        signature.(signature_bodies)) signature) as counts.
    unfold completed_mutual_signature in counts.
    cbn [signature_params signature_bodies] in counts.
    change (map (direct_signature_realargs checked.(Ast.Env.ind_params))
      (map completed_inductive_signature checked.(Ast.Env.ind_bodies)) =
      map (direct_signature_realargs (trans_local md.(ind_params)))
      (map trans_inductive_signature md.(ind_bodies))) in counts.
    rewrite (direct_arities_signature_counts Σ kn md formed), map_map in counts.
    pose proof (f_equal signature_params signature) as context.
    change (checked.(Ast.Env.ind_params) = trans_local md.(ind_params)) in context.
    pose proof (onNpars formed) as count.
    change (context_assumptions md.(ind_params) = md.(ind_npars)) in count.
    unfold direct_signature_realargs in counts.
    cbn [completed_inductive_signature signature_indices] in counts.
    rewrite context, direct_context_assumptions_trans, count, <- parameters in counts.
    exact counts.
Qed.

(** Acceptance gives a certificate for PCUIC’s production positivity criterion. *)
Theorem template_nested_positivity_sound
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
  template_positivity_sound template_nested_positivity_check.
Proof.
  intros Σ kn md declarations checked wfΣ hretroW kernel fresh own wfAr
    bodies translated erased execution.
  pose proof (template_positivity_checked_block_inputs Σ kn md checked bodies erased) as inputs.
  destruct (nested_checked_block_signature Σ kn md checked
    (direct_arities_formation Σ kn md own wfAr) erased) as [instance [bodycount counts]].
  exact (template_nested_typed_block_sound wfΣ kernel kn md wfAr fresh declarations translated
    checked instance bodycount counts inputs execution).
Qed.

(** Transport the certificate to a criterion that includes production positivity. *)
Theorem template_nested_positivity_accepting_sound {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  (accepts : accepts_production_positivity pc) :
  template_positivity_sound template_nested_positivity_check.
Proof.
  intros Σ kn md declarations checked wfΣ hretroW kernel fresh own wfAr
    bodies translated erased execution.
  pose proof (template_positivity_checked_block_inputs Σ kn md checked bodies erased) as inputs.
  destruct (nested_checked_block_signature Σ kn md checked
    (direct_arities_formation Σ kn md own wfAr) erased) as [instance [bodycount counts]].
  destruct (template_nested_typed_block_sound wfΣ kernel kn md wfAr fresh declarations translated
    checked instance bodycount counts inputs execution) as [positive].
  apply sq. exact (accepts _ _ _ positive).
Qed.

(** A terminating check accepts a block with fixpoint-free positivity evidence. *)
Theorem template_nested_positivity_complete {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} :
  template_positivity_complete template_nested_positivity_check nested_fixfree_condition.
Proof.
  intros Σ kn md declarations checked result wfΣ hretroW kernel fresh own wfAr
    bodies translated erased free execution.
  pose proof (template_positivity_checked_block_inputs Σ kn md checked bodies erased) as inputs.
  destruct (nested_checked_block_signature Σ kn md checked
    (direct_arities_formation Σ kn md own wfAr) erased)
    as [instance [bodycount counts]].
  apply (nested_typed_executed_block_complete wfΣ kernel translated kn md wfAr fresh
    checked instance bodycount counts inputs result); [|exact execution].
  exact free.
Qed.
