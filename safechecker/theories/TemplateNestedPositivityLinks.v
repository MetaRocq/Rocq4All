(* Distributed under the terms of the MIT license. *)
(** Logical links of an executable nested positivity check.

    The nested kernel takes its positivity check as a parameter, as it takes
    the guard. Soundness links acceptance to the ambient positivity criterion, on the
    typed canonical inputs the kernel has already formed. Completeness is
    relative to a side condition on the block. The production instance is sound, and complete
    on fixpoint-free derivations with decreasing openings. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedInductiveCheck TemplateDirectKernelCore
 TemplateNestedPositivity TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityTypedCorrectness TemplateNestedPositivityTypedExecutionCompleteness
 TemplateNestedPositivityFixfree TemplateConversion TemplateConversionFoundations TemplateStagedEnvironment.
From Partial Require Import Util Partial.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** A side condition on a constructor type of a block, read in the completed
    prefix environment and its template translation. *)
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveAssembly
  TemplateDirectInductiveCheck TemplateDirectArityCheck TemplateNestedPositivity TemplateIndCheck.

Definition nested_constructor_condition {cf:checker_flags} :=
 global_env_ext -> Ast.Env.global_declarations -> kername -> mutual_inductive_body -> nat -> constructor_body -> Type.

Definition nested_positivity_condition {cf:checker_flags} :=
 global_env_ext -> Ast.Env.global_declarations -> kername -> mutual_inductive_body -> Type.

Definition nested_block_condition {cf:checker_flags} (condition:nested_constructor_condition) Σ kn md declarations :=
 forall i body, nth_error md.(ind_bodies) i = Some body ->
  All (fun cd => condition Σ declarations kn md i cd) body.(ind_ctors).

Lemma nested_block_condition_alli {cf:checker_flags}
    (condition:nested_constructor_condition) Σ kn md declarations :
 nested_block_condition condition Σ kn md declarations ->
 Alli (fun i body => All (condition Σ declarations kn md i) body.(ind_ctors)) 0 md.(ind_bodies).
Proof.
 intro accepted. apply forall_nth_error_Alli.
 intros i body found. exact (accepted i body found).
Qed.

(** The canonical constructor shape [cstr_eq] of [on_constructor]. *)
Definition nested_constructor_shape kn md i (cd:constructor_body) :=
 ∑ s, cd.(cstr_type) = it_mkProd_or_LetIn md.(ind_params) (it_sort_of_prod cd.(cstr_args) s)
   (it_mkProd_or_LetIn cd.(cstr_args) s (cstr_concl kn md i cd)).

Section Links.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} (positivity:nested_positivity_check).

Definition nested_positivity_sound : Prop :=
 forall (Σ:global_env_ext) (wfΣ:wf Σ) (hretroW:RetroknowledgeWellformed Σ)
  (kernel:direct_kernel_assumptions) kn md (wfAr:wf(arities_env Σ kn md))
  (fresh:lookup_env Σ kn=None) declarations
  (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
  checked
  (erased:trans_minductive_body kn md=Some checked)
  (inputs:All2i (fun i raw body=>All2 (nested_typed_constructor_input (Σ:=Σ) kn md i)
    raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 checked.(Ast.Env.ind_bodies) md.(ind_bodies))
  (own:md.(ind_universes)=Σ.2) (count:context_assumptions md.(ind_params)=md.(ind_npars))
  (shapes:Alli (fun i body=>All (nested_constructor_shape kn md i) body.(ind_ctors)) 0 md.(ind_bodies)),
  positivity declarations (nested_positivity_environment_of Σ.1) kn checked ↦ true ->
  ∥ positive_inductive Σ kn md ∥.

Definition nested_positivity_complete (condition:nested_positivity_condition) : Prop :=
 forall (Σ:global_env_ext) (wfΣ:wf Σ) (hretroW:RetroknowledgeWellformed Σ)
  (kernel:direct_kernel_assumptions) kn md (wfAr:wf(arities_env Σ kn md))
  (fresh:lookup_env Σ kn=None) declarations
  (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
  checked
  (erased:trans_minductive_body kn md=Some checked)
  (inputs:All2i (fun i raw body=>All2 (nested_typed_constructor_input (Σ:=Σ) kn md i)
    raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 checked.(Ast.Env.ind_bodies) md.(ind_bodies))
  (own:md.(ind_universes)=Σ.2) result,
  condition Σ declarations kn md ->
  positivity declarations (nested_positivity_environment_of Σ.1) kn checked ↦ result ->
  result=true.
End Links.

(** The completeness condition of the production instance. *)
Definition nested_fixfree_constructor_condition {cf:checker_flags} {gc:GuardChecker} : nested_constructor_condition :=
 fun Σ declarations kn md i cd => nested_cfixfree_constructor (cumulSpec0 typing) Σ kn md declarations i [] cd.(cstr_type).

Definition nested_fixfree_condition {cf:checker_flags} {gc:GuardChecker} : nested_positivity_condition :=
 fun Σ declarations kn md => nested_block_condition nested_fixfree_constructor_condition Σ kn md declarations.

Lemma nested_block_fixfree_condition {cf:checker_flags} {gc:GuardChecker} Σ kn md declarations :
 nested_block_fixfree (cumulSpec0 typing) Σ kn md declarations ->
 nested_fixfree_condition Σ declarations kn md.
Proof. exact (fun fixfree => fixfree). Qed.

(** Read the instance, component count and arity counts from the exact
    completed Template translation. *)
Lemma nested_checked_block_signature {cf:checker_flags} {gc:GuardChecker}
 {pc:PositivityCriterion} {pst:PositivityStable} (Σ:global_env_ext) kn md checked :
 on_inductive (lift_typing typing) Σ kn (arities_decl md) ->
 trans_minductive_body kn md=Some checked ->
 (nested_template_instance checked=abstract_ind_instance md) /\
 (#|checked.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|) /\
 (map (fun body=>(checked.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
    checked.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies)).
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
   unfold direct_signature_realargs in counts. cbn [completed_inductive_signature signature_indices] in counts.
   rewrite context, direct_context_assumptions_trans, count, <- parameters in counts.
   exact counts.
Qed.

Theorem template_nested_positivity_sound {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} :
 nested_positivity_sound template_nested_positivity_check.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated checked erased inputs own count shapes execution.
 destruct (nested_checked_block_signature Σ kn md checked
   (direct_arities_formation Σ kn md own wfAr) erased) as [instance [bodycount counts]].
 exact (template_nested_typed_block_sound wfΣ kernel kn md wfAr fresh declarations translated
   checked instance bodycount counts inputs execution).
Qed.

Theorem template_nested_positivity_accepting_sound {cf:checker_flags} {gc:GuardChecker}
 {pc:PositivityCriterion} {pst:PositivityStable} {gcc:GuardCheckerCorrect}
 (accepts:accepts_production_positivity pc) :
 nested_positivity_sound template_nested_positivity_check.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated checked erased inputs own count shapes execution.
 destruct (nested_checked_block_signature Σ kn md checked
   (direct_arities_formation Σ kn md own wfAr) erased) as [instance [bodycount counts]].
 destruct (template_nested_typed_block_sound wfΣ kernel kn md wfAr fresh declarations translated
   checked instance bodycount counts inputs execution) as [positive].
 apply sq. exact (accepts _ _ _ positive).
Qed.

Theorem template_nested_positivity_complete {cf:checker_flags} {gc:GuardChecker}
 {pc:PositivityCriterion} {pst:PositivityStable} {gcc:GuardCheckerCorrect} :
 nested_positivity_complete template_nested_positivity_check nested_fixfree_condition.
Proof.
 intros Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated checked erased inputs own result free execution.
 destruct (nested_checked_block_signature Σ kn md checked
   (direct_arities_formation Σ kn md own wfAr) erased)
   as [instance [bodycount counts]].
 apply (nested_typed_executed_block_complete wfΣ kernel translated kn md wfAr fresh
   checked instance bodycount counts inputs result); [|exact execution].
 exact (nested_block_condition_alli nested_fixfree_constructor_condition Σ kn md declarations free).
Qed.
