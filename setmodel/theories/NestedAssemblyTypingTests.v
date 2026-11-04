(* Distributed under the terms of the MIT license. *)
(** Full declaration checking of a genuinely nested source after executable
    expansion, copy generation and mutual assembly. The only environment
    premise is well-formedness of the previously declared Box prefix. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
 PCUICGuardSpecification PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.SetModel Require Import NestedAssemblyTyping NestedAssemblyNestedPipeline
 NestedGenericHeadCapturesTests NestedMutualDeclarations NestedMutualSyntaxTests.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Section LocalJudgments.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Let staged := arities_env Σ naty_target_name naty_mutual.
Lemma nati_family Γ i : i < 2 -> wf_local staged Γ ->
 typing staged Γ (tInd (mkInd naty_target_name i) [] []) (tSort Sort.type0).
Proof.
 intros small hw. replace Sort.type0 with (subst_instance_sort [] Sort.type0) by (apply closedu_subst_instance_univ; reflexivity).
 destruct i as [|[|i]]; [| |lia].
 - eapply type_Ind with (u:=[]) (mdecl:=arities_decl naty_mutual)
   (idecl:=arities_body (nested_declaration_body naty_target_name [] 1 [] 0 naty_tree_view));
   [exact hw|split; [left; reflexivity|reflexivity]|reflexivity|constructor].
 - eapply type_Ind with (u:=[]) (mdecl:=arities_decl naty_mutual)
   (idecl:=arities_body (nested_declaration_body naty_target_name [] 1 [] 1 naty_copy_view));
   [exact hw|split; [left; reflexivity|reflexivity]|reflexivity|constructor].
Qed.
Lemma nati_field Γ i : i < 2 -> wf_local staged Γ ->
 lift_typing typing staged Γ (j_vass_s nm_name (tInd (mkInd naty_target_name i) [] []) Sort.type0).
Proof.
 intros small hw. split; [exact tt|]. exists Sort.type0. split.
 - now apply nati_family.
 - apply box. split; reflexivity.
Qed.
Ltac typed_context := first [assumption | apply localenv_nil |
 apply localenv_cons_abs; [typed_context|eapply nati_field; [lia|typed_context]]].
Lemma nati_arity_inputs : All (assembled_arity_input Σ naty_mutual) naty_mutual.(ind_bodies).
Proof.
 repeat first [apply All_cons | apply All_nil].
 all: constructor; [constructor|apply wf_sort_type0|reflexivity].
Qed.
Lemma nati_recursive_positive Γ i : i < 2 ->
 positive_cstr_arg Σ naty_target_name naty_mutual Γ (tInd (mkInd naty_target_name i) [] []).
Proof.
 intros small. destruct i as [|[|i]]; [| |lia].
 - eapply pos_arg_concl with (idecl:=nested_declaration_body naty_target_name [] 1 [] 0 naty_tree_view);
   [reflexivity|constructor|split; reflexivity].
 - eapply pos_arg_concl with (idecl:=nested_declaration_body naty_target_name [] 1 [] 1 naty_copy_view);
   [reflexivity|constructor|split; reflexivity].
Qed.
Lemma nati_body_inputs : Alli (assembled_body_input Σ naty_target_name naty_mutual) 0 naty_mutual.(ind_bodies).
Proof.
 constructor; [|constructor; [|constructor]].
 - constructor.
   + constructor; [constructor|apply wf_sort_type0|reflexivity].
   + constructor; [|constructor; [|constructor]].
     * constructor.
       -- constructor.
       -- apply nati_family; [lia|constructor].
       -- constructor.
       -- constructor; constructor.
     * constructor.
       -- typed_context.
       -- apply nati_family; [lia|typed_context].
       -- constructor.
       -- apply pos_ass; [apply nati_recursive_positive; lia|constructor; constructor].
   + split; [apply box; left; reflexivity|apply box].
     unfold check_constructors_smaller. repeat first [apply Forall_nil|apply Forall_cons]; right; reflexivity.
 - constructor.
   + constructor; [constructor|apply wf_sort_type0|reflexivity].
   + constructor; [|constructor]. constructor.
     * typed_context.
     * apply nati_family; [lia|typed_context].
     * constructor.
     * apply pos_ass; [apply nati_recursive_positive; lia|constructor; constructor].
   + split; [apply box; left; reflexivity|apply box].
     unfold check_constructors_smaller. repeat first [apply Forall_nil|apply Forall_cons]; right; reflexivity.
Qed.
End LocalJudgments.
Section CheckedOutput.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (wfenv : wf ngh_env.1).
Lemma nati_layout : assembled_block_layout naty_target_name naty_mutual.
Proof. eapply generic_assembled_layout. exact (naty_pipeline_exact wfenv). Qed.
Lemma nati_fresh : fresh_global naty_target_name ngh_env.1.(declarations).
Proof. repeat constructor; discriminate. Qed.
Lemma nati_universes : on_udecl ngh_env.1.(universes) naty_mutual.(ind_universes).
Proof. exact (unbox (on_global_env_ext_empty_ext (lift_typing typing) _ wfenv).2). Qed.
Theorem nati_staged_environment : wf (arities_env ngh_env naty_target_name naty_mutual).
Proof.
 eapply assembled_arities_environment; [exact wfenv|exact nati_fresh|exact nati_universes|exact nati_layout|constructor|apply nati_arity_inputs].
Qed.
Theorem nati_emitted_block_checked : on_inductive (lift_typing typing) ngh_env naty_target_name naty_mutual.
Proof.
 eapply generic_assembled_block_checked with (base:=ngh_env.1) (output:=naty_mutual); [exact (naty_pipeline_exact wfenv)|exact wfenv|exact nati_fresh|exact nati_universes|constructor|apply nati_body_inputs].
Qed.
Theorem nati_emitted_environment_wellformed :
 wf (mk_global_env ngh_env.1.(universes) ((naty_target_name,InductiveDecl naty_mutual)::ngh_env.1.(declarations)) ngh_env.1.(retroknowledge)).
Proof.
 eapply assembled_environment_checked; [exact wfenv|exact nati_fresh|exact nati_universes|exact nati_layout|constructor|apply nati_body_inputs].
Qed.
Theorem nati_complete_typed_encoding :
 ∑ output, (naty_output wfenv = Some output) *
   on_inductive (lift_typing typing) ngh_env naty_target_name output *
   wf (mk_global_env ngh_env.1.(universes) ((naty_target_name,InductiveDecl output)::ngh_env.1.(declarations)) ngh_env.1.(retroknowledge)).
Proof.
 exists naty_mutual. split; [split|].
 - exact (naty_pipeline_exact wfenv).
 - exact nati_emitted_block_checked.
 - exact nati_emitted_environment_wellformed.
Qed.
End CheckedOutput.
