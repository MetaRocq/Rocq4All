(* Distributed under the terms of the MIT license. *)
(** A source declaration genuinely nested through a previous Box, compiled and
    assembled by the executable pipeline. No hand-written target is supplied to
    the compiler. Typing of the emitted declaration is proved separately. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICPositivityDefault PCUICComparisonPositivity PCUICInstConv PCUICUnivSubst PCUICReflect.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMutualDeclarationsTests
 NestedMutualSyntax NestedMutualSyntaxTests NestedGenericPositivity NestedGenericExpansion
 NestedGenericCompilation NestedGenericAssembly NestedGenericHeadCapturesTests
 NestedGenericCopyCaptures NestedUniformInstantiation NestedConstructorRecords NestedExpansionNumbering.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Definition naty_source_name : kername := (MPfile [], "assembly_nested_tree").
Definition naty_target_name : kername := (MPfile [], "assembly_mutual_tree").
Definition naty_marker : inductive := mkInd (MPfile [], "assembly_copy_marker") 0.
Definition naty_source_tree := tInd (mkInd naty_source_name 0) [] [].
Definition naty_box := tInd (mkInd nm_target 0) [] [naty_source_tree].
Definition naty_leaf := ncv_result [].
Definition naty_node := ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant naty_box) (ncv_result []).
Definition naty_source_view :=
 {| nbv_name := "nested_tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
 nbv_elimination := IntoAny; nbv_relevance := Relevant;
 nbv_constructors := [("leaf",naty_leaf);("node",naty_node)] |}.
Definition naty_source := nested_declaration_block naty_source_name Monomorphic_ctx [] [naty_source_view] [].
Definition naty_abstracted := tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd naty_marker [] []).
Definition naty_tree_view :=
 {| nbv_name := "nested_tree"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
 nbv_elimination := IntoAny; nbv_relevance := Relevant;
 nbv_constructors := [("leaf",ncv_result []);("node",ncv_argument nm_name Sort.type0 Sort.type0
 (nfv_constant (tInd (mkInd naty_target_name 1) [] [])) (ncv_result []))] |}.
Definition naty_copy_view :=
 {| nbv_name := "parameter_box"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
 nbv_elimination := IntoAny; nbv_relevance := Relevant;
 nbv_constructors := [("box",ncv_argument nm_name Sort.type0 Sort.type0
 (nfv_constant (tInd (mkInd naty_target_name 0) [] [])) (ncv_result []))] |}.
Definition naty_mutual := nested_declaration_block naty_target_name Monomorphic_ctx [] [naty_tree_view] [naty_copy_view].
Section Compilation.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (wfenv : wf ngh_env.1).
Definition naty_nested_positive : generic_positive_argument ngh_env naty_source_name naty_source [] [] naty_box.
Proof.
 eapply gpa_nested with (container:=nmd_parameter_block)
   (body:=nested_declaration_body nm_target [] 1 [nmd_parameter] 0 nmd_parameter_view)
   (nrec:=1) (selected:=naty_marker.(inductive_mind)).
 - split; [left; reflexivity|reflexivity].
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - discriminate.
 - reflexivity.
 - cbn; lia.
 - reflexivity.
 - constructor.
 - reflexivity.
 - reflexivity.
 - discriminate.
 - constructor.
 - repeat constructor; reflexivity.
 - constructor; [|constructor]. exists naty_abstracted. split.
   + unfold generic_reduction_abstraction.
     change (abstract_nested_constructor ngh_env (mkInd nm_target 0) naty_marker [] 1 [tRel 0]
       [nested_binder_decl nmd_parameter]
       (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])) naty_abstracted).
     apply anc_product; [apply anc_closed; reflexivity|].
     apply anc_recursive; repeat constructor.
   + unfold nested_generic_constructor_instance, nested_uniform_context, nested_uniform_instance.
     cbn.
     apply gpc_product.
     * eapply gpa_recursive with (body:=nested_declaration_body naty_source_name [] 1 [] 0 naty_source_view); [reflexivity|constructor|split; reflexivity].
     * apply gpc_conclusion; constructor.
Defined.
Definition naty_positive : generic_block_positive ngh_env naty_source_name naty_source.
Proof.
 unfold generic_block_positive.
 repeat first [apply Alli_cons | apply Alli_nil | apply All_cons | apply All_nil].
 - apply gpc_outer_conclusion; constructor.
 - apply gpc_outer_product; [exact naty_nested_positive|].
   apply gpc_outer_conclusion; constructor.
Defined.
Definition naty_scoped : All (fun source => closedn 0 source.2.(cstr_type))
 (nested_block_constructor_sources naty_source).
Proof. repeat constructor; reflexivity. Defined.
Definition naty_candidate := generic_compile_block ngh_env naty_source_name naty_target_name naty_source []
 (fun _ _ => false) wfenv naty_scoped naty_positive.
Definition naty_output := generic_assemble_candidate ngh_env naty_source_name naty_target_name naty_source []
 (fun _ _ => false) naty_candidate.
Example naty_pipeline_metadata :
 option_map (fun md => (md.(ind_npars), map (fun body => (body.(ind_name),map cstr_arity body.(ind_ctors))) md.(ind_bodies)))
 naty_output = Some (0,[("nested_tree",[0;1]);("parameter_box",[1])]).
Proof. reflexivity. Qed.
Example naty_pipeline_exact : naty_output = Some naty_mutual.
Proof.
 change (Some {| ind_finite := Finite; ind_npars := 0; ind_params := [];
   ind_bodies := match naty_output with Some md => md.(ind_bodies) | None => [] end;
   ind_universes := Monomorphic_ctx; ind_variance := None |} = Some naty_mutual).
 unfold naty_mutual, nested_declaration_block.
 f_equal. f_equal.
 repeat first [reflexivity | lazymatch goal with
 | |- @eq (list one_inductive_body) _ _ => f_equal
 | |- @eq one_inductive_body _ _ => f_equal
 | |- @eq (list constructor_body) _ _ => f_equal
 | |- @eq constructor_body _ _ => f_equal
 end].
 all: apply eqb_eq; reflexivity.
Qed.
End Compilation.
