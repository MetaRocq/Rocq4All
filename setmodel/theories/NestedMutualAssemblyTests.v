(* Distributed under the terms of the MIT license. *)
(** Exercise actual candidate emission followed by mutual-record assembly.
    Metadata tests alone do not certify arbitrary generated typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.SetModel Require Import NestedMutualAssembly NestedGenericAssembly
 NestedGenericCompilation NestedSharedParametersTests NestedOriginalConstructorRecordsTests
 NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualSyntaxTests NestedMutualCheckingTests
 NestedConstructorRecords NestedFamilyArity NestedConstructorRecordsTests
 NestedNumberedCompilationTests NestedGenericHeadCapturesTests.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Section Emission.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ).
Definition nma_parameter := generic_assemble_candidate Σ nm_target nm_target nmd_parameter_block []
 (fun _ _ => false) (nsp_pipeline Σ wfΣ).
Example nma_parameter_exact : nma_parameter = Some nmd_parameter_block.
Proof. reflexivity. Qed.
Example nma_parameter_checked :
 match nma_parameter with Some md => on_inductive (lift_typing typing) Σ nm_target md | None => False end.
Proof. rw nma_parameter_exact. exact (nmc_parameter_checked Σ). Qed.
Definition nma_rose := generic_assemble_candidate Σ nm_target nor_target nmd_rose []
 (fun _ _ => false) (nor_rose_pipeline Σ wfΣ).
Example nma_mutual_constructor_groups :
 option_map (fun md => map (fun body => map cstr_name body.(ind_ctors)) md.(ind_bodies)) nma_rose =
 Some [["node"];["nil";"cons"]].
Proof. reflexivity. Qed.
Example nma_mutual_fields :
 option_map (fun md => map (fun body => map cstr_arity body.(ind_ctors)) md.(ind_bodies)) nma_rose =
 Some [[1];[0;2]].
Proof. reflexivity. Qed.
Definition nma_inputs := generic_assembly_candidates Σ nm_target nm_target nmd_parameter_block []
 (fun _ _ => false) (nsp_pipeline Σ wfΣ).
Definition nma_renumber candidate := {| nmfc_number := 1;
 nmfc_source := candidate.(nmfc_source); nmfc_arity := candidate.(nmfc_arity);
 nmfc_constructors := candidate.(nmfc_constructors) |}.
Example nma_family_gap_rejected :
 match nma_inputs with Some inputs => nested_assemble_mutual nm_target Finite Monomorphic_ctx
 nmd_parameter_block.(ind_params) (map nma_renumber inputs) | None => None end = None.
Proof. reflexivity. Qed.
Example nma_wrong_target_rejected :
 match nma_inputs with Some inputs => nested_assemble_mutual nor_target Finite Monomorphic_ctx
 nmd_parameter_block.(ind_params) inputs | None => None end = None.
Proof. reflexivity. Qed.
Example nma_wrong_shared_context_rejected :
 match nma_inputs with Some inputs => nested_assemble_mutual nm_target Finite Monomorphic_ctx
 [vass nm_name Sort.type0 (tSort Sort.type1)] inputs | None => None end = None.
Proof. reflexivity. Qed.
Example nma_missing_constructor_rejected :
 nested_original_assembly_candidates nm_target nm_target nmd_parameter_block [] 0
 nmd_parameter_block.(ind_bodies) [] = None.
Proof. reflexivity. Qed.
Example nma_extra_constructor_rejected :
 nested_original_assembly_candidates nm_target nm_target nmd_parameter_block [] 0
 nmd_parameter_block.(ind_bodies)
 (gcc_recorded_originals _ _ _ _ _ _ (nsp_pipeline Σ wfΣ) ++
  gcc_recorded_originals _ _ _ _ _ _ (nsp_pipeline Σ wfΣ)) = None.
Proof. reflexivity. Qed.
Definition nma_bad_arity candidate := {| nmfc_number := candidate.(nmfc_number);
 nmfc_source := candidate.(nmfc_source);
 nmfc_arity := {| nfamily_indices := candidate.(nmfc_arity).(nfamily_indices);
   nfamily_sort := candidate.(nmfc_arity).(nfamily_sort); nfamily_type := tRel 0;
   nfamily_type_sort := candidate.(nmfc_arity).(nfamily_type_sort) |};
 nmfc_constructors := candidate.(nmfc_constructors) |}.
Example nma_bad_arity_rejected :
 match nma_inputs with Some inputs => nested_assemble_mutual nm_target Finite Monomorphic_ctx
 nmd_parameter_block.(ind_params) (map nma_bad_arity inputs) | None => None end = None.
Proof. reflexivity. Qed.
End Emission.

Section NestedCopies.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (wfenv : wf ngh_env.1).
Definition nma_nested_copies :=
 match ncr_copies wfenv with
 | Some records => nested_copy_assembly_candidates ngh_env nm_source nm_target nmd_rose []
     (fun _ _ => false) _ (nnc_plans wfenv) records
 | None => None end.
Example nma_nested_copy_inventory :
 option_map (map (fun family => (family.(nmfc_number), #|family.(nmfc_constructors)|))) nma_nested_copies =
 Some [(9,1);(10,1);(11,1)].
Proof. reflexivity. Qed.
Example nma_nested_copy_metadata :
 match nma_nested_copies with
 | Some families => option_map (map (fun body => (context_assumptions body.(ind_indices),
     map cstr_arity body.(ind_ctors)))) (nested_assemble_families [] nm_target [] 9 families)
 | None => None end = Some [(1,[2]);(1,[2]);(1,[2])].
Proof. reflexivity. Qed.
Example nma_sparse_copy_block_rejected :
 match nma_nested_copies with
 | Some families => nested_assemble_mutual nm_target Finite Monomorphic_ctx [] families
 | None => None end = None.
Proof. reflexivity. Qed.
End NestedCopies.

Definition nma_missing_index :=
 match nested_record_constructor "missing_index" [] Sort.type0 (tInd (mkInd nm_target 0) [] []) with
 | Some ctor => nested_assemble_mutual nm_target Finite Monomorphic_ctx []
     [{| nmfc_number := 0;
       nmfc_source := nested_declaration_body nm_target [] 1 [] 0 nmd_tree_view;
       nmfc_arity := nested_make_family_arity [vass nm_name Sort.type1 (tSort Sort.type0)] Sort.type0;
       nmfc_constructors := [ctor] |}]
 | None => None end.
Example nma_missing_result_index_rejected : nma_missing_index = None.
Proof. reflexivity. Qed.
