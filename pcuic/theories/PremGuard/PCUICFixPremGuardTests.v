(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.PCUIC.PremGuard Require Import PCUICFixPremGuard.
From MetaRocq.PCUIC.PremGuard Require PCUICPremGuardToElimGuard.
From MetaRocq.PCUIC Require Import PCUICAst PCUICReflect.
From MetaRocq.PCUIC.ElimGuard Require PCUICFixElimGuardTests.
From MetaRocq.PCUIC.GuardCompilation Require Import PCUICGuardCompilation.
From MetaRocq.PCUIC.PremGuard Require PCUICFixPremGuard.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityEliminators.
From MetaRocq.PCUIC.SyntacticPositivity Require PCUICSyntacticPositivityEliminatorsTests.
Import PCUICEnvironment.
Set Default Goal Selector "!".

Definition test_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition test_sort := Sort.type0.
Definition test_dummy := tSort test_sort.
Definition nat_name : kername := (MPfile ["PremGuardTests"], "nat").
Definition nat_ind := mkInd nat_name 0.
Definition nat_type := tInd nat_ind Instance.empty [].
Definition test_ctor name args : constructor_body :=
  {| cstr_name := name; cstr_args := args; cstr_indices := [];
     cstr_type := test_dummy; cstr_arity := #|args| |}.
Definition nat_body : one_inductive_body :=
  {| ind_name := "nat"; ind_indices := []; ind_sort := test_sort;
     ind_type := test_dummy; ind_type_sort := Sort.type1;
     ind_kelim := Some IntoAny; ind_relevance := Relevant;
     ind_ctors := [test_ctor "O" []; test_ctor "S" [vass test_name test_sort nat_type]];
     ind_projs := [] |}.
Definition nat_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0;
     ind_params := []; ind_bodies := [nat_body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition test_env : global_env_ext :=
  ({| universes := ContextSet.empty; declarations := [(nat_name, InductiveDecl nat_block)];
      retroknowledge := Retroknowledge.empty |}, Monomorphic_ctx).
Definition test_app f x := tApp test_name test_sort test_sort nat_type nat_type f x.
Definition test_lambda body := tLambda test_name test_sort test_sort nat_type nat_type body.
Definition test_zero := tConstruct nat_ind 0 Instance.empty [].
Definition test_case scrutinee recursive_body :=
  tCase {| ci_ind := nat_ind; ci_npar := 0; ci_relevance := Relevant |}
    {| puinst := Instance.empty; psort := test_sort; pparams := []; pindices := [];
       pcontext := [vass test_name test_sort nat_type]; preturn := nat_type |}
    scrutinee
    [{| bcontext := []; bbody := test_zero |};
     {| bcontext := [vass test_name test_sort nat_type]; bbody := recursive_body |}].
(** Give each raw body fixture an exposed declared telescope. *)
Fixpoint fixture_type n body : term :=
  match n, body with
  | S n, tLambda na sA sB domain _ body =>
      tProd na sA sB domain (fixture_type n body)
  | _, _ => nat_type
  end.
Definition test_definition body : def sort term :=
  {| dname := test_name; dtype := fixture_type 1 body; dbody := body; rarg := 0; dsort := test_sort |}.
Definition direct_body := test_lambda (test_case (tRel 0) (test_app (tRel 2) (tRel 0))).

Example direct_call_accepted : check_fix_shape test_env [test_definition direct_body] = true.
Proof. reflexivity. Qed.

Example empty_block_rejected : check_fix_shape test_env [] = false.
Proof. reflexivity. Qed.

(** The raw guard does not enforce one function per inductive component. *)
Example duplicated_component_rejected :
  check_fix_shape test_env [test_definition direct_body; test_definition direct_body] = false.
Proof. reflexivity. Qed.

Example insufficient_lambdas_rejected :
  check_fix_shape test_env [test_definition (test_case (tRel 0) test_zero)] = false.
Proof. reflexivity. Qed.

Example wrong_scrutinee_rejected :
  check_fix_shape test_env [test_definition (test_lambda (test_case (tRel 1) test_zero))] = false.
Proof. reflexivity. Qed.

Example missing_field_metadata_rejected :
  check_fix_shape empty_global_env [test_definition direct_body] = false.
Proof. reflexivity. Qed.

Example further_descent_rejected :
  check_fix_shape test_env [test_definition
    (test_lambda (test_case (tRel 0)
      (test_case (tRel 0) (test_app (tRel 3) (tRel 0)))))] = false.
Proof. reflexivity. Qed.

(** Binder shifts retain the initial field's induction hypothesis. *)
Example branch_lambda_accepted :
  check_fix_shape test_env [test_definition
    (test_lambda (test_case (tRel 0)
      (test_lambda (test_app (tRel 3) (tRel 1)))))] = true.
Proof. reflexivity. Qed.

(** Replacing ignored caches cannot alter acceptance. *)
Example cache_change_accepted :
  check_fix_shape test_env [test_definition
    (tLambda test_name Sort.type1 Sort.type1 nat_type (tRel 87)
      (test_case (tRel 0) (test_app (tRel 2) (tRel 0))))] = true.
Proof. reflexivity. Qed.

Example field_count_mismatch_rejected :
  check_fix_shape test_env [test_definition
    (test_lambda
      (tCase {| ci_ind := nat_ind; ci_npar := 0; ci_relevance := Relevant |}
        {| puinst := Instance.empty; psort := test_sort; pparams := []; pindices := [];
           pcontext := [vass test_name test_sort nat_type]; preturn := nat_type |}
        (tRel 0)
        [{| bcontext := []; bbody := test_zero |};
         {| bcontext := [vass test_name test_sort nat_type; vass test_name test_sort nat_type];
            bbody := test_app (tRel 3) (tRel 0) |}]))] = false.
Proof. reflexivity. Qed.

Example projection_descent_rejected :
  check_fix_shape test_env [test_definition
    (test_lambda (test_case (tRel 0)
      (test_app (tRel 2)
        (tProj {| proj_ind := nat_ind; proj_npars := 0; proj_arg := 0 |}
          Instance.empty [] test_sort (tRel 0)))))] = false.
Proof. reflexivity. Qed.

Example structural_position_missing_rejected :
  check_fix_shape test_env
    [{| dname := test_name; dtype := nat_type; dbody := direct_body;
        rarg := 1; dsort := test_sort |}] = false.
Proof. reflexivity. Qed.

Example preceding_let_rejected :
  check_fix_shape test_env [test_definition
    (test_lambda (tLetIn test_name test_sort test_zero nat_type
      (test_case (tRel 1) (test_app (tRel 3) (tRel 0))) nat_type))] = false.
Proof. reflexivity. Qed.

Definition fixed_prefix_definition parameter : def sort term :=
  {| dname := test_name; dtype := tProd test_name test_sort test_sort nat_type
       (tProd test_name test_sort test_sort nat_type nat_type);
     rarg := 1; dsort := test_sort;
     dbody := test_lambda (test_lambda (test_case (tRel 0)
       (test_lambda (test_app (test_app (tRel 4) parameter) (tRel 1))))) |}.

(** The original fixed argument is found under both a branch binder and a lambda. *)
Example shifted_fixed_prefix_accepted :
  check_fix_shape test_env [fixed_prefix_definition (tRel 3)] = true.
Proof. reflexivity. Qed.

Example different_local_prefix_rejected :
  check_fix_shape test_env [fixed_prefix_definition (tRel 0)] = false.
Proof. reflexivity. Qed.

Definition mutual_cross_body callee :=
  test_lambda (test_case (tRel 0) (test_app (tRel callee) (tRel 0))).

Example mutual_cross_calls_duplicate_component_rejected :
  check_fix_shape test_env
    [test_definition (mutual_cross_body 2);
     test_definition (mutual_cross_body 3)] = false.
Proof. reflexivity. Qed.

Example mutual_unguarded_component_rejected :
  check_fix_shape test_env
    [test_definition (mutual_cross_body 2);
     test_definition (test_lambda (test_case (tRel 0)
       (test_app (tRel 3) (tRel 1))))] = false.
Proof. reflexivity. Qed.

(** Each call uses its callee's structural position, not its caller's. *)
Definition mutual_different_positions : mfixpoint :=
  [test_definition (test_lambda (test_case (tRel 0)
     (test_app (test_app (tRel 2) (tRel 1)) (tRel 0))));
   {| dname := test_name; dtype := nat_type; rarg := 1; dsort := test_sort;
      dbody := test_lambda (test_lambda (test_case (tRel 0)
        (test_app (tRel 4) (tRel 0)))) |}].

Example mutual_extra_prefix_rejected :
  check_fix_shape test_env mutual_different_positions = false.
Proof. reflexivity. Qed.

Module IndexedPrefix.

Definition indexed_name : kername := (MPfile ["PremGuardTests"], "indexed").
Definition indexed_ind := mkInd indexed_name 0.
Definition indexed_type args := tInd indexed_ind Instance.empty args.
Definition index_decl := vass test_name test_sort nat_type.
Definition indexed_body nindices constructors : one_inductive_body :=
  {| ind_name := "indexed"; ind_indices := repeat index_decl nindices;
     ind_sort := test_sort; ind_type := test_dummy; ind_type_sort := Sort.type1;
     ind_kelim := Some IntoAny; ind_relevance := Relevant;
     ind_ctors := constructors; ind_projs := [] |}.
Definition indexed_block nindices constructors : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0;
     ind_params := []; ind_bodies := [indexed_body nindices constructors];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition indexed_environment block : global_env_ext :=
  ({| universes := ContextSet.empty;
      declarations := [(indexed_name, InductiveDecl block); (nat_name, InductiveDecl nat_block)];
      retroknowledge := Retroknowledge.empty |}, Monomorphic_ctx).
Definition indexed_case arguments branches :=
  tCase {| ci_ind := indexed_ind; ci_npar := 0; ci_relevance := Relevant |}
    {| puinst := Instance.empty; psort := test_sort; pparams := []; pindices := arguments;
       pcontext := [vass test_name test_sort (indexed_type arguments)]; preturn := nat_type |}
    (tRel 0) branches.
Definition indexed_lambda arguments body :=
  tLambda test_name test_sort test_sort (indexed_type arguments) nat_type body.
Definition indexed_definition arg body : def sort term :=
  {| dname := test_name; dtype := fixture_type (S arg) body; dbody := body;
     rarg := arg; dsort := test_sort |}.
Definition child_context :=
  [vass test_name test_sort (indexed_type [tRel 0]); index_decl].
Definition vector_block := indexed_block 1
  [test_ctor "nil" []; test_ctor "cons" child_context].
Definition vector_environment := indexed_environment vector_block.
Definition vector_case call := indexed_case [tRel 1]
  [{| bcontext := []; bbody := test_zero |};
   {| bcontext := child_context; bbody := call |}].

(** The recursive index is the constructor's field, rather than the original
    index of the scrutinee. It is not part of the fixed prefix. *)
Example changing_index_accepted :
  check_fix_shape vector_environment
    [indexed_definition 1 (test_lambda (indexed_lambda [tRel 0]
      (vector_case (test_app (test_app (tRel 4) (tRel 1)) (tRel 0)))))] = true.
Proof. reflexivity. Qed.

Definition fixed_vector_function parameter :=
  indexed_definition 2 (test_lambda (test_lambda (indexed_lambda [tRel 0]
    (vector_case (test_app (test_app (test_app (tRel 5) parameter) (tRel 1)) (tRel 0)))))).

Example unchanged_fixed_prefix_with_changing_index_accepted :
  check_fix_shape vector_environment [fixed_vector_function (tRel 4)] = true.
Proof. reflexivity. Qed.

Example changed_fixed_prefix_with_changing_index_rejected :
  check_fix_shape vector_environment [fixed_vector_function test_zero] = false.
Proof. reflexivity. Qed.

Definition two_indices_function arguments :=
  indexed_definition 2 (test_lambda (test_lambda
    (indexed_lambda arguments (indexed_case [tRel 2; tRel 1] [])))).
Definition empty_two_indices_block := indexed_block 2 [].
Definition empty_two_indices_environment := indexed_environment empty_two_indices_block.

Example two_indices_in_declaration_order_accepted :
  check_fix_shape empty_two_indices_environment [two_indices_function [tRel 1; tRel 0]] = true.
Proof. reflexivity. Qed.

Example reordered_varying_indices_rejected :
  check_fix_shape empty_two_indices_environment [two_indices_function [tRel 0; tRel 1]] = false.
Proof. reflexivity. Qed.

Example missing_varying_index_rejected :
  check_fix_shape empty_two_indices_environment [two_indices_function [tRel 0]] = false.
Proof. reflexivity. Qed.

Example incomplete_varying_telescope_rejected :
  check_fix_shape empty_two_indices_environment
    [indexed_definition 1 (test_lambda
      (indexed_lambda [tRel 0; tRel 1] (indexed_case [tRel 1; tRel 2] [])))] = false.
Proof. reflexivity. Qed.

Example varying_prefix_let_rejected :
  check_fix_shape vector_environment
    [indexed_definition 1 (tLetIn test_name test_sort test_zero nat_type
      (indexed_lambda [tRel 0] (vector_case test_zero)) nat_type)] = false.
Proof. reflexivity. Qed.

(** Empty completed inductives are distinct from temporary arities. *)
Example temporary_arities_rejected :
  check_fix_shape (indexed_environment (arities_decl empty_two_indices_block))
    [two_indices_function [tRel 1; tRel 0]] = false.
Proof. reflexivity. Qed.

End IndexedPrefix.

(** A later component's failed classification rejects the entire block. *)
Example later_prefix_classification_failure_rejected :
  check_fix_shape test_env
    [test_definition direct_body;
     test_definition (test_case (tRel 0) test_zero)] = false.
Proof. reflexivity. Qed.

Example duplicated_varying_indices_rejected :
  check_fix_shape IndexedPrefix.empty_two_indices_environment
    [IndexedPrefix.two_indices_function [tRel 0; tRel 0]] = false.
Proof. reflexivity. Qed.

Example structural_domain_case_mismatch_rejected :
  check_fix_shape IndexedPrefix.empty_two_indices_environment
    [test_definition (test_lambda (IndexedPrefix.indexed_case [] []))] = false.
Proof. reflexivity. Qed.

(** A fixed argument can be captured in the surrounding context. *)
Example captured_argument_accepted :
  check_fix_shape test_env
    [test_definition (test_lambda (test_case (tRel 0)
      (test_app (tRel 3) (test_app (tRel 2) (tRel 0)))))] = true.
Proof. reflexivity. Qed.

(** The structural lambda must be followed immediately by its match. *)
Example extra_lambda_before_match_rejected :
  check_fix_shape test_env [test_definition
    (test_lambda (test_lambda (test_case (tRel 1) test_zero)))] = false.
Proof. reflexivity. Qed.

Example application_before_match_rejected :
  check_fix_shape test_env [test_definition
    (test_lambda (test_app (test_case (tRel 0) test_zero) test_zero))] = false.
Proof. reflexivity. Qed.

Module MutualLayout.
Definition kn : kername := (MPfile ["PremGuardTests"], "mutual").
Definition component : one_inductive_body :=
  {| ind_name := "empty"; ind_indices := []; ind_sort := test_sort;
     ind_type := test_dummy; ind_type_sort := Sort.type1;
     ind_kelim := Some IntoAny; ind_relevance := Relevant;
     ind_ctors := []; ind_projs := [] |}.
Definition block npars : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := npars; ind_npars_rec := npars;
     ind_params := repeat (vass test_name test_sort test_dummy) npars;
     ind_bodies := [component; component];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition environment npars : global_env_ext :=
  ({| universes := ContextSet.empty; declarations := [(kn, InductiveDecl (block npars))];
      retroknowledge := Retroknowledge.empty |}, Monomorphic_ctx).
Definition definition i u uniform : def sort term :=
  let domain := tInd (mkInd kn i) u uniform in
  {| dname := test_name; dtype := tProd test_name test_sort test_sort domain nat_type;
     dbody := tLambda test_name test_sort test_sort domain nat_type
       (tCase {| ci_ind := mkInd kn i; ci_npar := #|uniform|; ci_relevance := Relevant |}
         {| puinst := u; psort := test_sort; pparams := uniform; pindices := [];
            pcontext := [vass test_name test_sort domain]; preturn := nat_type |}
         (tRel 0) []);
     rarg := 0; dsort := test_sort |}.
Definition empty_definition i := definition i Instance.empty [].
Example complete_block_accepted :
  check_fix_shape (environment 0) [empty_definition 0; empty_definition 1] = true.
Proof. reflexivity. Qed.
Example missing_component_rejected :
  check_fix_shape (environment 0) [empty_definition 0] = false.
Proof. reflexivity. Qed.
Example repeated_component_rejected :
  check_fix_shape (environment 0) [empty_definition 0; empty_definition 0] = false.
Proof. reflexivity. Qed.
Example reordered_components_rejected :
  check_fix_shape (environment 0) [empty_definition 1; empty_definition 0] = false.
Proof. reflexivity. Qed.
Definition uniform_left :=
  tLambda (mkBindAnn (nNamed "left") Relevant) test_sort test_sort nat_type nat_type (tRel 0).
Definition uniform_right :=
  tLambda (mkBindAnn (nNamed "right") Relevant) Sort.type1 Sort.type1 nat_type test_dummy (tRel 0).
Example uniform_names_and_annotations_ignored :
  check_fix_shape (environment 1)
    [definition 0 Instance.empty [uniform_left]; definition 1 Instance.empty [uniform_right]] = true.
Proof. reflexivity. Qed.
Example different_uniform_arguments_rejected :
  check_fix_shape (environment 1)
    [definition 0 Instance.empty [test_zero]; definition 1 Instance.empty [nat_type]] = false.
Proof. reflexivity. Qed.
Example different_universe_instances_rejected :
  check_fix_shape (environment 0)
    [definition 0 Instance.empty [];
     definition 1 [Universe.make LevelExpr.set] []] = false.
Proof. reflexivity. Qed.
Example result_sort_annotations_ignored :
  check_fix_shape (environment 0)
    [empty_definition 0;
     {| dname := test_name;
        dtype := tProd test_name test_sort Sort.type1
          (tInd (mkInd kn 1) Instance.empty []) nat_type;
        dbody := (empty_definition 1).(dbody); rarg := 0; dsort := Sort.type1 |}] = true.
Proof. reflexivity. Qed.
End MutualLayout.

Module ApplicationRepresentations.
Definition indexed_source domain : def sort term :=
  {| dname := test_name; rarg := 2; dsort := test_sort;
     dtype := tProd test_name test_sort test_sort nat_type
       (tProd test_name test_sort test_sort nat_type
         (tProd test_name test_sort test_sort domain nat_type));
     dbody := (IndexedPrefix.two_indices_function [tRel 1; tRel 0]).(dbody) |}.
Definition explicit_domain :=
  test_app (test_app (IndexedPrefix.indexed_type []) (tRel 1)) (tRel 0).
Example nested_domain_applications_accepted :
  check_fix_shape IndexedPrefix.empty_two_indices_environment
    [indexed_source explicit_domain] = true.
Proof. reflexivity. Qed.

Example partially_saturated_domain_application_accepted :
  check_fix_shape IndexedPrefix.empty_two_indices_environment
    [indexed_source (test_app (IndexedPrefix.indexed_type [tRel 1]) (tRel 0))] = true.
Proof. reflexivity. Qed.

Definition uniform_saturated :=
  tLambda test_name test_sort test_sort nat_type test_dummy
    (tInd nat_ind Instance.empty
      [tConstruct nat_ind 1 Instance.empty [test_zero]; test_zero]).
Definition uniform_explicit :=
  tLambda test_name test_sort test_sort nat_type test_dummy
    (test_app
      (test_app nat_type (test_app (tConstruct nat_ind 1 Instance.empty []) test_zero))
      test_zero).
Example uniform_comparison_expects_saturated_application_nodes :
  check_fix_shape (MutualLayout.environment 1)
    [MutualLayout.definition 0 Instance.empty [uniform_saturated];
     MutualLayout.definition 1 Instance.empty [uniform_explicit]] = false.
Proof. reflexivity. Qed.

Definition source_with_domain domain : def sort term :=
  {| dname := test_name; rarg := 0; dsort := test_sort;
     dtype := tProd test_name test_sort test_sort domain nat_type;
     dbody := direct_body |}.
Example beta_domain_head_rejected :
  check_fix_shape test_env [source_with_domain
    (test_app (test_lambda nat_type) test_zero)] = false.
Proof. reflexivity. Qed.
Example let_domain_head_rejected :
  check_fix_shape test_env [source_with_domain
    (tLetIn test_name test_sort nat_type test_dummy (tRel 0) test_dummy)] = false.
Proof. reflexivity. Qed.
Example alias_domain_head_rejected :
  check_fix_shape test_env [source_with_domain
    (tConst (MPfile ["PremGuardTests"], "NatAlias") Instance.empty)] = false.
Proof. reflexivity. Qed.
Example identity_applied_index_rejected :
  check_fix_shape IndexedPrefix.empty_two_indices_environment
    [indexed_source (IndexedPrefix.indexed_type
      [test_app (tConst (MPfile ["PremGuardTests"], "id") Instance.empty) (tRel 1); tRel 0])] = false.
Proof. reflexivity. Qed.
End ApplicationRepresentations.

Module CaseIndices.
Definition with_indices indices t :=
  match t with
  | tCase ci p value branches =>
    tCase ci {| puinst := p.(puinst); psort := p.(psort);
      pparams := p.(pparams); pindices := indices; pcontext := p.(pcontext);
      preturn := p.(preturn) |} value branches
  | _ => t
  end.
Definition initial index := test_definition
  (test_lambda (with_indices [index] (test_case (tRel 0) test_zero))).
Definition nested index := test_definition (test_lambda (test_case (tRel 0)
  (with_indices [index] (test_case (tRel 0) test_zero)))).
Example initial_recursive_index_rejected :
  check_fix_shape test_env [initial (tRel 1)] = false.
Proof. reflexivity. Qed.
Example nested_recursive_index_rejected :
  check_fix_shape test_env [nested (tRel 2)] = false.
Proof. reflexivity. Qed.
Example nested_guarded_index_accepted :
  check_fix_shape test_env [nested (test_app (tRel 2) (tRel 0))] = true.
Proof. reflexivity. Qed.
Example ordinary_index_accepted : check_fix_shape test_env [initial test_zero] = true.
Proof. reflexivity. Qed.
End CaseIndices.

Module AnnotationChecks.

Definition changed_match_sort (body : term) : term :=
  match body with
  | tCase ci p value branches =>
    tCase ci {| puinst := p.(puinst); psort := sProp;
      pparams := p.(pparams); pindices := p.(pindices);
      pcontext := p.(pcontext); preturn := p.(preturn) |} value branches
  | _ => body
  end.

Example direct_call_passes_both_checks :
  check_fix test_env [] [test_definition direct_body] = true.
Proof. reflexivity. Qed.

Example shifted_fixed_argument_passes_annotated_check :
  check_fix test_env [] [fixed_prefix_definition (tRel 3)] = true.
Proof. reflexivity. Qed.

Example different_fixed_argument_fails_full_check :
  check_fix test_env [] [fixed_prefix_definition (tRel 0)] = false.
Proof. reflexivity. Qed.

Definition fixed_family_arity :=
  tProd test_name test_sort Sort.type1 nat_type test_dummy.

Definition two_fixed_arguments first second (wrap_call : term -> term) : def sort term :=
  let recursive_type := tProd test_name test_sort test_sort nat_type nat_type in
  let after_first := tProd test_name Sort.type1 test_sort fixed_family_arity recursive_type in
  let call := test_app
    (tApp test_name Sort.type1 test_sort fixed_family_arity recursive_type
      (tApp test_name Sort.type1 test_sort test_dummy after_first (tRel 4) first) second)
    (tRel 0) in
  {| dname := test_name; dsort := Sort.type1; rarg := 2;
     dtype := tProd test_name Sort.type1 test_sort test_dummy after_first;
     dbody := tLambda test_name Sort.type1 test_sort test_dummy after_first
       (tLambda test_name Sort.type1 test_sort fixed_family_arity recursive_type
         (test_lambda (test_case (tRel 0) (wrap_call call)))) |}.

Example two_literal_fixed_arguments_accepted :
  check_fix test_env [] [two_fixed_arguments (tRel 3) (tRel 2) id] = true.
Proof. reflexivity. Qed.

Example sort_lift_on_fixed_argument_rejected :
  let defs := [two_fixed_arguments (tUp test_sort test_sort (tRel 3)) (tRel 2) id] in
  check_fix_shape test_env defs = true /\
  check_fix test_env [] defs = false.
Proof. split; reflexivity. Qed.

Example arity_lift_on_second_fixed_argument_rejected :
  let defs := [two_fixed_arguments (tRel 3) (tUpA fixed_family_arity test_sort (tRel 2)) id] in
  check_fix_shape test_env defs = true /\
  check_fix test_env [] defs = false.
Proof. split; reflexivity. Qed.

Example lift_around_call_with_fixed_arguments_accepted :
  check_fix test_env [] [two_fixed_arguments (tRel 3) (tRel 2) (tUp test_sort test_sort)] = true.
Proof. reflexivity. Qed.

(** The skeleton still recognizes the recursion. The annotated checker
    rejects wrappers on the part of the body used to extract methods. *)
Definition rejected_entry (d : def sort term) :=
  check_fix_shape test_env [d] = true /\ check_fix test_env [] [d] = false.

Example lift_around_fixpoint_body_rejected :
  let d := test_definition direct_body in
  rejected_entry (map_def id (tUpA d.(dtype) test_sort) d).
Proof. split; reflexivity. Qed.

Example lift_between_initial_lambdas_rejected :
  let inner := test_lambda
    (test_case (tRel 0) (test_app (test_app (tRel 3) (tRel 2)) (tRel 0))) in
  let body := test_lambda inner in
  let d := {| dname := test_name; dtype := fixture_type 2 body;
              dbody := body; rarg := 1; dsort := test_sort |} in
  rejected_entry (map_def id (fun _ =>
    test_lambda (tUpA (fixture_type 1 inner) test_sort inner)) d).
Proof. split; reflexivity. Qed.

Example lift_around_entry_match_rejected :
  let body := test_lambda (tUp test_sort test_sort
    (test_case (tRel 0) (test_app (tRel 2) (tRel 0)))) in
  rejected_entry (test_definition body).
Proof. split; reflexivity. Qed.

Example lift_on_entry_scrutinee_rejected :
  let body := test_lambda
    (test_case (tUp test_sort test_sort (tRel 0)) (test_app (tRel 2) (tRel 0))) in
  rejected_entry (test_definition body).
Proof. split; reflexivity. Qed.

Example lift_on_declared_type_accepted :
  let d := test_definition direct_body in
  check_fix test_env [] [map_def (tUp test_sort Sort.type1) id d] = true.
Proof. reflexivity. Qed.

Example match_sort_mutation_preserves_shape :
  let d := test_definition (test_lambda
    (changed_match_sort (test_case (tRel 0) (test_app (tRel 2) (tRel 0))))) in
  check_fix_shape test_env [d] = true /\
  check_fix_annotations test_env [d] = false.
Proof. split; reflexivity. Qed.

Example recursive_application_sort_mutation_preserves_shape :
  let call := tApp test_name test_sort sProp nat_type nat_type (tRel 2) (tRel 0) in
  let d := test_definition (test_lambda (test_case (tRel 0) call)) in
  check_fix_shape test_env [d] = true /\
  check_fix_annotations test_env [d] = false.
Proof. split; reflexivity. Qed.

Example recursive_reference_in_application_annotation :
  let call := tApp test_name test_sort test_sort (tRel 2) nat_type (tRel 2) (tRel 0) in
  let defs := [test_definition (test_lambda (test_case (tRel 0) call))] in
  check_fix_shape test_env defs = true /\ check_fix test_env [] defs = false.
Proof. split; reflexivity. Qed.

Example recursive_reference_in_lambda_codomain :
  let body := tLambda test_name test_sort test_sort nat_type (tRel 1)
    (test_case (tRel 0) (test_app (tRel 2) (tRel 0))) in
  fixpoint_annotations_free [test_definition body] = false.
Proof. reflexivity. Qed.

Example mixed_informative_result_sorts :
  let d := test_definition direct_body in
  let d' := map_def (fun _ => tProd test_name test_sort Sort.type1 nat_type nat_type) id d in
  check_common_result_sort [d; d] = true /\ check_common_result_sort [d; d'] = false.
Proof. split; reflexivity. Qed.

Module MutualFixedArguments.
Module Fixtures := PCUICFixElimGuardTests.

Definition mutual_name : kername := (MPfile ["PremGuardTests"], "mutual_fixed").
Definition member_type member := tInd (mkInd mutual_name member) [] [].
Definition member_field member := vass test_name test_sort (member_type member).
Definition mutual_block := Fixtures.make_block []
  [Fixtures.make_component "left" [] [test_ctor "step_left" [member_field 1]];
   Fixtures.make_component "right" [] [test_ctor "step_right" [member_field 0]]].
Definition mutual_env := Fixtures.make_environment
  [(mutual_name, InductiveDecl mutual_block); (nat_name, InductiveDecl nat_block)].

Definition mutual_definition member child callee fixed : def sort term :=
  let ty := member_type member in
  let child_type := member_type child in
  let result := tProd test_name test_sort test_sort ty nat_type in
  let callee_type := tProd test_name test_sort test_sort child_type nat_type in
  let call := tApp test_name test_sort test_sort child_type nat_type
    (tApp test_name Sort.type1 test_sort test_dummy callee_type (tRel callee) fixed)
    (tRel 0) in
  let body := tCase
    {| ci_ind := mkInd mutual_name member; ci_npar := 0; ci_relevance := Relevant |}
    {| puinst := []; psort := test_sort; pparams := []; pindices := [];
       pcontext := [member_field member]; preturn := nat_type |}
    (tRel 0) [{| bcontext := [member_field child]; bbody := call |}] in
  {| dname := test_name; dsort := Sort.type1; rarg := 1;
     dtype := tProd test_name Sort.type1 test_sort test_dummy result;
     dbody := tLambda test_name Sort.type1 test_sort test_dummy result
       (tLambda test_name test_sort test_sort ty nat_type body) |}.

Example literal_fixed_arguments_in_mutual_calls_accepted :
  let defs := [mutual_definition 0 1 3 (tRel 2); mutual_definition 1 0 4 (tRel 2)] in
  check_fix mutual_env [] defs = true.
Proof. reflexivity. Qed.

Example lifted_fixed_argument_in_mutual_call_rejected :
  let defs := [mutual_definition 0 1 3 (tRel 2);
               mutual_definition 1 0 4 (tUp test_sort test_sort (tRel 2))] in
  check_fix_shape mutual_env defs = true /\
  check_fix mutual_env [] defs = false.
Proof. split; reflexivity. Qed.
End MutualFixedArguments.

End AnnotationChecks.

(** * Guard acceptance for generated eliminators *)
Module GeneratedEliminatorTests.
Module Fixtures := PCUICFixElimGuardTests.
Module Generation := PCUICSyntacticPositivityEliminatorsTests.
Module Prem := PCUICFixPremGuard.

Definition check_generated (Σ : global_env_ext) mib kn s : option bool :=
  option_map (fun defs =>
    Prem.check_fix Σ [] defs)
    (gen_elim_block mib kn [] s).

Example generated_nat_informative :
  check_generated Fixtures.test_env Fixtures.nat_block Fixtures.nat_name Sort.type0 = Some true.
Proof. vm_compute. reflexivity. Qed.

Example generated_nat_propositional :
  check_generated Fixtures.test_env Fixtures.nat_block Fixtures.nat_name Sort.sProp = Some true.
Proof. vm_compute. reflexivity. Qed.

Example generated_indexed :
  check_generated Fixtures.indexed_env Fixtures.indexed_block Fixtures.indexed_name Sort.type0 = Some true.
Proof. vm_compute. reflexivity. Qed.

Example generated_mutual :
  check_generated Fixtures.mutual_env Fixtures.mutual_block Fixtures.mutual_name Sort.type0 = Some true.
Proof. vm_compute. reflexivity. Qed.

Example generated_parameterized :
  let mib := Generation.CaseCaches.mib in
  let kn := Generation.CaseCaches.ind.(inductive_mind) in
  check_generated (Fixtures.make_environment [(kn, InductiveDecl mib)]) mib kn Sort.type0 = Some true.
Proof. vm_compute. reflexivity. Qed.

(** The recursive call applies a function-valued field under both a
    lambda and a local definition before passing it as the major argument. *)
Example generated_functional_field :
  let mib := Generation.IndexedRecursiveArgument.mib in
  let kn := Generation.IndexedRecursiveArgument.kn in
  check_generated (Fixtures.make_environment [(kn, InductiveDecl mib)]) mib kn Sort.type0 = Some true.
Proof. vm_compute. reflexivity. Qed.

Definition change_outer_app_sort (s : sort) (t : term) : term :=
  match t with
  | tApp na sA _ A B f arg => tApp na sA s A B f arg
  | _ => t
  end.

Definition nat_wrong_recursive_sort : mfixpoint :=
  Fixtures.change_nat_successor (fun body =>
    match body with
    | tApp na sA sB A B method ih =>
        tApp na sA sB A B method (change_outer_app_sort Sort.sProp ih)
    | _ => body
    end).

Example recursive_application_sort_checked_separately :
  let Σ := Fixtures.test_env.1 in
  Prem.check_fix_shape Σ nat_wrong_recursive_sort = true /\
  Prem.check_fix_annotations Σ nat_wrong_recursive_sort = false.
Proof. vm_compute. repeat split; reflexivity. Qed.
End GeneratedEliminatorTests.

(** * Eliminator encoding *)
Module EncodingTests.
Import PCUICPremGuardToElimGuard.
Module PE := PCUICPremGuardToElimGuard.
Definition encoding_succeeded {A} (result : option A) : bool :=
  match result with Some _ => true | None => false end.

Definition nat_function_type :=
  tProd test_name test_sort test_sort nat_type nat_type.
Definition nat_function body : def sort term :=
  {| dname := test_name; dtype := nat_function_type; dbody := body;
     rarg := 0; dsort := test_sort |}.

Definition direct_encoding := PE.encode_fix test_env [nat_function direct_body] 0.
Example declared_function_encoded : encoding_succeeded direct_encoding = true.
Proof. reflexivity. Qed.

Definition fixed_function : def sort term :=
  {| dname := test_name;
     dtype := tProd test_name test_sort test_sort nat_type nat_function_type;
     dbody := test_lambda (test_lambda (test_case (tRel 0)
       (test_app (test_app (tRel 3) (tRel 2)) (tRel 0))));
     rarg := 1; dsort := test_sort |}.

Example fixed_prefix_is_abstracted :
  match PE.encode_fix test_env [fixed_function] 0 with
  | Some (tLambda _ _ _ _ _ body as encoded) =>
      closedn 0 encoded && eqb body (lift0 1 (match direct_encoding with Some t => t | None => test_zero end))
  | _ => false
  end = true.
Proof. reflexivity. Qed.

Example exchange_two_fixed_and_two_recursive_binders :
  map (PE.exchange_fixed_arguments 2 2 1) (map tRel (seq 0 6)) =
  map tRel [0; 3; 4; 1; 2; 5].
Proof. reflexivity. Qed.

Definition check_generated_encoding Σ mib kn s focus :=
  match gen_elim_block mib kn [] s with
  | Some defs =>
      match PE.encode_fix Σ defs focus with
      | Some (tLambda _ _ _ _ _ _ as encoded) => closedn 0 encoded
      | _ => false
      end
  | None => false
  end.

Module EncodingFixtures := GeneratedEliminatorTests.Fixtures.

Example fixed_arguments_with_varying_index :
  check_generated_encoding EncodingFixtures.indexed_env EncodingFixtures.indexed_block
    EncodingFixtures.indexed_name Sort.type0 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example mutual_recursion_with_fixed_arguments :
  check_generated_encoding EncodingFixtures.mutual_env EncodingFixtures.mutual_block
    EncodingFixtures.mutual_name Sort.type0 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example uniform_parameter_depends_on_fixed_prefix :
  let mib := GeneratedEliminatorTests.Generation.CaseCaches.mib in
  let kn := GeneratedEliminatorTests.Generation.CaseCaches.ind.(inductive_mind) in
  check_generated_encoding (EncodingFixtures.make_environment [(kn, InductiveDecl mib)])
    mib kn Sort.type0 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example recursive_function_field_with_fixed_arguments :
  let mib := GeneratedEliminatorTests.Generation.IndexedRecursiveArgument.mib in
  let kn := GeneratedEliminatorTests.Generation.IndexedRecursiveArgument.kn in
  check_generated_encoding (EncodingFixtures.make_environment [(kn, InductiveDecl mib)])
    mib kn Sort.type0 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example propositional_eliminator_with_fixed_arguments :
  check_generated_encoding EncodingFixtures.test_env EncodingFixtures.nat_block
    EncodingFixtures.nat_name Sort.sProp 0 = true.
Proof. vm_compute. reflexivity. Qed.

Definition dependent_fixed_prefix :=
  let ty := tProd test_name Sort.type1 test_sort (tSort test_sort)
    (tProd test_name test_sort test_sort (tRel 0)
      (tProd test_name test_sort test_sort nat_type (tRel 2))) in
  let body := tLambda test_name Sort.type1 test_sort (tSort test_sort)
    (tProd test_name test_sort test_sort (tRel 0) (tProd test_name test_sort test_sort nat_type (tRel 2)))
    (tLambda test_name test_sort test_sort (tRel 0) (tProd test_name test_sort test_sort nat_type (tRel 2))
      (tLambda test_name test_sort test_sort nat_type (tRel 2)
        (match test_case (tRel 0) (tRel 2) with
         | tCase ci p value _ =>
           tCase ci {| puinst := p.(puinst); psort := p.(psort); pparams := [];
             pindices := []; pcontext := p.(pcontext); preturn := tRel 3 |} value
             [{| bcontext := []; bbody := tRel 1 |};
              {| bcontext := [vass test_name test_sort nat_type]; bbody := tRel 2 |}]
         | t => t
         end))) in
  {| dname := test_name; dsort := test_sort; dtype := ty; rarg := 2; dbody := body |}.

Example dependent_fixed_arguments_and_result :
  match PE.encode_fix test_env [dependent_fixed_prefix] 0 with
  | Some (tLambda _ _ _ _ _ (tLambda _ _ _ (tRel 0) _ encoded) as whole) =>
    let '(_, args) := decompose_app encoded in
    closedn 0 whole &&
    match map aa_arg args with
    | [tLambda _ _ _ _ _ (tRel 2); tRel 0; tLambda _ _ _ _ _ (tLambda _ _ _ _ _ (tRel 2))] => true
    | _ => false
    end
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** The fixed value is an ambient variable, outside the recursive block. *)
Definition function_capturing (zero_branch : term) : def sort term :=
  {| dname := test_name; dtype := nat_function_type; rarg := 0; dsort := test_sort;
     dbody := test_lambda
       (tCase {| ci_ind := nat_ind; ci_npar := 0; ci_relevance := Relevant |}
         {| puinst := Instance.empty; psort := test_sort; pparams := []; pindices := [];
            pcontext := [vass test_name test_sort nat_type]; preturn := nat_type |}
         (tRel 0)
         [{| bcontext := []; bbody := zero_branch |};
          {| bcontext := [vass test_name test_sort nat_type];
             bbody := test_app (tRel 2) (tRel 0) |}]) |}.
Definition captured_function := function_capturing (tRel 2).

Example captured_ambient_function_encoded :
  encoding_succeeded (PE.encode_fix test_env [captured_function] 0) = true.
Proof. reflexivity. Qed.

Example encoding_respects_ambient_lifting_on_captured_argument :
  PE.encode_fix test_env [map_def (lift0 1) (lift 1 1) captured_function] 0 =
  option_map (lift0 1) (PE.encode_fix test_env [captured_function] 0).
Proof. vm_compute. reflexivity. Qed.

Example encoding_respects_debruijn_lift_at_nonzero_cutoff :
  let captured := function_capturing (test_app (tRel 3) (tRel 2)) in
  PE.encode_fix test_env [map_def (lift 2 1) (lift 2 2) captured] 0 =
  option_map (lift 2 1) (PE.encode_fix test_env [captured] 0).
Proof. vm_compute. reflexivity. Qed.

Example encoding_respects_ambient_substitution_on_captured_argument :
  PE.encode_fix test_env
    [map_def (subst0 [test_zero]) (subst [test_zero] 1) captured_function] 0 =
  option_map (subst0 [test_zero]) (PE.encode_fix test_env [captured_function] 0).
Proof. vm_compute. reflexivity. Qed.

(** The residual function type need not expose its product. Branch-local
    lambdas and trailing applications retain their source annotations. *)
Definition opaque_result_type := tConst (MPfile ["EncodingTests"], "NatFun") Instance.empty.
Definition opaque_result_function : def sort term :=
  {| dname := test_name;
     dtype := tProd test_name test_sort test_sort nat_type opaque_result_type;
     rarg := 0; dsort := test_sort;
     dbody := test_lambda
       (tCase {| ci_ind := nat_ind; ci_npar := 0; ci_relevance := Relevant |}
         {| puinst := Instance.empty; psort := test_sort; pparams := []; pindices := [];
            pcontext := [vass test_name test_sort nat_type]; preturn := opaque_result_type |}
         (tRel 0)
         [{| bcontext := []; bbody := test_lambda (tRel 0) |};
          {| bcontext := [vass test_name test_sort nat_type];
             bbody := test_lambda (test_app (test_app (tRel 3) (tRel 1)) (tRel 0)) |}]) |}.
Example opaque_function_result_encoded :
  encoding_succeeded (PE.encode_fix test_env [opaque_result_function] 0) = true.
Proof. reflexivity. Qed.

Example before_match_lambda_rejected_encoding :
  PE.encode_fix test_env [nat_function
    (test_lambda (test_lambda (test_case (tRel 1) test_zero)))] 0 = None.
Proof. reflexivity. Qed.

Example empty_encoding : encode_fix test_env [] 0 = None.
Proof. reflexivity. Qed.

Example invalid_focus : encode_fix test_env [nat_function direct_body] 1 = None.
Proof. reflexivity. Qed.

Example annotated_uniform_preserved :
  let d := MutualLayout.definition 0 [] [MutualLayout.uniform_left] in
  option_map (fun inputs => inputs.1.2)
    (recover_encoding_inputs (MutualLayout.environment 1) [d]) =
  Some [MutualLayout.uniform_left].
Proof. vm_compute. reflexivity. Qed.
End EncodingTests.

Module UniformArgumentScopes.
Import IndexedPrefix.

Definition block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass test_name test_sort nat_type]; ind_bodies := [indexed_body 1 []];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition example_with_uniform_annotation annotation :=
  let uniform := tLambda test_name test_sort test_sort nat_type annotation (tRel 0) in
  indexed_definition 2 (test_lambda (test_lambda
    (indexed_lambda [uniform; tRel 0] (indexed_case [tRel 1] [])))).

Example dependency_on_index_hidden_in_annotation :
  let defs := [example_with_uniform_annotation (tRel 1)] in
  check_fix_shape (indexed_environment block) defs = true /\
  check_fix (indexed_environment block) [] defs = false.
Proof. split; reflexivity. Qed.

Example dependency_on_fixed_argument_in_annotation :
  let defs := [example_with_uniform_annotation (tRel 2)] in
  check_fix (indexed_environment block) [] defs = true.
Proof. reflexivity. Qed.
End UniformArgumentScopes.

(** A lift around a call that already supplies the structural argument
    stays around the IH. Subsequent applications stay outside the lift. *)
Example arity_lift_on_structural_call :
  let tail := tProd test_name test_sort Sort.type1 nat_type (tSort test_sort) in
  let raised_tail := arity_up tail Sort.type1 in
  let method_context := [vass test_name Sort.type1 tail;
    vass test_name test_sort nat_type] in
  let call := tApp test_name test_sort Sort.type1 nat_type tail (tRel 2) (tRel 1) in
  let applied := tApp test_name test_sort (Sort.super Sort.type1) nat_type
    (tSort Sort.type1) (tUpA raised_tail Sort.type1 (tUpA tail Sort.type1 call)) test_zero in
  PCUICPremGuardToElimGuard.substitute_reccall [(2, 0)] method_context 0 applied [] =
    tApp test_name test_sort (Sort.super Sort.type1) nat_type (tSort Sort.type1)
      (tUpA raised_tail Sort.type1 (tUpA tail Sort.type1 (tRel 0))) test_zero.
Proof. reflexivity. Qed.

Module NonUniformParameterCalls.
Module PE := PCUICPremGuardToElimGuard.

Definition plist_name : kername := (MPfile ["PremGuardTests"], "plist").
Definition plist_ind := mkInd plist_name 0.
Definition plist_type A := tInd plist_ind [] [A].
Definition product_type A := tInd (mkInd (MPfile ["PremGuardTests"], "prod") 0) [] [A; A].

(** [cons] changes its recursive field's parameter from [A] to [A × A]. *)
Definition cons_fields :=
  [vass test_name test_sort (plist_type (product_type (tRel 1)));
   vass test_name test_sort (tRel 0)].

Definition plist_body : one_inductive_body :=
  {| ind_name := "plist"; ind_indices := []; ind_sort := test_sort;
     ind_type := test_dummy; ind_type_sort := Sort.type1;
     ind_kelim := Some IntoAny; ind_relevance := Relevant;
     ind_ctors := [test_ctor "nil" []; test_ctor "cons" cons_fields];
     ind_projs := [] |}.

Definition plist_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 0;
     ind_params := [vass test_name Sort.type1 test_dummy]; ind_bodies := [plist_body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition plist_env : global_env_ext :=
  GeneratedEliminatorTests.Fixtures.make_environment
    [(plist_name, InductiveDecl plist_block); (nat_name, InductiveDecl nat_block)].

Definition plist_return_telescope (result : term) (result_sort : sort) :=
  tProd test_name test_sort result_sort (plist_type (tRel 0)) result.

Definition plist_function (result : term) (result_sort : sort) (on_nil on_cons : term) :
    def sort term :=
  let residual := plist_return_telescope result result_sort in
  {| dname := test_name; dtype := tProd test_name Sort.type1 result_sort test_dummy residual;
     dbody := tLambda test_name Sort.type1 result_sort test_dummy residual
       (tLambda test_name test_sort result_sort (plist_type (tRel 0)) result
         (tCase {| ci_ind := plist_ind; ci_npar := 1; ci_relevance := Relevant |}
           {| puinst := []; psort := result_sort; pparams := [tRel 1]; pindices := [];
              pcontext := [vass test_name test_sort (plist_type (tRel 0))]; preturn := result |}
           (tRel 0)
           [{| bcontext := []; bbody := on_nil |};
            {| bcontext := cons_fields; bbody := on_cons |}]));
     rarg := 1; dsort := Sort.type1 |}.

Definition plist_size := plist_function nat_type test_sort test_zero.
Definition cons_parameter := product_type (tRel 3).
Definition apply_parameter result result_sort head parameter :=
  tApp test_name Sort.type1 result_sort test_dummy
    (plist_return_telescope result result_sort) head parameter.
Definition apply_tail result result_sort head parameter tail :=
  tApp test_name test_sort result_sort (plist_type parameter) result head tail.
Definition size_call parameter :=
  apply_tail nat_type test_sort
    (apply_parameter nat_type test_sort (tRel 4) parameter) parameter (tRel 0).

Definition plain_size := [plist_size (size_call cons_parameter)].
Definition raised_parameter_size :=
  [plist_size (size_call (tUp test_sort test_sort cons_parameter))].

Definition compile_size (defs : mfixpoint) := PE.encode_fix plist_env defs 0.

Example nonuniform_parameter_recovered :
  count_uniform_parameters plist_name plist_block = 0.
Proof. reflexivity. Qed.

Example recursive_parameter_conversion_accepted :
  check_fix plist_env [] plain_size = true /\
  check_fix plist_env [] raised_parameter_size = true.
Proof. vm_compute. split; reflexivity. Qed.

Example fixed_argument_with_lifted_nonuniform_parameter_accepted :
  let parameter := tUp test_sort test_sort cons_parameter in
  let fixed_codomain := tProd test_name Sort.type1 test_sort test_dummy
    (plist_return_telescope nat_type test_sort) in
  let fixed_call := tApp test_name test_sort test_sort nat_type fixed_codomain (tRel 5) (tRel 4) in
  let recursive_call := apply_tail nat_type test_sort
    (apply_parameter nat_type test_sort fixed_call parameter) parameter (tRel 0) in
  let d := plist_size recursive_call in
  let fixed := map_def
    (tProd test_name test_sort test_sort nat_type)
    (tLambda test_name test_sort test_sort nat_type fixed_codomain) d in
  let defs := [{| dname := fixed.(dname); dsort := fixed.(dsort); rarg := 2;
                  dtype := fixed.(dtype); dbody := fixed.(dbody) |}] in
  check_fix plist_env [] defs = true.
Proof. vm_compute. reflexivity. Qed.

Example recursive_parameter_conversion_compiles_to_the_same_closed_term :
  match compile_size plain_size with
  | Some compiled => closedn 0 compiled
  | None => false
  end = true /\
  compile_size plain_size = compile_size raised_parameter_size.
Proof. vm_compute. split; reflexivity. Qed.

Definition ordinary_lift_on_partial_call :=
  let partial := apply_parameter nat_type test_sort (tRel 4) cons_parameter in
  apply_tail nat_type test_sort (tUp test_sort test_sort partial) cons_parameter (tRel 0).

Definition lift_on_recursive_field :=
  apply_tail nat_type test_sort
    (apply_parameter nat_type test_sort (tRel 4) cons_parameter)
    cons_parameter (tUp test_sort test_sort (tRel 0)).

Definition family_type := tSort test_sort.
Definition plist_family := plist_function family_type Sort.type1 nat_type.
Definition family_tail_arity := tProd test_name test_sort Sort.type1
  (plist_type cons_parameter) family_type.
Definition arity_lift_on_partial_call :=
  let partial := apply_parameter family_type Sort.type1 (tRel 4) cons_parameter in
  apply_tail family_type Sort.type1
    (tUpA family_tail_arity test_sort partial) cons_parameter (tRel 0).

Example arity_lift_on_partial_call_rejected :
  let defs := [plist_family arity_lift_on_partial_call] in
  check_fix_shape plist_env defs = true /\
  check_fix plist_env [] defs = false.
Proof. vm_compute. split; reflexivity. Qed.

Example ordinary_lift_on_partial_call_rejected :
  let defs := [plist_size ordinary_lift_on_partial_call] in
  check_fix_shape plist_env defs = true /\
  check_fix plist_env [] defs = false.
Proof. vm_compute. split; reflexivity. Qed.

Example lift_on_recursive_field_rejected :
  let defs := [plist_size lift_on_recursive_field] in
  check_fix_shape plist_env defs = true /\
  check_fix plist_env [] defs = false.
Proof. vm_compute. split; reflexivity. Qed.

Example arity_lift_on_recursive_head_rejected :
  let arity := tProd test_name Sort.type1 Sort.type1 test_dummy
    (plist_return_telescope family_type Sort.type1) in
  let lifted_head := tUpA arity test_sort (tRel 4) in
  let partial := apply_parameter family_type Sort.type1 lifted_head cons_parameter in
  let defs := [plist_family (apply_tail family_type Sort.type1 partial cons_parameter (tRel 0))] in
  check_fix_shape plist_env defs = true /\
  check_fix plist_env [] defs = false.
Proof. vm_compute. split; reflexivity. Qed.

Example lift_on_complete_recursive_call_accepted_and_encoded :
  let partial := apply_parameter family_type Sort.type1 (tRel 4) cons_parameter in
  let call := apply_tail family_type Sort.type1 partial cons_parameter (tRel 0) in
  let defs := [plist_family (tUp test_sort test_sort call)] in
  check_fix plist_env [] defs = true /\
  match PE.encode_fix plist_env defs 0 with
  | Some compiled => closedn 0 compiled
  | None => false
  end = true.
Proof. vm_compute. split; reflexivity. Qed.
Example arity_lift_after_structural_argument_accepted_and_encoded :
  let tail := tProd test_name test_sort Sort.type1 nat_type family_type in
  let parameter := lift0 1 cons_parameter in
  let partial := apply_parameter tail Sort.type1 (tRel 5) parameter in
  let call := apply_tail tail Sort.type1 partial parameter (tRel 1) in
  let raised := tUpA tail Sort.type1 call in
  let applied := tApp test_name test_sort (Sort.super Sort.type1)
    nat_type (tSort Sort.type1) raised test_zero in
  let branch body := tLambda test_name test_sort Sort.type1 nat_type family_type body in
  let defs := [plist_function tail Sort.type1 (branch nat_type) (branch applied)] in
  check_fix plist_env [] defs = true /\
  match PE.encode_fix plist_env defs 0 with
  | Some compiled => closedn 0 compiled
  | None => false
  end = true.
Proof. vm_compute. split; reflexivity. Qed.
End NonUniformParameterCalls.

(** Compiling a nested fixpoint copies its result type into application
    annotations. An outer recursive call in that type must stay visible
    to recursive-call replacement. *)
Module NestedFixpointAnnotations.
Module PE := PCUICPremGuardToElimGuard.

Definition inner_fixpoint : def sort term :=
  let outer_call := test_app (tRel 3) (tRel 1) in
  let result := tLetIn test_name test_sort outer_call nat_type nat_type test_dummy in
  {| dname := test_name; dtype := tProd test_name test_sort test_sort nat_type result;
     dbody := test_lambda (test_case (tRel 0) test_zero); rarg := 0; dsort := test_sort |}.

Definition outer_fixpoint : def sort term :=
  test_definition (test_lambda (test_case (tRel 0)
    (test_app (tFix [inner_fixpoint] 0) (tRel 0)))).

Definition compile_nested_fixpoints := translate_fixpoints PE.encode_fix test_env.

Example nested_fixpoint_acceptance :
  check_fix test_env [] [outer_fixpoint] = true /\
  check_fix test_env [] [inner_fixpoint] = true.
Proof. vm_compute. split; reflexivity. Qed.

Example nested_encoding_exposes_outer_calls_in_annotations :
  match translate_mfixpoint compile_nested_fixpoints [outer_fixpoint] with
  | Some compiled => fixpoint_annotations_free compiled = false
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example nested_encoding_replaces_outer_calls_in_annotations :
  match compile_nested_fixpoints (tFix [outer_fixpoint] 0) with
  | Some compiled => closedn 0 compiled
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.
(** The inner successor branch makes its own recursive call while its
    result type still refers to the outer recursive function. *)
Definition recursive_inner_fixpoint : def sort term :=
  {| dname := inner_fixpoint.(dname); dtype := inner_fixpoint.(dtype);
     dbody := direct_body; rarg := inner_fixpoint.(rarg); dsort := inner_fixpoint.(dsort) |}.

Definition outer_with_recursive_inner : def sort term :=
  test_definition (test_lambda (test_case (tRel 0)
    (test_app (tFix [recursive_inner_fixpoint] 0) (tRel 0)))).

Example nested_recursive_fixpoint_acceptance :
  check_fix test_env [] [outer_with_recursive_inner] = true /\
  check_fix test_env [] [recursive_inner_fixpoint] = true.
Proof. vm_compute. split; reflexivity. Qed.

(** The innermost binder of the successor method is its induction
    hypothesis. Its body must refer to that binder. *)
Example nested_recursive_fixpoint_uses_inner_hypothesis :
  match PE.compute_methods_of_body nat_name Instance.empty 0 nat_block
    [recursive_inner_fixpoint] 0 test_sort [] 0 nat_body recursive_inner_fixpoint with
  | Some [_; tLambda _ _ _ _ _ (tLambda _ _ _ _ _ (tRel 0))] => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Example nested_recursive_fixpoint_preserves_outer_call :
  match translate_mfixpoint compile_nested_fixpoints [outer_with_recursive_inner] with
  | Some compiled => fixpoint_annotations_free compiled = false
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example nested_recursive_fixpoint_uses_outer_hypothesis_in_annotation :
  match translate_mfixpoint compile_nested_fixpoints [outer_with_recursive_inner] with
  | Some ([outer] as defs) =>
      match PE.compute_methods_of_body nat_name Instance.empty 0 nat_block
        defs 0 test_sort [] 0 nat_body outer with
      | Some [_; tLambda _ _ _ _ _ (tLambda _ _ _ _ _ body)] =>
          annotation_free_vars false (fun index => negb (index =? 0)) body
      | _ => true
      end
  | _ => true
  end = false.
Proof. vm_compute. reflexivity. Qed.

Example nested_recursive_fixpoint_replaces_outer_call :
  match compile_nested_fixpoints (tFix [outer_with_recursive_inner] 0) with
  | Some compiled => closedn 0 compiled
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.
End NestedFixpointAnnotations.
