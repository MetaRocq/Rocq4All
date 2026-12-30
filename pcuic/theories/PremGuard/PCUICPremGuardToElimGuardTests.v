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
From MetaRocq.PCUIC.PremGuard Require Import PCUICFixPremGuardTests.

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

Local Definition mixed_sort_name : kername := (MPfile ["EncodingTests"], "mixed_sort").
Local Definition mixed_sort_block :=
  EncodingFixtures.make_block []
    [EncodingFixtures.make_component "left" [] [];
     EncodingFixtures.make_component "right" [] []].
Local Definition mixed_sort_env :=
  EncodingFixtures.make_environment [(mixed_sort_name, InductiveDecl mixed_sort_block)].

Local Definition mixed_sort_member (component : nat) (result_universe : sort) : def sort term :=
  let ind := mkInd mixed_sort_name component in
  let domain := tInd ind [] [] in
  let result := tSort result_universe in
  let result_sort := Sort.super result_universe in
  let body := tCase (mk_case_info ind 0 Relevant)
    {| puinst := []; psort := result_sort; pparams := []; pindices := [];
       pcontext := [vass test_name test_sort domain]; preturn := result |}
    (tRel 0) [] in
  {| dname := test_name; rarg := 0;
     dsort := Sort.sort_of_product test_sort result_sort;
     dtype := tProd test_name test_sort result_sort domain result;
     dbody := tLambda test_name test_sort result_sort domain result body |}.

Example common_result_universe_is_encoded :
  let defs := [mixed_sort_member 0 Sort.type0; mixed_sort_member 1 Sort.type0] in
  encoding_succeeded (PE.encode_fix mixed_sort_env defs 0) = true.
Proof. vm_compute. reflexivity. Qed.

Example mixed_result_universes_rejected_only_by_encoder :
  let defs := [mixed_sort_member 0 Sort.type0; mixed_sort_member 1 Sort.type1] in
  PCUICFixPremGuard.check_fix mixed_sort_env [] defs = true /\
  encoding_succeeded (PE.recover_encoding_inputs mixed_sort_env.1 defs) = true /\
  PCUICFixPremGuard.check_common_result_sort defs = false /\
  PE.encode_fix mixed_sort_env defs 0 = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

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
(** The match returns a type code, so lifting the entry changes the universe
    of both methods. Check the emitted method bodies before application. *)
Definition type_code_case : term :=
  tCase (mk_case_info nat_ind 0 Relevant)
    {| puinst := Instance.empty; psort := Sort.super test_sort;
       pparams := []; pindices := [];
       pcontext := [vass test_name test_sort nat_type]; preturn := tSort test_sort |}
    (tRel 0)
    [{| bcontext := []; bbody := nat_type |};
     {| bcontext := [vass test_name test_sort nat_type]; bbody := nat_type |}].

Definition lifted_type_code_arity :=
  tProd test_name test_sort (Sort.super test_sort) nat_type (tSort test_sort).

Definition lifted_type_code_function body : def sort term :=
  {| dname := test_name; dbody := body; rarg := 0;
     dtype := arity_up lifted_type_code_arity Sort.type1;
     dsort := arity_up_sort lifted_type_code_arity Sort.type1 |}.

Definition type_code_lambda body :=
  tLambda test_name test_sort (Sort.super test_sort) nat_type (tSort test_sort) body.

(** Inspect the method arguments of the actual encoded application. *)
Definition encoded_nat_methods (defs : mfixpoint) : option (list term) :=
  match PE.encode_fix test_env defs 0 with
  | Some encoded =>
      let '(head, arguments) := decompose_app encoded in
      match head with
      | tFix _ 0 => Some (map aa_arg (skipn 1 arguments))
      | _ => None
      end
  | None => None
  end.

Example generated_nat_method_annotations_use_the_motive :
  match direct_encoding with
  | Some encoded =>
      match snd (decompose_app encoded) with
      | [motive; _; successor] =>
          match successor.(aa_arg) with
          | tLambda _ _ _ _ (tProd _ _ _ ih result) _ =>
              let '(ih_head, ih_args) := decompose_app ih in
              let '(result_head, result_args) := decompose_app result in
              eqb ih_head (lift0 1 motive.(aa_arg)) &&
              eqb result_head (lift0 2 motive.(aa_arg)) &&
              match map aa_arg ih_args, map aa_arg result_args with
              | [tRel 0], [tConstruct _ 1 _ [tRel 1]] => true
              | _, _ => false
              end
          | _ => false
          end
      | _ => false
      end
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Definition check_lifted_type_code_methods (d : def sort term) :=
  match encoded_nat_methods [d] with
  | Some [tUp _ _ _; tLambda _ _ _ _ _ (tLambda _ _ _ _ _ (tUp _ _ _))] => true
  | _ => false
  end.

Example lifted_outer_lambda_transfers_lift_to_methods :
  let d := lifted_type_code_function
    (tUpA lifted_type_code_arity Sort.type1 (type_code_lambda type_code_case)) in
  PCUICFixPremGuard.check_fix test_env [] [d] = true /\
  encoding_succeeded (PE.encode_fix test_env [d] 0) = true /\
  check_lifted_type_code_methods d = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example lifted_entry_match_transfers_lift_to_methods :
  let d := lifted_type_code_function
    (tLambda test_name test_sort (Sort.super Sort.type1) nat_type (tSort Sort.type1)
      (tUp test_sort Sort.type1 type_code_case)) in
  PCUICFixPremGuard.check_fix test_env [] [d] = true /\
  encoding_succeeded (PE.encode_fix test_env [d] 0) = true /\
  check_lifted_type_code_methods d = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example recursive_call_in_annotation_uses_hypothesis :
  let d := GuardedAnnotations.with_application_codomain (GuardedAnnotations.annotated_call 1) in
  PCUICFixPremGuard.check_fix test_env [] [d] = true /\
  match encoded_nat_methods [d] with
  | Some [_; tLambda _ _ _ _ _ (tLambda _ _ _ _ _ (tApp _ _ _ _ (tRel 1) _ _))] => true
  | _ => false
  end = true.
Proof. vm_compute. split; reflexivity. Qed.

Example residual_arity_keeps_dependent_domain_under_fields :
  let arity_tail := tProd test_name test_sort (Sort.super test_sort) (tRel 0) (tSort test_sort) in
  let arity := tProd test_name (Sort.super test_sort) (Sort.super test_sort)
    (tSort test_sort) arity_tail in
  let body := tLambda test_name (Sort.super test_sort) (Sort.super test_sort)
    (tSort test_sort) arity_tail type_code_case in
  PE.decompose_entry 1 (tUpA arity Sort.type1 body) =
    Some (type_code_case, [(arity_tail, Sort.type1)]) /\
  PE.apply_entry_lifts 1 [(arity_tail, Sort.type1)] test_zero =
    tUpA (tProd test_name test_sort (Sort.super test_sort) (tRel 1) (tSort test_sort))
      Sort.type1 test_zero.
Proof. split; reflexivity. Qed.

End EncodingTests.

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

Module PE := PCUICPremGuardToElimGuard.

Module NonUniformParameterEncoding.
Import NonUniformParameterCalls.

Definition compile_size (defs : mfixpoint) := PE.encode_fix plist_env defs 0.

Example recursive_parameter_conversion_compiles_to_the_same_closed_term :
  match compile_size plain_size with
  | Some compiled => closedn 0 compiled
  | None => false
  end = true /\
  compile_size plain_size = compile_size raised_parameter_size.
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
End NonUniformParameterEncoding.

Module NestedFixpointEncoding.
Import NestedFixpointAnnotations.

Definition compile_nested_fixpoints := translate_term PE.encode_fix test_env.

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

Example nested_recursive_fixpoint_uses_inner_hypothesis :
  match EncodingTests.encoded_nat_methods [recursive_inner_fixpoint] with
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
      match EncodingTests.encoded_nat_methods defs with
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
End NestedFixpointEncoding.

Module AmbientSubstitutionEncoding.

Import EncodingTests.

Local Definition substitute_block (values : list term) (cutoff : nat)
    (defs : mfixpoint) : mfixpoint :=
  map (map_def (subst values cutoff) (subst values (#|defs| + cutoff))) defs.

Example simultaneous_substitution_under_nonzero_cutoff :
  let source := function_capturing (test_app (tRel 3) (test_app (tRel 4) (tRel 2))) in
  let values := [test_lambda (tRel 0); test_lambda (tRel 0)] in
  match PE.encode_fix test_env [source] 0 with
  | Some compiled =>
      PE.encode_fix test_env (substitute_block values 1 [source]) 0 =
      Some (subst values 1 compiled)
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example substitution_in_functional_field_application_under_fixed_prefix :
  let field := vass test_name test_sort RecursiveFieldRecognition.functional_field_type in
  let component := EncodingFixtures.make_component "nat" []
    [test_ctor "O" []; test_ctor "S" [field]] in
  let block := EncodingFixtures.make_block [] [component] in
  let env := EncodingFixtures.make_environment [(nat_name, InductiveDecl block)] in
  let call := test_app (test_app (tRel 3) (tRel 2)) (test_app (tRel 0) (tRel 4)) in
  let body := tCase (mk_case_info nat_ind 0 Relevant)
    {| puinst := []; psort := test_sort; pparams := []; pindices := [];
       pcontext := [vass test_name test_sort nat_type]; preturn := nat_type |}
    (tRel 0)
    [{| bcontext := []; bbody := test_zero |};
     {| bcontext := [field]; bbody := call |}] in
  let defs := [map_def id (fun _ => test_lambda (test_lambda body)) fixed_function] in
  check_fix env [vass test_name test_sort nat_type] defs = true /\
  match PE.encode_fix env defs 0 with
  | Some compiled =>
      PE.encode_fix env (substitute_block [test_zero] 0 defs) 0 =
      Some (subst0 [test_zero] compiled)
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Example substitution_reaches_branches_under_entry_arity_lift :
  let body := match type_code_case with
    | tCase ci p discr branches =>
        tCase ci p discr
          (map (fun br => map_branch (fun _ => tRel (#|br.(bcontext)| + 2)) id br) branches)
    | t => t
    end in
  let source := lifted_type_code_function
    (tUpA lifted_type_code_arity Sort.type1 (type_code_lambda body)) in
  match PE.encode_fix test_env [source] 0 with
  | Some compiled =>
      PE.encode_fix test_env (substitute_block [nat_type] 0 [source]) 0 =
      Some (subst0 [nat_type] compiled)
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example substitution_reaches_captured_value_in_nested_fixpoints :
  let inner := function_capturing (tRel 5) in
  let outer := nat_function (test_lambda
    (test_case (tRel 0) (test_app (tFix [inner] 0) (tRel 0)))) in
  let compile := translate_term PE.encode_fix test_env in
  match compile (tFix [outer] 0) with
  | Some compiled =>
      compile (tFix (substitute_block [test_zero] 0 [outer]) 0) =
      Some (subst0 [test_zero] compiled)
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

End AmbientSubstitutionEncoding.

From MetaRocq.PCUIC.GuardCompilation Require Import PCUICGuardCompilationSpecification.
Import EncodingTests.

(** A bare recursive reference passes the raw encoder but fails the guard.
    Its free index witnesses why lift and substitution need source typing. *)
Example raw_fixpoint_equations :
  let d := nat_function (test_lambda (test_case (tRel 0) (tRel 2))) in
  let enc := fun ds => PCUICPremGuardToElimGuard.encode_fix test_env ds 0 in
  let translate := translate_term PCUICPremGuardToElimGuard.encode_fix test_env in
  check_fix test_env [] [d] = false /\
  encoding_succeeded (enc [d]) = true /\
  translate_list translate [test_zero] = Some [test_zero] /\
  enc (lift_mfixpoint 1 0 [d]) <> option_map (lift 1 0) (enc [d]) /\
  enc (subst_mfixpoint [test_zero] 0 [d]) <>
    option_map (subst [test_zero] 0) (enc [d]).
Proof. vm_compute. repeat split; discriminate. Qed.
