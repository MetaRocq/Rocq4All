(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTerm PCUICRecursionSyntax.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICRecursionSyntax
  PCUICAnnotationSkeleton.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuard PCUICFixElimGuardCorrect.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.PCUIC.SyntacticPositivity
  Require Import PCUICSyntacticPositivityEliminators.
From MetaRocq.PCUIC.SyntacticPositivity
  Require PCUICSyntacticPositivityEliminatorsTests.
Import PCUICEnvironment RecursionSyntax.

Definition test_name : aname := mkBindAnn nAnon Relevant.
Definition test_sort : sort := Sort.type0.
Definition test_dummy : term := tSort test_sort.

Definition make_constructor (name : ident) (args : context) (indices : list term)
    : constructor_body :=
  {| cstr_name := name; cstr_args := args; cstr_indices := indices;
     cstr_type := test_dummy; cstr_arity := #|args| |}.

Definition make_component (name : ident) (indices : context) (constructors : list constructor_body)
    : one_inductive_body :=
  {| ind_name := name; ind_indices := indices; ind_sort := test_sort;
     ind_type := test_dummy; ind_type_sort := Sort.type1;
     ind_kelim := Some IntoAny; ind_relevance := Relevant;
     ind_ctors := constructors; ind_projs := [] |}.

Definition make_block (params : context) (components : list one_inductive_body)
    : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := context_assumptions params;
     ind_npars_rec := context_assumptions params; ind_params := params;
     ind_bodies := components; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition make_environment (blocks : list (kername * global_decl)) : global_env_ext :=
  ({| universes := ContextSet.empty; declarations := blocks;
      retroknowledge := Retroknowledge.empty |}, Monomorphic_ctx).

Definition nat_name : kername := (MPfile ["ElimGuardTests"], "nat").
Definition nat_ind := mkInd nat_name 0.
Definition nat_type := tInd nat_ind [] [].
Definition test_zero := tConstruct nat_ind 0 [] [].
Definition nat_argument := vass test_name test_sort nat_type.
Definition nat_block := make_block [] [make_component "nat" []
  [make_constructor "O" [] []; make_constructor "S" [nat_argument] []]].
Definition test_env := make_environment [(nat_name, InductiveDecl nat_block)].

(** The usual recursive copy is guarded, but is not the generated recursor. *)
Definition nat_copy : BasicAst.def sort term :=
  let copy_call := tApp test_name test_sort test_sort nat_type nat_type (tRel 2) (tRel 0) in
  let successor := tConstruct nat_ind 1 [] [copy_call] in
  let body := tCase {| ci_ind := nat_ind; ci_npar := 0; ci_relevance := Relevant |}
    {| puinst := []; psort := test_sort; pparams := []; pindices := [];
       pcontext := [nat_argument]; preturn := nat_type |}
    (tRel 0)
    [{| bcontext := []; bbody := test_zero |};
     {| bcontext := [nat_argument]; bbody := successor |}] in
  {| dname := test_name; dtype := tProd test_name test_sort test_sort nat_type nat_type;
     dbody := tLambda test_name test_sort test_sort nat_type nat_type body;
     rarg := 0; dsort := test_sort |}.

Definition nat_eliminator :=
  match gen_elim_block nat_block nat_name [] Sort.type0 with
  | Some defs => defs
  | None => []
  end.

Example nat_eliminator_accepted :
  PCUICFixElimGuard.check_fix test_env [] nat_eliminator = true.
Proof. vm_compute. reflexivity. Qed.

(** A universe raise changes only a component's declared type, preserving
    the generated eliminator's body and its checked inner annotations. *)
Example raised_nat_eliminator_accepted :
  check_fix test_env [] (map (up_def Sort.type1) nat_eliminator) = true.
Proof. vm_compute. reflexivity. Qed.

(** The original source sort is recovered through several outer raises. *)
Example twice_raised_nat_eliminator_accepted :
  check_fix test_env []
    (map (fun d => up_def Sort.type1 (up_def Sort.type1 d)) nat_eliminator) = true.
Proof. vm_compute. reflexivity. Qed.

(** Change the numeric codomain sort of the product that types the motive. *)
Definition change_motive_product_annotation (ty : term) : term :=
  match ty with
  | tProd na sA sB (tProd motive_na motive_dom motive_cod A B) tail =>
    let other := if eqb motive_cod Sort.type1 then Sort.type0 else Sort.type1 in
    tProd na sA sB (tProd motive_na motive_dom other A B) tail
  | _ => ty
  end.

Example numeric_motive_product_annotation_ignored :
  let defs := map (map_def change_motive_product_annotation id) nat_eliminator in
  defs <> nat_eliminator /\ check_fix test_env [] defs = true.
Proof. vm_compute. split; [discriminate|reflexivity]. Qed.

Example propositional_nat_eliminator_accepted :
  option_map (check_fix test_env [])
    (gen_elim_block nat_block nat_name [] sProp) = Some true.
Proof. vm_compute. reflexivity. Qed.

Fixpoint change_match_result_sort (body : term) : term :=
  match body with
  | tLambda na sA sB A B body =>
      tLambda na sA sB A B (change_match_result_sort body)
  | tLetIn na s value A body B =>
      tLetIn na s value A (change_match_result_sort body) B
  | tCase ci p value branches =>
      tCase ci
        {| puinst := p.(puinst); psort := sProp; pparams := p.(pparams);
           pindices := p.(pindices); pcontext := p.(pcontext);
           preturn := p.(preturn) |} value branches
  | _ => body
  end.

Fixpoint change_declared_result_sort (ty : term) : term :=
  match ty with
  | tProd na sA sB A B =>
      let result_sort := match B with tApp _ _ _ _ _ _ _ => sProp | _ => sB end in
      tProd na sA result_sort A (change_declared_result_sort B)
  | tLetIn na s value A body B =>
      tLetIn na s value A (change_declared_result_sort body) B
  | _ => ty
  end.

Example propositional_match_in_informative_eliminator_rejected :
  let defs := map (map_def id change_match_result_sort) nat_eliminator in
  check_eliminator_shape test_env.1 defs = true /\
  check_fix test_env [] defs = false.
Proof. vm_compute. split; reflexivity. Qed.

Example propositional_result_in_informative_eliminator_rejected :
  let defs := map (map_def change_declared_result_sort id) nat_eliminator in
  check_eliminator_shape test_env.1 defs = true /\
  check_fix test_env [] defs = false.
Proof. vm_compute. split; reflexivity. Qed.

Example nat_copy_rejected :
  PCUICFixElimGuard.check_fix test_env [] [nat_copy] = false.
Proof. vm_compute. reflexivity. Qed.

(** Under the leading lambda, index 1 refers to the recursive function. *)
Definition replace_lambda_cache (cache : term) (def : BasicAst.def sort term)
    : BasicAst.def sort term :=
  match def.(dbody) with
  | tLambda na sA sB A _ body =>
      mkdef _ _ def.(dname) def.(dtype) (tLambda na sA sB A cache body) def.(rarg) def.(dsort)
  | _ => def
  end.

Example recursion_free_cache_accepted :
  PCUICFixElimGuard.check_fix test_env []
    (map (replace_lambda_cache nat_type) nat_eliminator) = true.
Proof. vm_compute. reflexivity. Qed.

Example recursive_cache_accepted :
  PCUICFixElimGuard.check_fix test_env []
    (map (replace_lambda_cache (tRel 1)) nat_eliminator) = true.
Proof. vm_compute. reflexivity. Qed.

(** The predicate declarations use a separate scope, even when the case is
    itself inserted into a cached codomain. *)
Definition case_in_lambda_cache (scrutinee : term) : term :=
  tCase {| ci_ind := nat_ind; ci_npar := 0; ci_relevance := Relevant |}
    {| puinst := []; pparams := []; pindices := []; psort := Sort.type0;
       pcontext := [vass test_name Sort.type0 (tRel 0)]; preturn := nat_type |}
    scrutinee [].

Example substitution_respects_case_cache_scope :
  let defs := map (replace_lambda_cache (tRel 2)) nat_eliminator in
  PCUICFixElimGuard.check_fix test_env [] defs = true /\
  PCUICFixElimGuard.check_fix test_env []
    (inst_mfix defs (fun _ => case_in_lambda_cache test_zero)) = true.
Proof. vm_compute. split; reflexivity. Qed.

Example genuine_recursive_reference_inside_cached_case_accepted :
  PCUICFixElimGuard.check_fix test_env []
    (map (replace_lambda_cache (case_in_lambda_cache (tRel 1))) nat_eliminator) = true.
Proof. vm_compute. reflexivity. Qed.

Definition indexed_name : kername := (MPfile ["ElimGuardTests"], "indexed").
Definition indexed_child := tInd (mkInd indexed_name 0) [] [tRel 0].
Definition indexed_block := make_block [] [make_component "indexed" [nat_argument]
  [make_constructor "nil" [] [test_zero];
   make_constructor "cons" [vass test_name test_sort indexed_child; nat_argument]
     [tConstruct nat_ind 1 [] [tRel 1]]]].
Definition indexed_env := make_environment
  [(indexed_name, InductiveDecl indexed_block); (nat_name, InductiveDecl nat_block)].

Example indexed_eliminator_accepted :
  option_map (PCUICFixElimGuard.check_fix indexed_env [])
    (gen_elim_block indexed_block indexed_name [] Sort.type0) = Some true.
Proof. vm_compute. reflexivity. Qed.

Definition mutual_name : kername := (MPfile ["ElimGuardTests"], "mutual").
Definition mutual_block := make_block [vass test_name test_sort test_dummy]
  [make_component "left" [] []; make_component "right" [] []].
Definition mutual_env := make_environment [(mutual_name, InductiveDecl mutual_block)].

Example mutual_eliminator_accepted :
  option_map (PCUICFixElimGuard.check_fix mutual_env [])
    (gen_elim_block mutual_block mutual_name [] Sort.type0) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example indexed_eliminator_generated_layout :
  option_map (map skeleton_def)
    (gen_elim_block indexed_block indexed_name [] Sort.type0) =
  option_map (map skeleton_def)
    (gen_elim_block (guard_block_skeleton indexed_block)
      indexed_name [] Sort.type0).
Proof. vm_compute. reflexivity. Qed.

Example parameterized_eliminator_generated_layout :
  let mib := PCUICSyntacticPositivityEliminatorsTests.CaseCaches.mib in
  let kn := (PCUICSyntacticPositivityEliminatorsTests.CaseCaches.ind).(inductive_mind) in
  let env := make_environment [(kn, InductiveDecl mib)] in
  option_map (PCUICFixElimGuard.check_fix env [])
    (gen_elim_block mib kn [] Sort.type0) = Some true.
Proof. vm_compute. reflexivity. Qed.

Fixpoint change_result_type (ty : term) : term :=
  match ty with
  | tProd na sA sB A B => tProd na sA sB A (change_result_type B)
  | _ => nat_type
  end.

Example non_motive_result_type_rejected :
  PCUICFixElimGuard.check_fix test_env []
    (map (map_def change_result_type (fun body => body)) nat_eliminator) = false.
Proof. vm_compute. reflexivity. Qed.

Fixpoint change_successor_branch (n : nat) (change : term -> term) (body : term) : term :=
  match n, body with
  | S n, tLambda na sA sB A B tail =>
      tLambda na sA sB A B (change_successor_branch n change tail)
  | 0, tCase ci p value [base; succ] =>
      tCase ci p value [base; {| bcontext := succ.(bcontext); bbody := change succ.(bbody) |}]
  | _, _ => body
  end.

Definition change_nat_successor (change : term -> term) : mfixpoint :=
  map (fun def => mkdef _ _ def.(dname) def.(dtype)
    (change_successor_branch 4 change def.(dbody)) def.(rarg) def.(dsort)) nat_eliminator.

Example successor_calls_the_method_and_recurses_on_the_field :
  match nat_eliminator with
  | [def] =>
      match strip_lambdas 4 def.(dbody) with
      | Some (tCase _ _ (tRel 0) [_; branch]) =>
          let '(method, args) := decompose_app branch.(bbody) in
          match map aa_arg args with
          | [tRel 0; call] =>
              let '(recursive, args) := decompose_app call in
              (method, recursive, map aa_arg args) =
                (tRel 2, tRel 5, [tRel 4; tRel 3; tRel 2; tRel 0])
          | _ => False
          end
      | _ => False
      end
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example unrelated_successor_branch_rejected :
  PCUICFixElimGuard.check_fix test_env []
    (change_nat_successor (fun _ => tRel 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Example propositional_method_application_in_informative_eliminator_rejected :
  let defs := change_nat_successor (fun body =>
    match body with
    | tApp na sA _ A B method argument => tApp na sA sProp A B method argument
    | _ => body
    end) in
  check_eliminator_shape test_env.1 defs = true /\
  check_block_result_sorts test_env.1 defs = true /\
  check_fix test_env [] defs = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Module PCUICProductSorts.

Definition named_universe :=
  Universe.make (LevelExpr.make (Level.level "elim_guard_named_level")).

Definition compare_product_sorts (s s' : sort) : bool :=
  let product codomain_sort := PCUICFixElimGuard.model_sort_view
    (PCUICAst.tProd (mkBindAnn nAnon Relevant) sProp codomain_sort
      (PCUICAst.tRel 0) (PCUICAst.tRel 0)) in
  eqb_term (product s) (product s').

Example informative_product_levels_are_ignored :
  compare_product_sorts Sort.type0 (sType named_universe) = true.
Proof. reflexivity. Qed.

Example propositional_and_informative_products_disagree :
  compare_product_sorts sProp (sType named_universe) = false.
Proof. reflexivity. Qed.

End PCUICProductSorts.
