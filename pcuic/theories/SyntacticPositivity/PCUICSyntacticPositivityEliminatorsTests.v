(* Distributed under the terms of the MIT license. *)

From MetaRocq.PCUIC Require Import PCUICAnnotatedTerm.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes UnivConstraintType.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICCumulativitySpec
  PCUICLiftSubst.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityEliminators.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICEliminatorsSpecification.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityUniformParameters PCUICSyntacticPositivity.
From Stdlib Require Import ssreflect ssrbool.


Import PCUICEnvironment.

Module P := PCUICSyntacticPositivityEliminators.

Definition kn : kername := (MPfile ["EliminatorTests"], "empty").

Definition body : one_inductive_body :=
  {| ind_name := "empty";
     ind_indices := [];
     ind_sort := Sort.type0;
     ind_type := tSort Sort.type0;
     ind_type_sort := Sort.type1;
     ind_kelim := Some IntoAny;
     ind_ctors := [];
     ind_projs := [];
     ind_relevance := Relevant |}.

Definition block : mutual_inductive_body :=
  {| ind_finite := Finite;
     ind_npars := 0; ind_npars_rec := 0;
     ind_params := [];
     ind_bodies := [body];
     ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

Definition anon := mkBindAnn nAnon Relevant.

Definition pred_name := mkBindAnn (nNamed "P") Relevant.

Definition value_name := mkBindAnn (nNamed "x") Relevant.

Definition ind := mkInd kn 0.

Definition I := tInd ind [] [].

Definition sd := subst_instance_sort [] Sort.type0.

Definition motive s := tProd anon sd (Sort.super s) I (tSort s).

Definition motive_sort s := Sort.sort_of_product sd (Sort.super s).

Definition result s := tApp anon sd (Sort.super s) I (tSort s) (tRel 1) (tRel 0).

Definition expected s :=
  tProd pred_name (motive_sort s) (Sort.sort_of_product sd s)
    (motive s) (tProd value_name sd s I (result s)).

(** These checks retain PCUIC's application and product annotations. *)
Example empty_type_shape s : P.gen_elim_type block ind [] s = Some (expected s).
Proof. reflexivity. Qed.

Example missing_component_rejected s :
  P.gen_elim_type block (mkInd kn 1) [] s = None.
Proof. reflexivity. Qed.

(** Source applications retain the supplied codomain sort, independently of
    the sort obtained by rebuilding the residual telescope. *)
Example source_product_annotations na A sA sB f a :
  PCUICAnnotatedTerm.apply_source_type (tProd na sA sB A I) sB f [] [a] =
  Some
    {| PCUICAnnotatedTerm.annotated_value := tApp na sA sB A I f a;
       PCUICAnnotatedTerm.annotated_type := I;
       PCUICAnnotatedTerm.annotated_sort := sB |}.
Proof.
  cbn [PCUICAnnotatedTerm.apply_source_type].
  now rw !subst_empty.
Qed.

Example source_missing_argument na A sA sB f :
  PCUICAnnotatedTerm.apply_source_type (tProd na sA sB A I) sB f [] [] = None.
Proof. reflexivity. Qed.

Example source_excess_argument s f a :
  PCUICAnnotatedTerm.apply_source_type I s f [] [a] = None.
Proof. reflexivity. Qed.

Example constructor_field_product_annotations na A sA sB f a :
  EliminatorComputation.apply_constructor_field (tProd na sA sB A I) f [a] =
    tApp na sA sB A I f a.
Proof.
  cbn [EliminatorComputation.apply_constructor_field].
  now rw !subst_empty.
Qed.

Example constructor_field_let_substitution A sA sB f a b :
  EliminatorComputation.apply_constructor_field
    (tLetIn anon sA a A (tProd anon sA sB (tRel 0) I) (tSort sB)) f [b] =
    tApp anon sA sB a I f b.
Proof.
  cbn [EliminatorComputation.apply_constructor_field].
  rw subst_empty (subst_rel_eq [a] 0 0 a 0 eq_refl eq_refl) lift0_id.
  reflexivity.
Qed.

Example constructor_field_missing_argument na A sA sB f :
  EliminatorComputation.apply_constructor_field (tProd na sA sB A I) f [] = f.
Proof. reflexivity. Qed.

Example constructor_field_excess_argument f a :
  EliminatorComputation.apply_constructor_field I f [a] = f.
Proof. reflexivity. Qed.

Module CaseCaches.

Definition ind := mkInd (MPfile ["EliminatorTests"], "packed") 0.

(** A parameter and a field make premature lifting visible in both caches. *)
Definition parameter := vass anon Sort.type1 (tSort Sort.type0).

Definition ctor : constructor_body :=
  {| cstr_name := "pack";
     cstr_args := [vass anon Sort.type0 (tRel 0)];
     cstr_indices := [];
     cstr_type := tProd anon Sort.type1 Sort.type0 (tSort Sort.type0)
       (tProd anon Sort.type0 Sort.type0 (tRel 0) (tInd ind [] [tRel 1]));
     cstr_arity := 1 |}.

Definition component : one_inductive_body :=
  {| ind_name := "packed";
     ind_indices := [];
     ind_sort := Sort.type0;
     ind_type := tSort Sort.type0;
     ind_type_sort := Sort.type1;
     ind_kelim := Some IntoAny;
     ind_ctors := [ctor];
     ind_projs := [];
     ind_relevance := Relevant |}.

Definition mib : mutual_inductive_body :=
  {| ind_finite := Finite;
     ind_npars := 1; ind_npars_rec := 1;
     ind_params := [parameter];
     ind_bodies := [component];
     ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

Fixpoint case_caches (body : term) : option (context * list context) :=
  match body with
  | tLambda _ _ _ _ _ body | tLetIn _ _ _ _ body _ => case_caches body
  | tCase _ p _ branches => Some (p.(pcontext), map bcontext branches)
  | _ => None
  end.

Example generated_declaration_caches :
  (match P.gen_elim_term mib ind [] Sort.type0 with
   | Some (tFix defs focus) =>
     match nth_error defs focus with
     | Some def => case_caches def.(dbody)
     | None => None
     end
   | _ => None
   end) =
  Some (ind_predicate_context ind mib component, [cstr_branch_context ind mib ctor]).
Proof. vm_compute. reflexivity. Qed.

End CaseCaches.

Module IndexedRecursiveArgument.

Definition kn : kername := (MPfile ["EliminatorTests"], "indexed_tree").
Definition ind := mkInd kn 0.
Definition index_type := tSort Sort.type0.
Definition index_sort := Sort.type1.
Definition result_index := tSort Sort.sProp.

(** The argument computes its recursive index with a local definition. The
    product stores [type1] as its codomain sort, above the inductive's sort. *)
Definition argument_result :=
  tLetIn anon index_sort (tRel 0) index_type (tInd ind [] [tRel 0])
    (tSort Sort.type0).
Definition argument_type := tProd anon index_sort index_sort index_type argument_result.

Definition ctor : constructor_body :=
  {| cstr_name := "node"; cstr_args := [vass anon index_sort argument_type];
     cstr_indices := [result_index];
     cstr_type := tProd anon index_sort Sort.type0 argument_type (tInd ind [] [result_index]);
     cstr_arity := 1 |}.

Definition component : one_inductive_body :=
  {| ind_name := "indexed_tree"; ind_indices := [vass anon index_sort index_type];
     ind_sort := Sort.type0; ind_type := tProd anon index_sort Sort.type1 index_type (tSort Sort.type0);
     ind_type_sort := Sort.type1; ind_kelim := Some IntoAny; ind_ctors := [ctor];
     ind_projs := []; ind_relevance := Relevant |}.

Definition mib : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [component]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Fixpoint recursive_argument_application (body : term) : option term :=
  match body with
  | tLambda _ _ _ _ _ b => recursive_argument_application b
  | tCase _ _ _ [branch] =>
    match branch.(bbody) with
    | tApp _ _ _ _ _ _ (tLambda _ _ _ _ _ (tLetIn _ _ _ _ (tApp _ _ _ _ _ _ value) _)) =>
      Some value
    | _ => None
    end
  | _ => None
  end.

(** In the recursive call the constructor argument is two binders away.
    Its application consumes only the assumption and retains the complete
    source annotation, including the let and its stored codomain sort. *)
Example generated_recursive_argument_keeps_annotations :
  (match P.gen_elim_term mib ind [] Sort.type0 with
   | Some (tFix [d] 0) => recursive_argument_application d.(dbody)
   | _ => None
   end) =
  Some (subst_instance [] (tApp anon index_sort index_sort index_type argument_result (tRel 2) (tRel 1))).
Proof. vm_compute. reflexivity. Qed.

End IndexedRecursiveArgument.

Module EtaBoundary.

Definition kn : kername := (MPfile ["EliminatorTests"], "unit_eta").

Definition ind := mkInd kn 0.

Definition ctor : constructor_body :=
  {| cstr_name := "tt";
     cstr_args := [];
     cstr_indices := [];
     cstr_type := tInd ind [] [];
     cstr_arity := 0 |}.

Definition component : one_inductive_body :=
  {| ind_name := "unit_eta";
     ind_indices := [];
     ind_sort := Sort.type0;
     ind_type := tSort Sort.type0;
     ind_type_sort := Sort.type1;
     ind_kelim := Some IntoAny;
     ind_ctors := [ctor];
     ind_projs := [];
     ind_relevance := Relevant |}.

Definition block : mutual_inductive_body :=
  {| ind_finite := Finite;
     ind_npars := 0; ind_npars_rec := 0;
     ind_params := [];
     ind_bodies := [component];
     ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

Example generated_unit_fixpoint_rejected :
  (match P.gen_elim_term block ind [] Sort.type0 with
   | Some (tFix defs _) => wf_fixpoint_gen (fun _ => Some (InductiveDecl block)) defs
   | _ => true
   end) = false.
Proof. vm_compute. reflexivity. Qed.

End EtaBoundary.


From MetaRocq.PCUIC.SyntacticPositivity Require PCUICSyntacticPositivity.

(** A recursive declared type is allowed on a constructor-telescope alias. *)
Check eq_refl : PCUICSyntacticPositivity.positive_constructor kn 1 0
  (tProd anon sd sd I
    (tLetIn anon sd (tRel 0) I I (tSort sd))) = true.

(** Field-type lets retain the stronger restriction on their declared types. *)
Check eq_refl : PCUICSyntacticPositivity.positive_argument kn 1
  (tLetIn anon sd (tRel 0) I I (tSort sd)) = false.

Check eq_refl : PCUICSyntacticPositivity.positive_constructor kn 1 0
  (tLetIn anon sd I (tSort sd) I (tSort sd)) = false.

(** A lifted recursive field produces the same motive application. *)
Example lifted_field_hypothesis :
  P.make_rec_call_hyp kn block Sort.type0 0
    [vass anon Sort.type1 (tUp Sort.type0 Sort.type1 I);
     vass pred_name (motive_sort Sort.type0) (motive Sort.type0)]
    1 0 (tUp Sort.type0 Sort.type1 I) Sort.type1 =
  P.make_rec_call_hyp kn block Sort.type0 0
    [vass anon Sort.type0 I;
     vass pred_name (motive_sort Sort.type0) (motive Sort.type0)]
    1 0 I Sort.type0.
Proof. reflexivity. Qed.

Example lifted_field_hypothesis_exists :
  exists hyp,
  P.make_rec_call_hyp kn block Sort.type0 0
    [vass anon Sort.type1 (tUp Sort.type0 Sort.type1 I);
     vass pred_name (motive_sort Sort.type0) (motive Sort.type0)]
    1 0 (tUp Sort.type0 Sort.type1 I) Sort.type1 = Some (Some hyp).
Proof. eexists. reflexivity. Qed.

(** A universe lift on a function-valued field still lets the generated
    application consume the field's argument. *)
Example lifted_function_field_application :
  let ty := tProd anon Sort.type0 Sort.type0 I I in
  PCUICAnnotatedTerm.apply_source_type (tUp Sort.type0 Sort.type1 ty) Sort.type1 (tRel 1) [] [tRel 0] =
  Some {| PCUICAnnotatedTerm.annotated_value := tApp anon Sort.type0 Sort.type0 I I (tRel 1) (tRel 0);
          PCUICAnnotatedTerm.annotated_type := I;
          PCUICAnnotatedTerm.annotated_sort := Sort.type0 |}.
Proof. reflexivity. Qed.

Module UniformLiftTests.

Import PCUICSyntacticPositivityUniformParameters PCUICSyntacticPositivity.

Local Definition Σ0 : global_env_ext := (empty_global_env, Monomorphic_ctx).
Local Definition level_i := Universe.make (LevelExpr.make (Level.lvar 0)).
Local Definition level_j := Universe.make (LevelExpr.make (Level.lvar 1)).
Local Definition sort_i := Sort.sType level_i.
Local Definition sort_j := Sort.sType level_j.
Local Definition Σeq : global_env_ext :=
  (empty_global_env, Polymorphic_ctx ([nNamed "i"; nNamed "j"],
    UnivConstraintSet.singleton (level_i, ConstraintType.Eq, level_j))).

(** A uniform argument can carry several redundant lifts. *)
Example identity_lifts :
  trivial_parameter_lifts Σ0 (tUp Sort.type0 Sort.type0 (tUp Sort.type0 Sort.type0 (tRel 0))) = true.
Proof. vm_compute. reflexivity. Qed.

(** Equality is decided using the declaration's universe constraints. *)
Example equal_constrained_levels :
  trivial_parameter_lifts Σeq (tUp sort_i sort_j (tRel 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Example unrelated_levels :
  trivial_parameter_lifts Σ0 (tUp sort_i sort_j (tRel 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(** Arity lifting recomputes the codomain sorts, even when its terminal sort
    stays the same. *)
Example trivial_arity :
  let arity := tProd anon Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0) in
  trivial_parameter_lifts Σ0 (tUpA arity Sort.type0 (tRel 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Example changed_arity_annotation :
  let arity := tProd anon Sort.type1 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) in
  trivial_parameter_lifts Σ0 (tUpA arity Sort.type0 (tRel 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(** The check covers exactly the computed uniform prefix. *)
Example lifted_uniform_argument_rejected :
  check_uniform_field_lifts Σ0 kn 1 [] 1
    (tInd ind [] [tUp Sort.type0 Sort.type1 (tRel 0)]) = false.
Proof. vm_compute. reflexivity. Qed.

Example lifted_nonuniform_argument_unrestricted :
  check_uniform_field_lifts Σ0 kn 1 [] 1
    (tInd ind [] [tRel 0; tUp Sort.type0 Sort.type1 (tRel 1)]) = true.
Proof. vm_compute. reflexivity. Qed.

Example lifted_field_unrestricted :
  check_uniform_field_lifts Σ0 kn 1 [] 1
    (tUp Sort.type0 Sort.type1 (tInd ind [] [tRel 0])) = true.
Proof. vm_compute. reflexivity. Qed.

End UniformLiftTests.

(** Exercise the complete criterion on a block with one uniform parameter. *)
Module UniformBlockTests.
Local Definition block argument : mutual_inductive_body :=
  let field := tInd ind [] [argument] in
  let ctor := {| cstr_name := "step";
    cstr_args := [vass anon Sort.type0 field]; cstr_indices := [];
    cstr_type := tProd anon Sort.type1 Sort.type0 (tSort Sort.type0)
      (tProd anon Sort.type0 Sort.type0 field (tInd ind [] [tRel 1]));
    cstr_arity := 1 |} in
  let component := {| ind_name := "empty"; ind_indices := [];
    ind_sort := Sort.type0; ind_type := tSort Sort.type0;
    ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
    ind_ctors := [ctor]; ind_projs := []; ind_relevance := Relevant |} in
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [CaseCaches.parameter]; ind_bodies := [component];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

(** Redundant lifts preserve acceptance of the complete block. *)
Example identity_lift_accepted :
  check_syntactic_positivity (empty_global_env, Monomorphic_ctx) kn
    (block (tUp Sort.type0 Sort.type0 (tRel 0))) = true.
Proof. vm_compute. reflexivity. Qed.

(** A genuine universe lift at a uniform position rejects the block. *)
Example nontrivial_lift_rejected :
  check_syntactic_positivity (empty_global_env, Monomorphic_ctx) kn
    (block (tUp Sort.type0 Sort.type1 (tRel 0))) = false.
Proof. vm_compute. reflexivity. Qed.
End UniformBlockTests.
