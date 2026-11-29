(* Distributed under the terms of the MIT license. *)
(** Syntax examples for the generated eliminator signature and computation. *)
From MetaRocq.Utils Require Import utils MROption monad_utils.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.PElim Require Import
  PElimEnvironmentTyping PElimEliminators PElimEliminatorComputation.

Import PElimEnvironment.
Import MRMonadNotation.
Local Open Scope monad_scope.

Definition test_binder (name : ident) : aname := mkBindAnn (nNamed name) Relevant.
Definition test_block (name : kername) : inductive := mkInd name 0.
Definition nat_name : kername := (MPfile ["PElimEliminatorTests"], "nat").
Definition nat_ind := test_block nat_name.
Definition nat_type := tInd nat_ind [] [].
Definition nat_zero := tConstruct nat_ind 0 [] [].

Definition test_constructor (name : ident) (arguments : context)
    (indices : list term) (result : term) : constructor_body :=
  {| cstr_name := name;
     cstr_args := arguments;
     cstr_indices := indices;
     cstr_type := it_mkProd_or_LetIn arguments Sort.type0 result;
     cstr_arity := context_assumptions arguments |}.

Definition test_inductive (name : ident) (params indices : context)
    (constructors : list constructor_body) : mutual_inductive_body :=
  {| ind_finite := Finite;
     ind_npars := context_assumptions params;
     ind_npars_rec := 0;
     ind_params := params;
     ind_bodies :=
       [{| ind_name := name;
           ind_indices := indices;
           ind_sort := Sort.type0;
           ind_type := it_mkProd_or_LetIn (params ,,, indices)
             (Sort.super Sort.type0) (tSort Sort.type0);
           ind_type_sort := it_sort_of_prod (params ,,, indices) (Sort.super Sort.type0);
           ind_kelim := Some IntoAny;
           ind_ctors := constructors;
           ind_projs := [];
           ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

Definition nat_declaration : mutual_inductive_body :=
  test_inductive "nat" [] []
    [test_constructor "O" [] [] nat_type;
     test_constructor "S" [vass (test_binder "n") Sort.type0 nat_type] [] nat_type].

Definition nat_environment :=
  add_global_decl empty_global_env (nat_name, InductiveDecl nat_declaration).

Definition type_spine (Σ : global_env_ext) (ind : inductive)
    (block : mutual_inductive_body) (arguments : list term) : option (list app_annot) :=
  mlet '(telescope, result) <-
    eliminator_signature direct_induction_hypotheses Σ block ind [] Sort.type0 ;;
  Some (app_spine telescope Sort.type0 result arguments).

Definition compute_step (Σ : global_env_ext) (ind : inductive)
    (block : mutual_inductive_body) (arguments : list term) : option term :=
  mlet spine <- type_spine Σ ind block arguments ;;
  generate_eliminator_reduct direct_induction_hypotheses Σ ind [] Sort.type0 spine.

Definition application_arguments (value : term) : term * list term :=
  let '(head, arguments) := decompose_app value in
  (head, map aa_arg arguments).

(** In the successor method, the hypothesis and conclusion apply the same
    predicate to [n] and [S n], respectively. *)
Check (ltac:(vm_compute; reflexivity) :
  match eliminator_signature direct_induction_hypotheses (empty_ext nat_environment)
      nat_declaration nat_ind [] Sort.type0 with
  | Some ([_; successor_method; _; _], _) =>
      match successor_method.(decl_type) with
      | tProd _ _ _ domain (tProd _ _ _ hypothesis conclusion) =>
          Some (domain, application_arguments hypothesis, application_arguments conclusion)
      | _ => None
      end
  | _ => None
  end = Some (nat_type, (tRel 2, [tRel 0]),
    (tRel 3, [tConstruct nat_ind 1 [] [tRel 1]]))).

Definition nat_successor_step :=
  compute_step (empty_ext nat_environment) nat_ind nat_declaration
    [tRel 3; tRel 2; tRel 1; tConstruct nat_ind 1 [] [tRel 0]].

Check (ltac:(vm_compute; reflexivity) :
  compute_step (empty_ext nat_environment) nat_ind nat_declaration
    [tRel 3; tRel 2; tRel 1; nat_zero] = Some (tRel 2)).

Check (ltac:(vm_compute; reflexivity) :
  compute_step (empty_ext nat_environment) nat_ind nat_declaration
    [tRel 3; tRel 2; tRel 1; tRel 0] = None).

(** The successor method receives the predecessor, followed by its IH. *)
Check (ltac:(vm_compute; reflexivity) :
  match nat_successor_step with
  | Some value =>
      let '(head, arguments) := application_arguments value in
      match arguments with
      | [predecessor; hypothesis] => Some (head, predecessor, application_arguments hypothesis)
      | _ => None
      end
  | None => None
  end = Some (tRel 1, tRel 0, (tElim nat_ind [] Sort.type0, [tRel 3; tRel 2; tRel 1; tRel 0]))).

(** A partial application cannot compute, even if its last argument is a constructor. *)
Check (ltac:(vm_compute; reflexivity) : compute_step (empty_ext nat_environment) nat_ind nat_declaration
  [tRel 2; tRel 1; nat_zero] = None).

(** Extra arguments belong to application congruence. *)
Example eliminator_extra_arguments :
  (mlet spine <- type_spine (empty_ext nat_environment) nat_ind nat_declaration
    [tRel 3; tRel 2; tRel 1; nat_zero] ;;
  generate_eliminator_reduct direct_induction_hypotheses (empty_ext nat_environment)
    nat_ind [] Sort.type0 (spine ++ firstn 1 spine)) = None.
Proof. reflexivity. Qed.

Definition tree_name : kername := (MPfile ["PElimEliminatorTests"], "tree").
Definition tree_ind := test_block tree_name.
Definition tree_type := tInd tree_ind [] [].

Definition tree_declaration :=
  test_inductive "tree" [] []
    [test_constructor "node"
      [vass (test_binder "children") Sort.type0
        (tProd (test_binder "n") Sort.type0 Sort.type0 nat_type tree_type)] [] tree_type].

Definition tree_environment :=
  empty_ext (add_global_decl nat_environment (tree_name, InductiveDecl tree_declaration)).

Definition tree_step :=
  compute_step tree_environment tree_ind tree_declaration
    [tRel 2; tRel 1; tConstruct tree_ind 0 [] [tRel 0]].

(** The hypothesis is a function whose result recurses on [children n]. *)
Check (ltac:(vm_compute; reflexivity) :
  match tree_step with
  | Some value =>
      match application_arguments value with
      | (method, [children; tLambda _ _ _ domain _ body]) =>
          let '(head, arguments) := application_arguments body in
          match arguments with
          | [motive; method'; recursive_arg] =>
              Some (method, children, domain, head, motive, method', application_arguments recursive_arg)
          | _ => None
          end
      | _ => None
      end
  | None => None
  end = Some (tRel 1, tRel 0, nat_type, tElim tree_ind [] Sort.type0,
    tRel 3, tRel 2, (tRel 1, [tRel 0]))).

Definition indexed_name : kername := (MPfile ["PElimEliminatorTests"], "indexed").
Definition indexed_ind := test_block indexed_name.
Definition indexed_params : context :=
  [vass (test_binder "B") (Sort.super Sort.type0) (tSort Sort.type0);
   vass (test_binder "A") (Sort.super Sort.type0) (tSort Sort.type0)].

Definition indexed_declaration :=
  test_inductive "indexed" indexed_params
    [vass (test_binder "n") Sort.type0 nat_type]
    [test_constructor "node"
      [vass (test_binder "child") Sort.type0 (tInd indexed_ind [] [tRel 1; tRel 1; nat_zero])]
      [nat_zero] (tInd indexed_ind [] [tRel 2; tRel 1; nat_zero])].

Definition indexed_environment :=
  empty_ext (add_global_decl nat_environment (indexed_name, InductiveDecl indexed_declaration)).

Definition indexed_step :=
  compute_step indexed_environment indexed_ind indexed_declaration
    [tRel 4; tRel 3; tRel 2; tRel 1; nat_zero;
      tConstruct indexed_ind 0 [] [tRel 4; tRel 1; tRel 0]].

(** The method gets [B] but the recursive eliminator gets the field's [A]. *)
Check (ltac:(vm_compute; reflexivity) :
  match indexed_step with
  | Some value =>
      let '(head, arguments) := application_arguments value in
      match arguments with
      | [nonuniform; child; hypothesis] => Some (head, nonuniform, child, application_arguments hypothesis)
      | _ => None
      end
  | None => None
  end = Some (tRel 2, tRel 1, tRel 0, (tElim indexed_ind [] Sort.type0,
    [tRel 4; tRel 3; tRel 2; tRel 4; nat_zero; tRel 0]))).
