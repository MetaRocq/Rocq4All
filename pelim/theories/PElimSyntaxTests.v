(* Distributed under the terms of the MIT license. *)
(** Definitional regressions for eliminator arguments and binder operations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require NatLit.
From MetaRocq.PElim Require Import PElimAst PElimRenameDef.

Definition nat_ind : inductive := mkInd (MPfile ["PElimSyntaxTests"], "nat") 0.
Definition vector_ind : inductive := mkInd (MPfile ["PElimSyntaxTests"], "vector") 0.
Definition anonymous : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.

(** Syntax-operation tests use closed placeholder annotation types.
    These applications are raw syntax, not typing examples. *)
Definition test_argument (arg : term) : app_annot :=
  mk_app_annot anonymous Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) arg.

(** A bare head is closed and unaffected by local-variable operations. *)
Check (eq_refl : lift 2 0 (tElim nat_ind [] Sort.type0) = tElim nat_ind [] Sort.type0).
Check (eq_refl : rename S (tElim nat_ind [] Sort.type0) = tElim nat_ind [] Sort.type0).
Check (eq_refl : subst [tRel 0] 0 (tElim nat_ind [] Sort.type0) = tElim nat_ind [] Sort.type0).

(** A partial application need not yet contain the scrutinee. *)
Definition nat_partial_elimination (motive zero_method successor_method : term) : term :=
  mkApps (tElim nat_ind [] Sort.type0)
    (map test_argument [motive; zero_method; successor_method]).

(** A natural-number eliminator has one motive, two methods and the argument. *)
Definition nat_elimination (motive zero_method successor_method n : term) : term :=
  mkApps (tElim nat_ind [] Sort.type0)
    (map test_argument [motive; zero_method; successor_method; n]).

Check (eq_refl :
  lift 2 0 (nat_elimination (tRel 3) (tRel 2) (tRel 1) (tRel 0)) =
  nat_elimination (tRel 5) (tRel 4) (tRel 3) (tRel 2)).

Check (eq_refl :
  subst [tSort Sort.type0] 0
    (nat_elimination (tRel 3) (tRel 2) (tRel 1) (tRel 0)) =
  nat_elimination (tRel 2) (tRel 1) (tRel 0) (tSort Sort.type0)).

Check (eq_refl :
  rename S (nat_elimination (tRel 3) (tRel 2) (tRel 1) (tRel 0)) =
  nat_elimination (tRel 4) (tRel 3) (tRel 2) (tRel 1)).

(** Vector elimination adds a uniform argument and an index before the vector. *)
Definition vector_elimination (A motive nil_method cons_method n v : term) : term :=
  mkApps (tElim vector_ind [] Sort.type0)
    (map test_argument [A; motive; nil_method; cons_method; n; v]).

Check (eq_refl :
  lift 1 0 (vector_elimination (tRel 5) (tRel 4) (tRel 3) (tRel 2) (tRel 1) (tRel 0)) =
  vector_elimination (tRel 6) (tRel 5) (tRel 4) (tRel 3) (tRel 2) (tRel 1)).

Check (eq_refl :
  closedn 6 (vector_elimination (tRel 5) (tRel 4) (tRel 3) (tRel 2) (tRel 1) (tRel 0)) = true).
Check (eq_refl :
  closedn 5 (vector_elimination (tRel 5) (tRel 4) (tRel 3) (tRel 2) (tRel 1) (tRel 0)) = false).

(** An enclosing lambda binds variables in each argument, not between arguments. *)
Definition bound_elimination : term :=
  tLambda anonymous Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0)
    (nat_elimination (tRel 1) (tRel 0) (tRel 1) (tRel 0)).

Check (eq_refl :
  rename S bound_elimination =
  tLambda anonymous Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0)
    (nat_elimination (tRel 2) (tRel 0) (tRel 2) (tRel 0))).

(** Universe substitution reaches the head instance and elimination sort. *)
Section UniverseSubstitution.
  Context (u ui : Instance.t) (s : sort).

  Check (eq_refl :
    subst_instance_constr u (tElim vector_ind ui s) =
    tElim vector_ind (subst_instance_instance u ui) (subst_instance_sort u s)).
End UniverseSubstitution.

(** Both the stored arity and the lifted term contribute to scoping. *)
Example arity_lift_checks_its_annotation :
  closedn 0 (tUpA (tRel 0) Sort.type0 (tSort Sort.type0)) = false.
Proof. reflexivity. Qed.

Example arity_lift_renames_both_terms :
  rename S (tUpA (tRel 0) Sort.type0 (tRel 1)) =
  tUpA (tRel 1) Sort.type0 (tRel 2).
Proof. reflexivity. Qed.

Example universe_lift_substitutes_its_body :
  subst0 [tSort Sort.type0] (tUp Sort.type0 Sort.type1 (tRel 0)) =
  tUp Sort.type0 Sort.type1 (tSort Sort.type0).
Proof. reflexivity. Qed.

Example native_literal_mentions_its_inductive :
  no_ind_occ nat_ind.(inductive_mind) (tNat nat_ind (NatLit.NatLit 0%N)) = false.
Proof. reflexivity. Qed.
