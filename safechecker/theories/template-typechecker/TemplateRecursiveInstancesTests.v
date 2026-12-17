(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateRecursiveInstances.

(** Name of the mutual block used by the recursive-instance regression tests. *)
Definition kn : kername := (MPfile ["RecursiveInstancesTests"], "block").

(** These raw terms exercise the occurrence check independently of typing.
    The wrong instance appears below an unrelated inductive and to the left
    of a product. *)
Definition universe_test_nested_domain (u : Instance.t) : term :=
  let foreign := (MPfile ["EliminatorTests"], "foreign") in
  let nested := tInd (mkInd foreign 0) [] [tInd (mkInd kn 1) u []] in
  tProd (mkBindAnn nAnon Relevant) Sort.type0 Sort.type0 nested (tInd (mkInd kn 0) [] []).

(** Accept recursive occurrences at the block’s abstract universe instance. *)
Example universe_check_accepts_abstract_instance :
  check_recursive_instances kn [] (universe_test_nested_domain []) = true.
Proof. reflexivity. Qed.

(** Reject a different recursive instance even beneath a foreign head in a product domain. *)
Example universe_check_rejects_nonabstract_instance :
  check_recursive_instances kn []
    (universe_test_nested_domain (Instance.of_level_instance [Level.lvar 0])) = false.
Proof. reflexivity. Qed.

(** Inspect the ascribed type of a Template cast when checking recursive instances. *)
Example template_universe_check_inspects_cast_type :
  template_check_recursive_instances kn []
    (Ast.tCast (Ast.tRel 0) Cast
      (Ast.tInd (mkInd kn 0) (Instance.of_level_instance [Level.lvar 0]))) = false.
Proof. reflexivity. Qed.
