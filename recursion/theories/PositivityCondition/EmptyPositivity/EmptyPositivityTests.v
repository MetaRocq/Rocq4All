(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import EmptyPositivity.

Section Policy.
Context (Σ : global_env_ext) (kn : kername).

Definition empty_positivity_component (constructors : list constructor_body) :
    one_inductive_body :=
  {| ind_name := "component"; ind_indices := []; ind_sort := sProp;
     ind_type := tSort sProp; ind_type_sort := Sort.super sProp;
     ind_kelim := Some IntoAny; ind_ctors := constructors; ind_projs := [];
     ind_relevance := Relevant |}.

Definition empty_positivity_block (components : list one_inductive_body) :
    mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := components; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition empty_positivity_test_constructor : constructor_body :=
  {| cstr_name := "constructor"; cstr_args := []; cstr_indices := [];
     cstr_type := tInd (mkInd kn 0) [] []; cstr_arity := 0 |}.

Example empty_positivity_accepts_empty_component :
  empty_positivity_checker Σ kn
    (empty_positivity_block [empty_positivity_component []]) = true.
Proof. reflexivity. Qed.

Example empty_positivity_rejects_constructor :
  empty_positivity_checker Σ kn
    (empty_positivity_block
      [empty_positivity_component [empty_positivity_test_constructor]]) = false.
Proof. reflexivity. Qed.

Example empty_positivity_rejects_two_empty_components :
  empty_positivity_checker Σ kn
    (empty_positivity_block
      [empty_positivity_component []; empty_positivity_component []]) = false.
Proof. reflexivity. Qed.

Example empty_positivity_rejects_no_components :
  empty_positivity_checker Σ kn (empty_positivity_block []) = false.
Proof. reflexivity. Qed.
End Policy.
