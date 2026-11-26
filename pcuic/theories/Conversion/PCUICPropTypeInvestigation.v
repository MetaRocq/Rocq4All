(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List.
From MetaRocq.Common Require Import BasicAst Universes PropTypeCumulativity.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms.
Import ListNotations.

(** Probes of the existing algorithms on shapes that a Prop-to-Type
    extension would introduce. These do not assert that these inputs have
    the required typing in the current, family-preserving calculus. *)
Module PropTypeInvestigation.
Module C := MetaRocq.Common.PropTypeCumulativity.PropTypeCumulativity.

Definition proof_product :=
  nfProd Relevant Sort.type0 Sort.sProp (nfRel 0) (nfRel 2).
Definition data_product :=
  nfProd Relevant Sort.type0 Sort.type0 (nfRel 0)
    (nfUp Sort.sProp Sort.type0 (nfRel 2)).

Example product_elements_comparison_erases_crossing :
  normal_type_el_eqb UnivConstraintSet.empty
    Sort.type0 (nfUp Sort.sProp Sort.type0 proof_product)
    Sort.type0 data_product = true.
Proof. vm_compute; reflexivity. Qed.

Example product_term_comparison_keeps_crossing :
  normal_form_eqb UnivConstraintSet.empty
    (nfUp Sort.sProp Sort.type0 proof_product) data_product = false.
Proof. vm_compute; reflexivity. Qed.

Example field_elimination_policy_changes :
  elim_sort_prop_ind Finite [[Sort.sProp]] = IntoAny /\
  elim_sort_prop_ind Finite [[Sort.type0]] = IntoProp.
Proof. split; reflexivity. Qed.

(** Field-sort transport needs a monotonicity argument, not equality of
    the two policies. Lower inferred sorts permit at least the eliminations
    permitted by larger declared sorts. *)
Lemma field_elimination_lower R finite ss tt :
  Forall2 (Forall2 (C.leq R)) ss tt -> forall permission,
  allowed_eliminations_subset permission (elim_sort_prop_ind finite tt) = true ->
  allowed_eliminations_subset permission (elim_sort_prop_ind finite ss) = true.
Proof.
  intros related permission; destruct related; cbn; [auto | ].
  destruct related; cbn; [ | auto].
  pose proof (C.propositional_fields_lower R _ _ H) as lower.
  destruct (forallb Sort.is_propositional x),
    (forallb Sort.is_propositional y); cbn in *;
    destruct permission; cbn; intuition discriminate.
Qed.

End PropTypeInvestigation.
