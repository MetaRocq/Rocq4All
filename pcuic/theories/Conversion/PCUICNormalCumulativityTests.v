(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICNormalForms PCUICNormalCumulativity.

Local Definition phi := UnivConstraintSet.empty.
Local Definition type0 := Sort.type0.
Local Definition type1 := Sort.super type0.
Local Definition type2 := Sort.super type1.

Example universe_promotion :
  normal_form_leqb phi (nfSort type0) (nfSort type1) = true.
Proof. vm_compute. reflexivity. Qed.

Example universe_promotion_is_directional :
  normal_form_leqb phi (nfSort type1) (nfSort type0) = false.
Proof. vm_compute. reflexivity. Qed.

Example universe_promotion_is_not_conversion :
  normal_form_eqb phi (nfSort type0) (nfSort type1) = false.
Proof. vm_compute. reflexivity. Qed.

Example product_codomain_promotion :
  normal_form_leqb phi
    (nfProd Relevant type1 type1 (nfSort type0) (nfSort type0))
    (nfProd Relevant type1 type2 (nfSort type0) (nfSort type1)) = true.
Proof. vm_compute. reflexivity. Qed.

Example product_domain_is_invariant :
  normal_form_leqb phi
    (nfProd Relevant type1 type1 (nfSort type0) (nfSort type0))
    (nfProd Relevant type2 type1 (nfSort type1) (nfSort type0)) = false.
Proof. vm_compute. reflexivity. Qed.

Example product_relevance_is_invariant :
  normal_form_leqb phi
    (nfProd Relevant type1 type1 (nfSort type0) (nfSort type0))
    (nfProd Irrelevant type1 type1 (nfSort type0) (nfSort type0)) = false.
Proof. vm_compute. reflexivity. Qed.

Example sprop_is_separate :
  normal_form_leqb phi (nfSort Sort.sSProp) (nfSort type0) = false.
Proof. vm_compute. reflexivity. Qed.

Example instance_comparison_stays_invariant :
  normal_form_leqb phi (nfUniverse (Universe.make LevelExpr.set))
    (nfUniverse (Universe.succ (Universe.make LevelExpr.set))) = false.
Proof. vm_compute. reflexivity. Qed.

Local Definition u := Universe.make (Level.lvar 0, 0).
Local Definition v := Universe.make (Level.lvar 1, 0).
Local Definition ordered :=
  UnivConstraintSet.singleton (u, UnivConstraintType.ConstraintType.Le, v).

Example constrained_promotion :
  normal_form_leqb ordered (nfSort (Sort.sType u)) (nfSort (Sort.sType v)) = true.
Proof. vm_compute. reflexivity. Qed.

Example unconstrained_promotion_is_rejected :
  normal_form_leqb phi (nfSort (Sort.sType u)) (nfSort (Sort.sType v)) = false.
Proof. vm_compute. reflexivity. Qed.

Example one_way_constraint_is_not_conversion :
  normal_form_eqb ordered (nfSort (Sort.sType u)) (nfSort (Sort.sType v)) = false.
Proof. vm_compute. reflexivity. Qed.
