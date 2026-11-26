(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import Universes PropTypeCumulativity.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary ModelSets.

(** Prop itself fits every semantic Type universe. What fails is the
    existing equation that pushes its lift through an impredicative product:
    the model distinguishes proof-irrelevant products from function graphs. *)
Module PropTypeCumulativityObstruction (Import Z : IZFU).
Module Import M := ModelSets.ModelSets Z.
Module Import L := M.L.

Lemma proposition_in_every_universe n P : P ∈ 𝒫 oneS -> P ∈ 𝕍 n.
Proof. intro h. apply sub_oneS_in_univ. now apply ZFinpower in h. Qed.

Lemma empty_not_in_graph_product n :
  ∅ ∈ setPi n oneS (fun _ => oneS) -> FalseS.
Proof.
  intro h. apply ZFincomp in h. destruct h as [graph _].
  exact (ZFinempty _ (setAppArr_inRel graph empty_in_oneS)).
Qed.

Lemma prop_product_differs_from_type_product n :
  propPi oneS (fun _ => oneS) ≡ setPi n oneS (fun _ => oneS) -> FalseS.
Proof.
  intro equality. apply (empty_not_in_graph_product n).
  refine (transpS (fun X => ∅ ∈ X) equality _).
  apply empty_in_propPi. intros a ha. exact empty_in_oneS.
Qed.

(** Both products fit the very same universe. Thus adding a domain-size
    premise to product distribution repairs its numerical sorting law but
    still does not justify equality in the current model. *)
Lemma small_products_still_differ n :
  (propPi oneS (fun _ => oneS) ∈ 𝕍 n) ∧
  (setPi n oneS (fun _ => oneS) ∈ 𝕍 n) ∧
  (propPi oneS (fun _ => oneS) ≡ setPi n oneS (fun _ => oneS) -> FalseS).
Proof.
  split.
  - apply sub_oneS_in_univ. intros x hx. apply ZFincomp in hx. exact (fstS hx).
  - split.
    + apply setPi_typing; [apply oneS_in_univ | ].
      intros a ha. apply oneS_in_univ.
    + apply prop_product_differs_from_type_product.
Qed.

Definition numerical_sort (s : Sort.t_ nat) : ZFSet :=
  match s with Sort.sType n => 𝕍 n | _ => 𝒫 oneS end.

(** Semantic sort inclusion is possible without any product-distribution
    equation. This checks a positive ingredient shared by the alternatives. *)
Lemma candidate_sort_inclusion s t :
  PropTypeCumulativity.leq (fun x y : nat => (x <= y)%nat) s t ->
  numerical_sort s ⊂ numerical_sort t.
Proof.
  destruct s, t; cbn; intros below X member; try contradiction; try exact member.
  - exact (proposition_in_every_universe _ _ member).
  - exact (univ_le_incl below _ member).
Qed.

End PropTypeCumulativityObstruction.
