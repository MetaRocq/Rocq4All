(* Distributed under the terms of the MIT license. *)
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

End PropTypeCumulativityObstruction.
