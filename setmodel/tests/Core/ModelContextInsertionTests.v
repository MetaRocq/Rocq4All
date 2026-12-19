(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICContextInsertion.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSound ModelContextInsertion.

(** Two new slots follow the first local. Under the lambda they have
    indices 2 and 3. Only the cached codomain uses an outer variable. *)
Definition cached i := tLambda (mkBindAnn nAnon Relevant) Sort.type0 Sort.type0
  (tRel 0) (tRel i) (tRel 0).

Example insertion_under_lambda :
  avoids_binders 2 1 (cached 2) = false /\
  avoids_binders 2 1 (cached 3) = false /\
  avoids_binders 2 1 (cached 4) = true /\
  remove_binders 2 1 (cached 4) = cached 2.
Proof. vm_compute. repeat split; reflexivity. Qed.

Module InsertionTests (Import Z : IZFU).
Module M := ModelSound.ModelSound Z.
Module I := ModelContextInsertion Z M.
Import M L.

Definition insert_two (E : nat -> ZFSet) (x y : ZFSet) (i : nat) :=
  match i with
  | 0 => E 0
  | 1 => x
  | 2 => y
  | S (S (S j)) => E (S j)
  end.

Lemma insert_two_env E x y : I.env_insertion 2 1 E (insert_two E x y).
Proof.
  split.
  - intros i hi. replace i with 0 by lia. reflexivity.
  - intros [|i] hi; [lia|reflexivity].
Qed.

Example arbitrary_inserted_values g v E x y :
  interp g v (insert_two E x y) (cached 4) ≡ interp g v E (cached 2).
Proof.
  exact (I.interp_remove_binders g v _ _ _ _ (insert_two_env E x y) (cached 4)
    (proj1 (proj2 (proj2 insertion_under_lambda)))).
Qed.
Example insert_two_typing Σ g Γ t A v E x y :
  Pty Σ g Γ t A ->
  satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
  interp g v (insert_two E x y) (lift 2 1 t) ∈
  interp g v (insert_two E x y) (lift 2 1 A).
Proof. exact (I.semantic_typing_lift g v _ _ _ _ (insert_two_env E x y) Σ Γ t A). Qed.

End InsertionTests.
