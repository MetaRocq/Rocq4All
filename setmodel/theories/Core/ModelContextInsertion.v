(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICContextInsertion PCUICSigmaCalculus.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelSound.

(** Work with the caller's interpretation so its global environment and
    semantic typing judgment are shared. *)
Module Type ContextModel (Z : IZFU).
Include ModelSound.ModelSound Z.
End ContextModel.

Module ModelContextInsertion (Import Z : IZFU) (Import M : ContextModel Z).
Import L.
Set Default Goal Selector "!".

(** [ρ] extends [E] by [n] arbitrary values below [h] local variables.
    The inserted values need not belong to any prescribed sets. *)
Definition env_insertion n h (E ρ : nat -> ZFSet) : SProp :=
  (forall i, i < h -> ρ i ≡ E i) ∧
  (forall i, h <= i -> ρ (n + i) ≡ E i).

Section Insertion.
Context (g : genv) (v : valuation) (n h : nat) (E ρ : nat -> ZFSet)
  (ins : env_insertion n h E ρ).

Lemma interp_lift_insertion t :
  interp g v ρ (lift n h t) ≡ interp g v E t.
Proof.
  destruct ins as [locals outer]. rw lift_rename.
  refine (trans (interp_rename _ _ _ _ _) _). apply interp_ext. intro i.
  unfold lift_renaming. destruct (Nat.leb_spec h i) as [ge|lt].
  - exact (outer i ge).
  - exact (locals i lt).
Qed.

Theorem interp_remove_binders t :
  avoids_binders n h t = true ->
  interp g v ρ t ≡ interp g v E (remove_binders n h t).
Proof.
  intro free. rw -(lift_remove_binders n h t free) remove_binders_lift.
  exact (interp_lift_insertion _).
Qed.

(** Semantic typing of the term in the smaller context suffices.
    Only the original assignment [E] must satisfy that context. *)
Theorem semantic_typing_insertion Σ Γ t A :
  avoids_binders n h t = true ->
  Pty Σ g Γ (remove_binders n h t) A ->
  satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
  interp g v ρ t ∈ interp g v E A.
Proof.
  intros free [_ [mem _]] hv sat.
  refine (transpS (fun x => x ∈ _) (sym (interp_remove_binders _ free)) _).
  exact (mem v E hv sat).
Qed.

Theorem semantic_typing_lift Σ Γ t A :
  Pty Σ g Γ t A ->
  satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
  interp g v ρ (lift n h t) ∈ interp g v ρ (lift n h A).
Proof.
  intros [_ [mem _]] hv sat.
  exact (transp2S (fun x X => x ∈ X)
    (sym (interp_lift_insertion t)) (sym (interp_lift_insertion A)) (mem v E hv sat)).
Qed.
End Insertion.
End ModelContextInsertion.
