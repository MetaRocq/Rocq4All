(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICReflect.

(** Inserting [n] binders below [h] local variables acts by [lift n h].
    To test whether a term is in its image, first try removing those
    binders. Substitution uses a dummy variable for each removed slot.
    This candidate is meaningful only if lifting it back recovers the
    entire term, including annotations. *)
Definition remove_binders n h := subst (repeat (tRel 0) n) h.
Definition avoids_binders n h t := lift n h (remove_binders n h t) == t.

Lemma remove_binders_lift n h t :
  remove_binders n h (lift n h t) = t.
Proof. unfold remove_binders. apply simpl_subst_k. now rw repeat_length. Qed.

Lemma lift_remove_binders n h t :
  avoids_binders n h t = true -> lift n h (remove_binders n h t) = t.
Proof. exact (eqb_eq _ _). Qed.

Theorem avoids_binders_iff_lift n h t :
  avoids_binders n h t = true <-> exists u, t = lift n h u.
Proof.
  split.
  - intro e. exists (remove_binders n h t). symmetry. now apply lift_remove_binders.
  - intros [u ->]. unfold avoids_binders. rw remove_binders_lift. apply eqb_refl.
Qed.
