(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PElim Require Import PElimAst PElimInduction PElimRenameDef.

Local Lemma list_pointwise_map_eq {A B} (f g : A -> B) l :
  All (fun t => f t = g t) l -> map f l = map g l.
Proof. induction 1; cbn; congruence. Qed.

Lemma up_renaming_ext f g :
  (forall i, f i = g i) -> forall i, up_renaming f i = up_renaming g i.
Proof. intros agree [|i]; cbn; congruence. Qed.

Lemma rename_ext f g t :
  (forall i, f i = g i) -> rename f t = rename g t.
Proof.
  revert f g. induction t using term_nested_ind; intros f g agree; cbn; try reflexivity.
  all: try solve [f_equal; eauto using up_renaming_ext
    | f_equal; try solve [eauto]; apply list_pointwise_map_eq;
      eapply All_impl; [eassumption|]; intros x ih; exact (ih _ _ agree)].
  destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
  destruct a. cbn in *. unfold mapu_array_model. cbn.
  destruct X as [type_rename [default_rename terms_rename]].
  rw (type_rename _ _ agree) (default_rename _ _ agree).
  f_equal. f_equal. f_equal. f_equal.
  apply list_pointwise_map_eq. eapply All_impl; [exact terms_rename|].
  intros t ih. exact (ih _ _ agree).
Qed.

(** The renaming that inserts [n] slots before the variables at cutoff [k]. *)
Definition lift_renaming n k i := if Nat.leb k i then n + i else i.

Lemma up_lift_renaming n k i :
  up_renaming (lift_renaming n k) i = lift_renaming n (S k) i.
Proof.
  destruct i as [|i]; [reflexivity|].
  unfold up_renaming, lift_renaming.
  change (S (if k <=? i then n + i else i) = if k <=? i then n + S i else S i).
  destruct (Nat.leb k i); lia.
Qed.

Lemma rename_lift n k t :
  rename (lift_renaming n k) t = lift n k t.
Proof.
  revert n k. induction t using term_nested_ind; intros width cutoff; cbn; try reflexivity.
  all: try solve [f_equal; first [solve [eauto] |
    etransitivity; [eapply rename_ext, up_lift_renaming|eauto]]
    | f_equal; try solve [eauto]; apply list_pointwise_map_eq;
      eapply All_impl; [eassumption|]; intros x ih; apply ih].
  destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
  destruct a. cbn in *. unfold mapu_array_model. cbn.
  destruct X as [type_rename [default_rename terms_rename]].
  rw type_rename default_rename. f_equal. f_equal. f_equal. f_equal.
  apply list_pointwise_map_eq. eapply All_impl; [exact terms_rename|].
  intros t ih. apply ih.
Qed.

Lemma rename_arity_concl f T : arity_concl (rename f T) = arity_concl T.
Proof. induction T in f |- *; cbn; auto. Qed.

Lemma rename_arity_up_sort f B s' : arity_up_sort (rename f B) s' = arity_up_sort B s'.
Proof. induction B in f |- *; cbn; auto. now rw IHB2. Qed.

Lemma rename_arity_up f T s' : rename f (arity_up T s') = arity_up (rename f T) s'.
Proof.
  induction T in f |- *; cbn; auto.
  now rw IHT2 rename_arity_up_sort.
Qed.

Lemma rename_arity_relevant f T : arity_relevant (rename f T) = arity_relevant T.
Proof. induction T in f |- *; cbn; auto. now rw IHT2. Qed.

Lemma rename_up_at f T s' g : rename f (up_at T s' g) = up_at (rename f T) s' (rename f g).
Proof. destruct T; reflexivity. Qed.
