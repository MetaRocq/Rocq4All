(* Distributed under the terms of the MIT license. *)
(** * Call trees up to pointwise-equal continuations

    [orec_eq t1 t2]: the two call trees make the same calls and return the
    same values, with continuations equal pointwise. Two bodies related
    pointwise by [orec_eq] have the same graph, hence the same partial fixed
    point; no function extensionality is used. *)
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require Import PartialFixpoint PartialFixpointGraph.
Set Default Goal Selector "!".

Section Congruence.
Context {A : Type} {B : A -> Type}.

Fixpoint orec_eq {C : Type} (t1 t2 : orec A B C) : Prop :=
  match t1 with
  | o_ret x => t2 = o_ret x
  | o_grd P k1 => exists k2, t2 = o_grd P k2 /\ forall h, orec_eq (k1 h) (k2 h)
  | o_rec a k1 => exists k2, t2 = o_rec a k2 /\ forall v, orec_eq (k1 v) (k2 v)
  end.

Lemma orec_eq_refl {C} (t : orec A B C) : orec_eq t t.
Proof. induction t as [x|P k ih|a k ih]; cbn; [reflexivity| |]; exists k; split; auto. Qed.

Lemma orec_eq_ret {C} (x : C) t : orec_eq (o_ret x) t <-> t = o_ret x.
Proof. reflexivity. Qed.

Lemma orec_eq_grd {C} (P : hProp) (k1 k2 : P -> orec A B C) :
  (forall h, orec_eq (k1 h) (k2 h)) -> orec_eq (o_grd P k1) (o_grd P k2).
Proof. intros e. exists k2. split; [reflexivity|exact e]. Qed.

Lemma orec_eq_rec {C} a (k1 k2 : B a -> orec A B C) :
  (forall v, orec_eq (k1 v) (k2 v)) -> orec_eq (o_rec a k1) (o_rec a k2).
Proof. intros e. exists k2. split; [reflexivity|exact e]. Qed.

Lemma orec_eq_sym {C} (t1 t2 : orec A B C) : orec_eq t1 t2 -> orec_eq t2 t1.
Proof.
  induction t1 as [x|P k ih|a k ih] in t2 |- *; cbn.
  - intros ->. reflexivity.
  - intros [k2 [-> e]]. exists k. split; [reflexivity|]. intros h. apply ih, e.
  - intros [k2 [-> e]]. exists k. split; [reflexivity|]. intros v. apply ih, e.
Qed.

Lemma orec_eq_bind {C D} (t1 t2 : orec A B C) (k1 k2 : C -> orec A B D) :
  orec_eq t1 t2 -> (forall x, orec_eq (k1 x) (k2 x)) -> orec_eq (orec_bind t1 k1) (orec_bind t2 k2).
Proof.
  intros e ek. induction t1 as [x|P k ih|a k ih] in t2, e |- *; cbn in e.
  - subst t2. cbn. apply ek.
  - destruct e as [k2' [-> e]]. cbn. apply orec_eq_grd. intros h. apply ih, e.
  - destruct e as [k2' [-> e]]. cbn. apply orec_eq_rec. intros v. apply ih, e.
Qed.

Section Bodies.
Context (f g : forall a, orec A B (B a)) (fg : forall a, orec_eq (f a) (g a)).

Lemma orec_graph_eq a (t1 t2 : orec A B (B a)) v :
  orec_eq t1 t2 -> orec_graph f t1 v -> orec_graph g t2 v.
Proof.
  intros e run. revert t2 e. induction run; intros t2 e; cbn in e.
  - subst t2. constructor.
  - destruct e as [k2 [-> e]]. econstructor. eauto.
  - destruct e as [k2 [-> e]]. econstructor; eauto.
Qed.

Lemma graph_eq a v : graph f a v -> graph g a v.
Proof. apply orec_graph_eq, fg. Qed.

Lemma orec_returns_eq {C} (t1 t2 : orec A B C) r :
  orec_eq t1 t2 -> orec_returns f t1 r -> orec_returns g t2 r.
Proof.
  intros e run. revert t2 e. induction run; intros t2 e; cbn in e.
  - subst t2. constructor.
  - destruct e as [k2 [-> e]]. econstructor. eauto.
  - destruct e as [k2 [-> e]]. econstructor; [apply graph_eq; eassumption|eauto].
Qed.
End Bodies.

Lemma graph_eq_iff (f g : forall a, orec A B (B a)) (fg : forall a, orec_eq (f a) (g a)) a v :
  graph f a v <-> graph g a v.
Proof.
  split; [apply graph_eq, fg|]. apply graph_eq. intros b. apply orec_eq_sym, fg.
Qed.

Lemma computational_pfix_eq (f g : forall a, orec A B (B a)) (fg : forall a, orec_eq (f a) (g a)) a v :
  computational_pfix f a ↦ v <-> computational_pfix g a ↦ v.
Proof.
  rewrite <- !computational_pfix_graph_iff. apply graph_eq_iff, fg.
Qed.
End Congruence.
