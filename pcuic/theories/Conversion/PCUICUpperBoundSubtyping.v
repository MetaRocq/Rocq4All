(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICSigmaCalculus
  PCUICUpperBoundEquality PCUICUpperBoundModel PCUICUpperBoundInjectivity.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

(** Cumulative comparison modulo beta conversion. Product domains are
    invariant and codomains covariant. Transitivity is proved rather than
    included as a constructor, so inversion exposes a genuine head rule. *)
Section ModelSubtyping.
Context (Σ : global_env_ext).
Local Abbreviation join := (um_join Σ).
Inductive um_subtype : upper_model -> upper_model -> Prop :=
| ums_equal A B : join A B -> um_subtype A B
| ums_sort A B s r : join A (um_sort s) -> leq_sort Σ s r ->
    join (um_sort r) B -> um_subtype A B
| ums_prod A B rel D C D' C' :
    join A (um_prod rel D C) -> join (um_prod rel D' C') B ->
    join D D' -> um_subtype C C' -> um_subtype A B.

Lemma um_subtype_compat {A B} : um_subtype A B -> forall A' B',
  join A' A -> join B B' -> um_subtype A' B'.
Proof.
  intro sub. destruct sub; intros X Y left right.
  - apply ums_equal. eapply um_join_trans; [exact left|]. eapply um_join_trans; eassumption.
  - eapply ums_sort; [eapply um_join_trans; eassumption|eassumption|eapply um_join_trans; eassumption].
  - eapply ums_prod; [eapply um_join_trans; eassumption|eapply um_join_trans; eassumption|eassumption|eassumption].
Qed.

Theorem um_subtype_trans {A B} : um_subtype A B -> forall C, um_subtype B C -> um_subtype A C.
Proof.
  intro first. induction first as [A B eq | A B s r left order right |
    A B rel D C D' C' left right domains bodies IH]; intros Z second.
  - eapply um_subtype_compat; [exact second|exact eq|apply um_join_refl].
  - destruct second as [B Z eq | B Z s' r' left' order' right' |
      B Z rel D C D' C' left' right' domains bodies].
    + eapply um_subtype_compat; [eapply ums_sort; eassumption|apply um_join_refl|exact eq].
    + pose proof (um_join_sorts (um_join_trans Σ right left')) as same.
      eapply ums_sort; [exact left| |exact right'].
      etransitivity; [exact order|]. etransitivity; [apply eq_leq_sort; exact same|exact order'].
    + exfalso. exact (um_join_sort_product (um_join_trans Σ right left')).
  - destruct second as [B Z eq | B Z s r left' order right' |
      B Z rel' E F E' F' left' right' domains' bodies'].
    + eapply um_subtype_compat; [eapply ums_prod; eassumption|apply um_join_refl|exact eq].
    + exfalso. apply (um_join_sort_product (um_join_sym Σ (um_join_trans Σ right left'))).
    + destruct (um_join_products (um_join_trans Σ right left')) as [same [dom cod]]. subst rel'.
      eapply ums_prod; [exact left|exact right'| |].
      * eapply um_join_trans; [exact domains|]. eapply um_join_trans; eassumption.
      * apply IH. eapply um_subtype_compat; [exact bodies'|exact cod|apply um_join_refl].
Qed.

Lemma um_subtype_sort_source {s B} : um_subtype (um_sort s) B ->
  exists r, join B (um_sort r) /\ leq_sort Σ s r.
Proof.
  intro sub. inversion sub; subst.
  - exists s. split; [apply um_join_sym; assumption|reflexivity].
  - eexists. split; [apply um_join_sym; eassumption|].
    etransitivity; [apply eq_leq_sort, um_join_sorts; eassumption|eassumption].
  - exfalso. eapply um_join_sort_product; eassumption.
Qed.
Lemma um_subtype_sorts {s r} : um_subtype (um_sort s) (um_sort r) -> leq_sort Σ s r.
Proof.
  intro sub. destruct (um_subtype_sort_source sub) as [q [same order]].
  etransitivity; [exact order|]. apply eq_leq_sort. symmetry. apply um_join_sorts. exact same.
Qed.
Lemma um_subtype_sort_product {s rel A B} : ~ um_subtype (um_sort s) (um_prod rel A B).
Proof.
  intro sub. destruct (um_subtype_sort_source sub) as [q [same _]].
  exact (um_join_sort_product (um_join_sym Σ same)).
Qed.
Lemma um_subtype_product_sort {s rel A B} : ~ um_subtype (um_prod rel A B) (um_sort s).
Proof.
  intro sub. inversion sub; subst.
  - eapply um_join_sort_product, um_join_sym; eassumption.
  - eapply um_join_sort_product, um_join_sym; eassumption.
  - eapply um_join_sort_product, um_join_sym; eassumption.
Qed.

Theorem um_subtype_products {rel A B rel' A' B'} :
  um_subtype (um_prod rel A B) (um_prod rel' A' B') ->
  rel = rel' /\ join A A' /\ um_subtype B B'.
Proof.
  intro sub. inversion sub; subst.
  - destruct (um_join_products H) as [same [dom cod]]. split; [exact same|].
    split; [exact dom|apply ums_equal; exact cod].
  - exfalso. eapply um_join_sort_product, um_join_sym; eassumption.
  - match goal with
    | left : join (um_prod _ _ _) (um_prod _ _ _),
      right : join (um_prod _ _ _) (um_prod _ _ _) |- _ =>
      destruct (um_join_products left) as [rl [dl cl]];
      destruct (um_join_products right) as [rr [dr cr]]
    end.
    split; [congruence|]. split.
    + eapply um_join_trans; [exact dl|]. eapply um_join_trans; eassumption.
    + eapply um_subtype_compat; eassumption.
Qed.

Lemma um_steps_inst {A B} : um_steps Σ A B -> forall σ,
  um_steps Σ (um_inst σ A) (um_inst σ B).
Proof.
  intro steps. induction steps; intro σ; [constructor|].
  eapply ums_step; [apply (um_parallel_inst Σ H); intro i; apply um_parallel_refl|apply IHsteps].
Qed.
Lemma um_join_inst {A B} : join A B -> forall σ, join (um_inst σ A) (um_inst σ B).
Proof. intros [w [left right]] σ. exists (um_inst σ w). split; apply um_steps_inst; assumption. Qed.
Theorem um_subtype_inst {A B} : um_subtype A B -> forall σ,
  um_subtype (um_inst σ A) (um_inst σ B).
Proof.
  intro sub. induction sub; intro σ.
  - apply ums_equal, um_join_inst. assumption.
  - eapply ums_sort; [exact (um_join_inst H σ)|exact H0|exact (um_join_inst H1 σ)].
  - eapply ums_prod; [exact (um_join_inst H σ)|exact (um_join_inst H0 σ)|apply um_join_inst; assumption|apply IHsub].
Qed.
Theorem um_subtype_antisym {A B} : um_subtype A B -> um_subtype B A -> join A B.
Proof.
  intro first. induction first as [A B equal | A B s r left order right |
    A B rel D C D' C' left right domains bodies IH]; intro second.
  - exact equal.
  - assert (back : um_subtype (um_sort r) (um_sort s)).
    { eapply um_subtype_compat; [exact second|exact right|exact left]. }
    pose proof (um_subtype_sorts back) as reverse.
    assert (same : eq_sort Σ s r) by (apply leq_sort_antisym; assumption).
    eapply um_join_trans; [exact left|]. eapply um_join_trans; [|exact right].
    apply um_join_parallel, ump_sort. exact same.
  - assert (back : um_subtype (um_prod rel D' C') (um_prod rel D C)).
    { eapply um_subtype_compat; [exact second|exact right|exact left]. }
    destruct (um_subtype_products back) as [_ [_ reverse]].
    eapply um_join_trans; [exact left|]. eapply um_join_trans; [|exact right].
    apply um_join_prod; [exact domains|apply IH; exact reverse].
Qed.
End ModelSubtyping.

(** The model forgets unsupported constructors. Semantic inversion back to
    raw syntax is therefore restricted to the supported fragment, as for
    conversion. This relation alone is not a raw type checker. *)
Definition upper_subtype Σ A B := um_subtype Σ (upper_erase A) (upper_erase B).
Section RawSubtyping.
Context {Σ : global_env_ext}.
Lemma upper_subtype_conversion {A B} : upper_conversion Σ A B -> upper_subtype Σ A B.
Proof. intro equal. apply ums_equal, upper_conversion_model. exact equal. Qed.
Lemma upper_subtype_refl A : upper_subtype Σ A A.
Proof. apply ums_equal, um_join_refl. Qed.
Lemma upper_subtype_trans {A B C} : upper_subtype Σ A B -> upper_subtype Σ B C -> upper_subtype Σ A C.
Proof. intros first second. exact (um_subtype_trans Σ first _ second). Qed.
Lemma upper_subtype_compat {A B A' B'} : upper_conversion Σ A' A ->
  upper_subtype Σ A B -> upper_conversion Σ B B' -> upper_subtype Σ A' B'.
Proof. intros left sub right. eapply um_subtype_compat; [exact sub|apply upper_conversion_model; exact left|apply upper_conversion_model; exact right]. Qed.
Lemma upper_subtype_sort {s r} : leq_sort Σ s r -> upper_subtype Σ (tSort s) (tSort r).
Proof. intro order. eapply ums_sort; [apply um_join_refl|exact order|apply um_join_refl]. Qed.
Lemma upper_subtype_sort_inv {s r} : upper_subtype Σ (tSort s) (tSort r) -> leq_sort Σ s r.
Proof. apply um_subtype_sorts. Qed.
Lemma upper_subtype_sort_product {s na sa sb A B} : ~ upper_subtype Σ (tSort s) (tProd na sa sb A B).
Proof. apply um_subtype_sort_product. Qed.
Lemma upper_subtype_product_sort {s na sa sb A B} : ~ upper_subtype Σ (tProd na sa sb A B) (tSort s).
Proof. apply um_subtype_product_sort. Qed.
Lemma upper_subtype_prod {na nb sa sb sa' sb' A B A' B'} :
  eq_binder_annot na nb -> upper_conversion Σ A A' -> upper_subtype Σ B B' ->
  upper_subtype Σ (tProd na sa sb A B) (tProd nb sa' sb' A' B').
Proof.
  intros rel dom cod. unfold upper_subtype; cbn [upper_erase]. unfold eq_binder_annot in rel. rw rel.
  eapply ums_prod; [apply um_join_refl|apply um_join_refl|apply upper_conversion_model; exact dom|exact cod].
Qed.
Theorem upper_subtype_product_inv {na nb sa sb sa' sb' A B A' B'} :
  upper_fragment (tProd na sa sb A B) -> upper_fragment (tProd nb sa' sb' A' B') ->
  upper_subtype Σ (tProd na sa sb A B) (tProd nb sa' sb' A' B') ->
  eq_binder_annot na nb /\ upper_conversion Σ A A' /\ upper_subtype Σ B B'.
Proof.
  intros left right sub. inversion left; inversion right; subst.
  destruct (um_subtype_products Σ sub) as [rel [dom cod]].
  split; [exact rel|]. split; [apply upper_conversion_model_iff; assumption|exact cod].
Qed.
Theorem upper_subtype_substitution {A B} : upper_subtype Σ A B -> forall σ,
  upper_subtype Σ A.[σ] B.[σ].
Proof. intros sub σ. unfold upper_subtype. rw !upper_erase_inst. apply um_subtype_inst. exact sub. Qed.
Theorem upper_subtype_antisym {A B} : upper_fragment A -> upper_fragment B ->
  upper_subtype Σ A B -> upper_subtype Σ B A -> upper_conversion Σ A B.
Proof.
  intros left right forward backward. apply upper_conversion_model_iff; try assumption.
  eapply um_subtype_antisym; eassumption.
Qed.
Lemma upper_subtype_sort_source {s B} : upper_fragment B -> upper_subtype Σ (tSort s) B ->
  exists r, upper_conversion Σ B (tSort r) /\ leq_sort Σ s r.
Proof.
  intros fragment sub. destruct (um_subtype_sort_source Σ sub) as [r [same order]].
  exists r. split; [apply upper_conversion_model_iff; auto; constructor|exact order].
Qed.
End RawSubtyping.
