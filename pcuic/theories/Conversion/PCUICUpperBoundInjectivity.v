(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICSigmaCalculus
  PCUICUpperBoundEquality PCUICUpperBoundModel.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

Section ModelFacts.
Context {Σ : global_env_ext}.
Local Abbreviation par := (um_parallel Σ).
Local Abbreviation steps := (um_steps Σ).
Local Abbreviation join := (um_join Σ).

Lemma um_steps_map {F : upper_model -> upper_model} :
  (forall t u, par t u -> par (F t) (F u)) ->
  forall t u, steps t u -> steps (F t) (F u).
Proof. intros compatible t u h. induction h; [constructor|eapply ums_step; eauto]. Qed.
Lemma um_steps_prod {r A A' B B'} : steps A A' -> steps B B' ->
  steps (um_prod r A B) (um_prod r A' B').
Proof.
  intros a b. eapply um_steps_trans.
  - apply (um_steps_map (F := fun x => um_prod r x B)); [intros; constructor; auto using um_parallel_refl|exact a].
  - apply (um_steps_map (F := fun x => um_prod r A' x)); [intros; constructor; auto using um_parallel_refl|exact b].
Qed.
Lemma um_steps_lam {r A A' B B' t t'} : steps A A' -> steps B B' -> steps t t' ->
  steps (um_lam r A B t) (um_lam r A' B' t').
Proof.
  intros a b body. eapply um_steps_trans.
  - apply (um_steps_map (F := fun x => um_lam r x B t)); [intros; constructor; auto using um_parallel_refl|exact a].
  - eapply um_steps_trans.
    + apply (um_steps_map (F := fun x => um_lam r A' x t)); [intros; constructor; auto using um_parallel_refl|exact b].
    + apply (um_steps_map (F := fun x => um_lam r A' B' x)); [intros; constructor; auto using um_parallel_refl|exact body].
Qed.
Lemma um_steps_app {r A A' B B' f f' u u'} : steps A A' -> steps B B' -> steps f f' -> steps u u' ->
  steps (um_app r A B f u) (um_app r A' B' f' u').
Proof.
  intros a b fn arg. eapply um_steps_trans.
  - apply (um_steps_map (F := fun x => um_app r x B f u)); [intros; apply ump_app; auto using um_parallel_refl|exact a].
  - eapply um_steps_trans.
    + apply (um_steps_map (F := fun x => um_app r A' x f u)); [intros; apply ump_app; auto using um_parallel_refl|exact b].
    + eapply um_steps_trans.
      * apply (um_steps_map (F := fun x => um_app r A' B' x u)); [intros; apply ump_app; auto using um_parallel_refl|exact fn].
      * apply (um_steps_map (F := fun x => um_app r A' B' f' x)); [intros; apply ump_app; auto using um_parallel_refl|exact arg].
Qed.
Lemma um_join_prod {r A A' B B'} : join A A' -> join B B' -> join (um_prod r A B) (um_prod r A' B').
Proof. intros [a [a1 a2]] [b [b1 b2]]. exists (um_prod r a b). split; apply um_steps_prod; assumption. Qed.
Lemma um_join_lam {r A A' B B' t t'} : join A A' -> join B B' -> join t t' ->
  join (um_lam r A B t) (um_lam r A' B' t').
Proof.
  intros [a [a1 a2]] [b [b1 b2]] [c [c1 c2]]. exists (um_lam r a b c).
  split; apply um_steps_lam; assumption.
Qed.
Lemma um_join_app {r A A' B B' f f' u u'} : join A A' -> join B B' -> join f f' -> join u u' ->
  join (um_app r A B f u) (um_app r A' B' f' u').
Proof.
  intros [a [a1 a2]] [b [b1 b2]] [c [c1 c2]] [d [d1 d2]]. exists (um_app r a b c d).
  split; apply um_steps_app; assumption.
Qed.

Lemma um_steps_product_shape {r A B w} : steps (um_prod r A B) w ->
  exists A' B', w = um_prod r A' B' /\ steps A A' /\ steps B B'.
Proof.
  intro h. remember (um_prod r A B) as source eqn:E in h. revert r A B E.
  induction h as [t|t u v step rest IH]; intros r0 A0 B0 E; subst t.
  - exists A0, B0. repeat split; constructor.
  - inversion step; subst. destruct (IH _ _ _ eq_refl) as [a [b [same [ha hb]]]].
    exists a, b. split; [exact same|]. split; eapply ums_step; eassumption.
Qed.
Lemma um_steps_sort_shape {s w} : steps (um_sort s) w ->
  exists r, w = um_sort r /\ eq_sort Σ s r.
Proof.
  intro h. remember (um_sort s) as source eqn:E in h. revert s E.
  induction h as [t|t u v step rest IH]; intros s0 E; subst t.
  - exists s0. split; reflexivity.
  - inversion step; subst. destruct (IH _ eq_refl) as [endSort [same ordered]].
    exists endSort. split; [exact same|etransitivity; eassumption].
Qed.
Lemma um_join_products {r A B r' A' B'} : join (um_prod r A B) (um_prod r' A' B') ->
  r = r' /\ join A A' /\ join B B'.
Proof.
  intros [w [left right]].
  destruct (um_steps_product_shape left) as [a [b [same [ha hb]]]]. subst w.
  destruct (um_steps_product_shape right) as [a' [b' [same [ha' hb']]]].
  inversion same; subst. split; [reflexivity|]. split; eexists; split; eassumption.
Qed.
Lemma um_join_sorts {s r} : join (um_sort s) (um_sort r) -> eq_sort Σ s r.
Proof.
  intros [w [left right]]. destruct (um_steps_sort_shape left) as [a [same sa]]. subst w.
  destruct (um_steps_sort_shape right) as [b [same rb]]. inversion same; subst.
  etransitivity; [eassumption|symmetry; eassumption].
Qed.
Lemma um_join_sort_product {s r A B} : ~ join (um_sort s) (um_prod r A B).
Proof.
  intros [w [left right]]. destruct (um_steps_sort_shape left) as [a [same _]]. subst w.
  destruct (um_steps_product_shape right) as [b [c [same _]]]. discriminate.
Qed.
End ModelFacts.

Fixpoint upper_erase t : upper_model :=
  match t with
  | tRel i => um_var i
  | tSort s => um_sort s
  | tProd na _ _ A B => um_prod (binder_relevance na) (upper_erase A) (upper_erase B)
  | tLambda na _ _ A B t => um_lam (binder_relevance na) (upper_erase A) (upper_erase B) (upper_erase t)
  | tApp na _ _ A B f u => um_app (binder_relevance na) (upper_erase A) (upper_erase B) (upper_erase f) (upper_erase u)
  | _ => um_opaque
  end.
Definition upper_canonical_binder r : aname := {| binder_name := nAnon; binder_relevance := r |}.
Fixpoint upper_embed t : term :=
  match t with
  | um_var i => tRel i
  | um_sort s => tSort s
  | um_prod r A B => tProd (upper_canonical_binder r) Sort.type0 Sort.type0 (upper_embed A) (upper_embed B)
  | um_lam r A B t => tLambda (upper_canonical_binder r) Sort.type0 Sort.type0 (upper_embed A) (upper_embed B) (upper_embed t)
  | um_app r A B f u => tApp (upper_canonical_binder r) Sort.type0 Sort.type0 (upper_embed A) (upper_embed B) (upper_embed f) (upper_embed u)
  | um_opaque => tEvar 0 []
  end.

Lemma upper_erase_rename t f : upper_erase (rename f t) = um_rename f (upper_erase t).
Proof.
  induction t in f |- *; cbn [rename upper_erase um_rename];
    try rw IHt1; try rw IHt2; try rw IHt3; try rw IHt4; try reflexivity.
  all: f_equal; apply um_rename_ext; intros [|i]; try reflexivity; rw shiftn_1_S; reflexivity.
Qed.
Lemma upper_erase_up σ i : upper_erase ((⇑ σ) i) = um_up (fun j => upper_erase (σ j)) i.
Proof.
  destruct i as [|i]; [reflexivity|].
  change (upper_erase ((σ i).[ren S]) = um_rename S (upper_erase (σ i))).
  rw -rename_inst upper_erase_rename. reflexivity.
Qed.
Lemma upper_erase_inst t σ : upper_erase t.[σ] = um_inst (fun i => upper_erase (σ i)) (upper_erase t).
Proof.
  induction t in σ |- *; cbn [inst upper_erase um_inst]; try rw !up_Up;
    try rw IHt1; try rw IHt2; try rw IHt3; try rw IHt4; try reflexivity.
  all: f_equal; apply um_inst_ext; intro i; apply upper_erase_up.
Qed.
Lemma upper_erase_beta t u : upper_erase (subst10 u t) = um_subst (upper_erase u) (upper_erase t).
Proof.
  unfold subst10. sigma. rw upper_erase_inst. apply um_inst_ext. intros [|i]; reflexivity.
Qed.
Lemma upper_embed_rename t f : upper_embed (um_rename f t) = rename f (upper_embed t).
Proof.
  induction t in f |- *; cbn [um_rename upper_embed rename];
    try rw IHt1; try rw IHt2; try rw IHt3; try rw IHt4; try reflexivity.
  all: f_equal; apply rename_ext; intros [|i]; try reflexivity; rw shiftn_1_S; reflexivity.
Qed.
Lemma upper_embed_up σ i : upper_embed (um_up σ i) = (⇑ (fun j => upper_embed (σ j))) i.
Proof.
  destruct i as [|i]; [reflexivity|].
  change (upper_embed (um_rename S (σ i)) = (upper_embed (σ i)).[ren S]).
  rw upper_embed_rename rename_inst. reflexivity.
Qed.
Lemma upper_embed_inst t σ : upper_embed (um_inst σ t) = (upper_embed t).[fun i => upper_embed (σ i)].
Proof.
  induction t in σ |- *; cbn [um_inst upper_embed inst]; try rw !up_Up;
    try rw IHt1; try rw IHt2; try rw IHt3; try rw IHt4; try reflexivity.
  all: f_equal; apply inst_ext; intro i; apply upper_embed_up.
Qed.
Lemma upper_embed_beta t u : upper_embed (um_subst u t) = subst10 (upper_embed u) (upper_embed t).
Proof.
  unfold um_subst, subst10. sigma. rw upper_embed_inst. apply inst_ext. intros [|i]; reflexivity.
Qed.

Inductive upper_fragment : term -> Prop :=
| uf_rel i : upper_fragment (tRel i)
| uf_sort s : upper_fragment (tSort s)
| uf_prod na sa sb A B : upper_fragment A -> upper_fragment B -> upper_fragment (tProd na sa sb A B)
| uf_lam na sa sb A B t : upper_fragment A -> upper_fragment B -> upper_fragment t -> upper_fragment (tLambda na sa sb A B t)
| uf_app na sa sb A B f u : upper_fragment A -> upper_fragment B -> upper_fragment f -> upper_fragment u -> upper_fragment (tApp na sa sb A B f u).

Section Bridge.
Context {Σ : global_env_ext}.
Lemma upper_fragment_roundtrip {t} : upper_fragment t -> upper_conversion Σ t (upper_embed (upper_erase t)).
Proof.
  intro supported. induction supported; cbn [upper_erase upper_embed].
  - apply uc_refl.
  - apply uc_refl.
  - apply uc_prod; [reflexivity|assumption|assumption].
  - apply uc_lambda; [reflexivity|assumption|assumption|assumption].
  - apply uc_app; [reflexivity|assumption|assumption|assumption|assumption].
Qed.
Theorem upper_conversion_model {t u} : upper_conversion Σ t u -> um_join Σ (upper_erase t) (upper_erase u).
Proof.
  intro equal. induction equal; cbn [upper_erase].
  - apply um_join_refl.
  - apply um_join_sym. assumption.
  - eapply um_join_trans; eassumption.
  - apply um_join_parallel, ump_sort. assumption.
  - unfold eq_binder_annot in H. rw H. apply um_join_prod; assumption.
  - unfold eq_binder_annot in H. rw H. apply um_join_lam; assumption.
  - unfold eq_binder_annot in H. rw H. apply um_join_app; assumption.
  - rw upper_erase_beta. apply um_join_parallel, ump_beta; apply um_parallel_refl.
Qed.
Lemma upper_embed_parallel {t u} : um_parallel Σ t u -> upper_conversion Σ (upper_embed t) (upper_embed u).
Proof.
  intro step. induction step; cbn [upper_embed].
  - apply uc_refl.
  - apply uc_sort. assumption.
  - apply uc_prod; [reflexivity|assumption|assumption].
  - apply uc_lambda; [reflexivity|assumption|assumption|assumption].
  - apply uc_app; [reflexivity|assumption|assumption|assumption|assumption].
  - rw upper_embed_beta. eapply (uc_trans Σ _
      (tApp (upper_canonical_binder r) Sort.type0 Sort.type0 (upper_embed A) (upper_embed B)
        (tLambda (upper_canonical_binder r') Sort.type0 Sort.type0
          (upper_embed A') (upper_embed B') (upper_embed t')) (upper_embed u')) _).
    + apply uc_app; [reflexivity|apply uc_refl|apply uc_refl| |exact IHstep2].
      apply uc_lambda; [reflexivity|apply uc_refl|apply uc_refl|exact IHstep1].
    + apply uc_beta.
  - apply uc_refl.
Qed.
Lemma upper_embed_steps {t u} : um_steps Σ t u -> upper_conversion Σ (upper_embed t) (upper_embed u).
Proof. intro steps. induction steps; [apply uc_refl|eapply uc_trans; [exact (upper_embed_parallel H)|assumption]]. Qed.
Lemma upper_embed_join {t u} : um_join Σ t u -> upper_conversion Σ (upper_embed t) (upper_embed u).
Proof.
  intros [w [left right]]. eapply uc_trans; [exact (upper_embed_steps left)|].
  apply uc_sym. exact (upper_embed_steps right).
Qed.
Theorem upper_conversion_model_iff {t u} : upper_fragment t -> upper_fragment u ->
  (upper_conversion Σ t u <-> um_join Σ (upper_erase t) (upper_erase u)).
Proof.
  intros left right. split; [apply upper_conversion_model|intro joined].
  eapply uc_trans; [exact (upper_fragment_roundtrip left)|].
  eapply uc_trans; [exact (upper_embed_join joined)|].
  apply uc_sym. exact (upper_fragment_roundtrip right).
Qed.

Theorem upper_conversion_product_injectivity {na sa sb A B na' sa' sb' A' B'} :
  upper_fragment (tProd na sa sb A B) -> upper_fragment (tProd na' sa' sb' A' B') ->
  upper_conversion Σ (tProd na sa sb A B) (tProd na' sa' sb' A' B') ->
  eq_binder_annot na na' /\ upper_conversion Σ A A' /\ upper_conversion Σ B B'.
Proof.
  intros left right equal. inversion left; inversion right; subst.
  destruct (um_join_products (upper_conversion_model equal)) as [rel [dom cod]].
  split; [exact rel|]. split; apply upper_conversion_model_iff; assumption.
Qed.
Theorem upper_conversion_sort_injectivity {s r} : upper_conversion Σ (tSort s) (tSort r) -> eq_sort Σ s r.
Proof. intro equal. exact (um_join_sorts (upper_conversion_model equal)). Qed.
Theorem upper_conversion_sort_product {s na sa sb A B} : ~ upper_conversion Σ (tSort s) (tProd na sa sb A B).
Proof. intro equal. exact (um_join_sort_product (upper_conversion_model equal)). Qed.
Corollary upper_conversion_product_sort {s na sa sb A B} : ~ upper_conversion Σ (tProd na sa sb A B) (tSort s).
Proof. intro equal. apply (upper_conversion_sort_product (uc_sym _ _ _ equal)). Qed.

End Bridge.
