(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** A syntactic model for beta conversion. Unsupported source constructors
    map to [um_opaque]; no reflection is claimed for those source terms. *)
Inductive upper_model :=
| um_var (i : nat)
| um_sort (s : sort)
| um_prod (r : relevance) (A B : upper_model)
| um_lam (r : relevance) (A B t : upper_model)
| um_app (r : relevance) (A B f u : upper_model)
| um_opaque.

Definition um_lift (f : nat -> nat) i := match i with 0 => 0 | S j => S (f j) end.
Fixpoint um_rename (f : nat -> nat) (t : upper_model) : upper_model :=
  match t with
  | um_var i => um_var (f i)
  | um_sort s => um_sort s
  | um_prod r A B => um_prod r (um_rename f A) (um_rename (um_lift f) B)
  | um_lam r A B t => um_lam r (um_rename f A) (um_rename (um_lift f) B) (um_rename (um_lift f) t)
  | um_app r A B f' u => um_app r (um_rename f A) (um_rename (um_lift f) B) (um_rename f f') (um_rename f u)
  | um_opaque => um_opaque
  end.
Definition um_up (σ : nat -> upper_model) i :=
  match i with 0 => um_var 0 | S j => um_rename S (σ j) end.
Fixpoint um_inst (σ : nat -> upper_model) (t : upper_model) : upper_model :=
  match t with
  | um_var i => σ i
  | um_sort s => um_sort s
  | um_prod r A B => um_prod r (um_inst σ A) (um_inst (um_up σ) B)
  | um_lam r A B t => um_lam r (um_inst σ A) (um_inst (um_up σ) B) (um_inst (um_up σ) t)
  | um_app r A B f u => um_app r (um_inst σ A) (um_inst (um_up σ) B) (um_inst σ f) (um_inst σ u)
  | um_opaque => um_opaque
  end.
Definition um_cons u i := match i with 0 => u | S j => um_var j end.
Definition um_subst u t := um_inst (um_cons u) t.

Lemma um_rename_ext t f g : (forall i, f i = g i) -> um_rename f t = um_rename g t.
Proof.
  induction t in f, g |- *; intro same; cbn; f_equal; auto;
    apply IHt2 || apply IHt3; intros [|i]; cbn; auto.
Qed.
Lemma um_rename_comp t f g :
  um_rename f (um_rename g t) = um_rename (fun i => f (g i)) t.
Proof.
  induction t in f, g |- *; cbn; try rw IHt1; try rw IHt2; try rw IHt3; try rw IHt4; try reflexivity.
  all: f_equal; apply um_rename_ext; intros [|i]; reflexivity.
Qed.
Lemma um_up_ext σ τ : (forall i, σ i = τ i) -> forall i, um_up σ i = um_up τ i.
Proof. intros same [|i]; cbn; [reflexivity|now rw same]. Qed.
Lemma um_up_id σ : (forall i, σ i = um_var i) -> forall i, um_up σ i = um_var i.
Proof. intros same [|i]; cbn; [reflexivity|now rw same]. Qed.
Lemma um_inst_ext t σ τ : (forall i, σ i = τ i) -> um_inst σ t = um_inst τ t.
Proof.
  induction t in σ, τ |- *; intro same; cbn; auto; f_equal; auto using um_up_ext.
Qed.
Lemma um_inst_id t σ : (forall i, σ i = um_var i) -> um_inst σ t = t.
Proof.
  induction t in σ |- *; intro same; cbn; auto; f_equal; auto using um_up_id.
Qed.
Lemma um_inst_rename t σ f :
  um_inst σ (um_rename f t) = um_inst (fun i => σ (f i)) t.
Proof.
  induction t in σ, f |- *; cbn; try rw IHt1; try rw IHt2; try rw IHt3; try rw IHt4; try reflexivity.
  all: f_equal; apply um_inst_ext; intros [|i]; reflexivity.
Qed.
Lemma um_rename_inst t f σ :
  um_rename f (um_inst σ t) = um_inst (fun i => um_rename f (σ i)) t.
Proof.
  induction t in f, σ |- *; cbn; try rw IHt1; try rw IHt2; try rw IHt3; try rw IHt4; try reflexivity.
  all: f_equal; apply um_inst_ext.
  all: intros [|i]; cbn; [reflexivity|].
  all: rw !um_rename_comp; apply um_rename_ext; reflexivity.
Qed.
Lemma um_inst_comp t σ τ :
  um_inst τ (um_inst σ t) = um_inst (fun i => um_inst τ (σ i)) t.
Proof.
  induction t in σ, τ |- *; cbn; try rw IHt1; try rw IHt2; try rw IHt3; try rw IHt4; try reflexivity.
  all: f_equal; apply um_inst_ext.
  all: intros [|i]; cbn; [reflexivity|].
  all: rw um_inst_rename um_rename_inst; reflexivity.
Qed.
Lemma um_rename_beta t u f :
  um_rename f (um_subst u t) = um_subst (um_rename f u) (um_rename (um_lift f) t).
Proof.
  unfold um_subst. rw um_rename_inst um_inst_rename.
  apply um_inst_ext. intros [|i]; reflexivity.
Qed.
Lemma um_inst_beta t u σ :
  um_inst σ (um_subst u t) = um_subst (um_inst σ u) (um_inst (um_up σ) t).
Proof.
  unfold um_subst. rw !um_inst_comp. apply um_inst_ext.
  intros [|i]; cbn; [reflexivity|]. rw um_inst_rename. symmetry.
  apply um_inst_id. reflexivity.
Qed.

Section Parallel.
Context (Σ : global_env_ext).
Inductive um_parallel : upper_model -> upper_model -> Prop :=
| ump_var i : um_parallel (um_var i) (um_var i)
| ump_sort s r : eq_sort Σ s r -> um_parallel (um_sort s) (um_sort r)
| ump_prod r A A' B B' : um_parallel A A' -> um_parallel B B' ->
    um_parallel (um_prod r A B) (um_prod r A' B')
| ump_lam r A A' B B' t t' : um_parallel A A' -> um_parallel B B' -> um_parallel t t' ->
    um_parallel (um_lam r A B t) (um_lam r A' B' t')
| ump_app r A A' B B' f f' u u' : um_parallel A A' -> um_parallel B B' ->
    um_parallel f f' -> um_parallel u u' -> um_parallel (um_app r A B f u) (um_app r A' B' f' u')
| ump_beta r A B r' A' B' t t' u u' : um_parallel t t' -> um_parallel u u' ->
    um_parallel (um_app r A B (um_lam r' A' B' t) u) (um_subst u' t')
| ump_opaque : um_parallel um_opaque um_opaque.

Lemma um_parallel_refl t : um_parallel t t.
Proof. induction t; constructor; auto; reflexivity. Qed.
Lemma um_parallel_rename {t u} : um_parallel t u -> forall f,
  um_parallel (um_rename f t) (um_rename f u).
Proof.
  intro step. induction step; intro f0; cbn; try (constructor; auto; fail).
  rw um_rename_beta. apply ump_beta; auto.
Qed.
Lemma um_parallel_up σ τ : (forall i, um_parallel (σ i) (τ i)) ->
  forall i, um_parallel (um_up σ i) (um_up τ i).
Proof. intros related [|i]; cbn; [constructor|apply um_parallel_rename, related]. Qed.
Lemma um_parallel_inst {t u} : um_parallel t u -> forall σ τ,
  (forall i, um_parallel (σ i) (τ i)) -> um_parallel (um_inst σ t) (um_inst τ u).
Proof.
  intro step. induction step; intros σ τ related; cbn.
  - apply related.
  - constructor. assumption.
  - constructor; [auto|apply IHstep2, um_parallel_up, related].
  - constructor; [auto|apply IHstep2, um_parallel_up, related|apply IHstep3, um_parallel_up, related].
  - apply ump_app; [auto|apply IHstep2, um_parallel_up, related|auto|auto].
  - rw um_inst_beta. apply ump_beta; [apply IHstep1, um_parallel_up, related|auto].
  - constructor.
Qed.
Lemma um_parallel_subst {t t' u u'} : um_parallel t t' -> um_parallel u u' ->
  um_parallel (um_subst u t) (um_subst u' t').
Proof.
  intros body arg. apply (um_parallel_inst body). intros [|i]; cbn; [assumption|constructor].
Qed.

Fixpoint um_develop t :=
  match t with
  | um_prod r A B => um_prod r (um_develop A) (um_develop B)
  | um_lam r A B t => um_lam r (um_develop A) (um_develop B) (um_develop t)
  | um_app r A B (um_lam _ _ _ t) u => um_subst (um_develop u) (um_develop t)
  | um_app r A B f u => um_app r (um_develop A) (um_develop B) (um_develop f) (um_develop u)
  | _ => t
  end.

Lemma um_parallel_triangle {t u} : um_parallel t u -> um_parallel u (um_develop t).
Proof.
  intro step. induction step; cbn [um_develop].
  - constructor.
  - constructor. now symmetry.
  - constructor; assumption.
  - constructor; assumption.
  - destruct f; cbn [um_develop] in *; try (apply ump_app; assumption).
    inversion step3; subst. inversion IHstep3; subst. apply ump_beta; assumption.
  - apply um_parallel_subst; assumption.
  - constructor.
Qed.
Lemma um_parallel_diamond {t u v} : um_parallel t u -> um_parallel t v ->
  exists w, um_parallel u w /\ um_parallel v w.
Proof. intros left right. exists (um_develop t). split; now apply um_parallel_triangle. Qed.

Inductive um_steps : upper_model -> upper_model -> Prop :=
| ums_refl t : um_steps t t
| ums_step t u v : um_parallel t u -> um_steps u v -> um_steps t v.
Lemma um_steps_one {t u} : um_parallel t u -> um_steps t u.
Proof. intro h. eapply ums_step; [exact h|constructor]. Qed.
Lemma um_steps_trans {t u v} : um_steps t u -> um_steps u v -> um_steps t v.
Proof. intros h h'. induction h; [assumption|eapply ums_step; eauto]. Qed.
Lemma um_steps_strip {t v} : um_steps t v -> forall u, um_parallel t u ->
  exists w, um_steps u w /\ um_parallel v w.
Proof.
  intro steps. induction steps; intros x step.
  - exists x. split; [constructor|assumption].
  - destruct (um_parallel_diamond H step) as [d [ud xd]].
    destruct (IHsteps _ ud) as [w [dw vw]]. exists w. split; [eapply ums_step; eassumption|assumption].
Qed.
Theorem um_confluence {t u} : um_steps t u -> forall v, um_steps t v ->
  exists w, um_steps u w /\ um_steps v w.
Proof.
  intro steps. induction steps; intros x other.
  - exists x. split; [assumption|constructor].
  - destruct (um_steps_strip other _ H) as [d [ud xd]].
    destruct (IHsteps _ ud) as [w [uw dw]]. exists w. split; [assumption|eapply ums_step; eassumption].
Qed.

Definition um_join t u := exists w, um_steps t w /\ um_steps u w.
Lemma um_join_refl t : um_join t t.
Proof. exists t. split; constructor. Qed.
Lemma um_join_sym {t u} : um_join t u -> um_join u t.
Proof. intros [w [a b]]. exists w. auto. Qed.
Lemma um_join_trans {t u v} : um_join t u -> um_join u v -> um_join t v.
Proof.
  intros [a [ta ua]] [b [ub vb]].
  destruct (um_confluence ua _ ub) as [c [ac bc]]. exists c. split; eapply um_steps_trans; eassumption.
Qed.
Lemma um_join_parallel {t u} : um_parallel t u -> um_join t u.
Proof. intro h. exists u. split; [now apply um_steps_one|constructor]. Qed.
End Parallel.
