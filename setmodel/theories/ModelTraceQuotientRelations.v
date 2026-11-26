(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelTraceAbsSem.

(** Quotient relations themselves are functions in the trace model.
    Keeping graph application here would change the relation being quotiented.
    Saturation and class proofs are independent of the function encoding. *)
Module ModelTraceQuotientRelations (Import Z : IZFU).
Include ModelTraceAbsSem.ModelTraceAbsSem Z.
Import L.
Set Default Goal Selector "!".
Definition trace_qrel (R a b : ZFSet) : SProp := ∅ ∈ trace_app (trace_app R a) b.

Definition trace_qsat (A R S : ZFSet) : SProp :=
  forall x y, x ∈ A -> y ∈ A -> trace_qrel R x y -> (x ∈ S ↔ y ∈ S).

Definition trace_qeqv (A R a b : ZFSet) : SProp :=
  forall S, S ∈ 𝒫 A -> trace_qsat A R S -> (a ∈ S ↔ b ∈ S).

Definition trace_qcls (A R a : ZFSet) : ZFSet := { b ϵ A ∣ trace_qeqv A R a b }.

Definition trace_quotSet (A R : ZFSet) : ZFSet := repl A (trace_qcls A R).

Lemma trace_qeqv_refl A R a : trace_qeqv A R a a.
Proof. intros S _ _. split; exact (fun h => h). Qed.

Lemma trace_qeqv_sym A R a b : trace_qeqv A R a b -> trace_qeqv A R b a.
Proof. intros h S hS hs. destruct (h S hS hs) as [h1 h2]. split; [exact h2|exact h1]. Qed.

Lemma trace_qeqv_trans A R a b c : trace_qeqv A R a b -> trace_qeqv A R b c -> trace_qeqv A R a c.
Proof. intros h1 h2 S hS hs. exact (bi_trans (h1 S hS hs) (h2 S hS hs)). Qed.

Lemma trace_qeqv_rel A R a b : a ∈ A -> b ∈ A -> trace_qrel R a b -> trace_qeqv A R a b.
Proof. intros ha hb h S _ hs. exact (hs a b ha hb h). Qed.

Lemma trace_qcls_self A R a : a ∈ A -> a ∈ trace_qcls A R a.
Proof. intros ha. apply ZFincomp. split; [exact ha|exact (trace_qeqv_refl A R a)]. Qed.

Lemma trace_qcls_sub A R a : trace_qcls A R a ⊂ A.
Proof. intros b hb. apply ZFincomp in hb. exact (fstS hb). Qed.

Lemma trace_qcls_eq A R a b : trace_qeqv A R a b -> trace_qcls A R a ≡ trace_qcls A R b.
Proof.
  intros h. apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; split; try exact (fstS hx).
  - exact (trace_qeqv_trans _ _ _ _ _ (trace_qeqv_sym _ _ _ _ h) (sndS hx)).
  - exact (trace_qeqv_trans _ _ _ _ _ h (sndS hx)).
Qed.

(** Two classes that share an element are equivalent. *)
Lemma trace_qcls_inv A R a b : b ∈ trace_qcls A R a -> b ∈ A ∧ trace_qeqv A R a b.
Proof. intros h. apply ZFincomp in h. exact h. Qed.

Lemma trace_qcls_in A R a : a ∈ A -> trace_qcls A R a ∈ trace_quotSet A R.
Proof. intros ha. exact (repl_in _ _ _ ha). Qed.

Lemma trace_quotSet_inv A R q : q ∈ trace_quotSet A R -> ∃ a ∈ A, q ≡ trace_qcls A R a.
Proof. intros h. apply in_repl in h. exact h. Qed.

Lemma trace_quotSet_in_univ n A R : A ∈ 𝕍 n -> trace_quotSet A R ∈ 𝕍 n.
Proof.
  intros hA. apply repl_in_univ; [exact hA|]. intros a _.
  refine (ZFuniv_trans _ _ _ _ (ZFuniv_power _ _ hA)).
  apply ZFinpower. exact (trace_qcls_sub A R a).
Qed.

(** A function respecting the relation is constant on classes. *)
Lemma trace_qcls_const A R (F : ZFSet -> ZFSet) a b :
  (∀ x ∈ A, ∀ y ∈ A, trace_qrel R x y -> F x ≡ F y) -> a ∈ A -> trace_qeqv A R a b -> F b ≡ F a.
Proof.
  intros hF ha h.
  set (S := { x ϵ A ∣ F x ≡ F a }).
  assert (hS : S ∈ 𝒫 A) by (apply ZFinpower; intros x hx; apply ZFincomp in hx; exact (fstS hx)).
  assert (hs : trace_qsat A R S).
  { intros x y hx hy hxy. have e := hF x hx y hy hxy.
    split; intros h'; apply ZFincomp in h'; apply ZFincomp.
    - split; [exact hy|exact (trans (sym e) (sndS h'))].
    - split; [exact hx|exact (trans e (sndS h'))]. }
  have hb := fstS (h S hS hs) (ltac:(apply ZFincomp; split; [exact ha|reflexivity])).
  apply ZFincomp in hb. exact (sndS hb).
Qed.

(** The union of the image of a class under a function constant on it is
    the value at any element. *)
Lemma trace_qlift_cls A R (F : ZFSet -> ZFSet) a :
  (∀ x ∈ A, ∀ y ∈ A, trace_qrel R x y -> F x ≡ F y) -> a ∈ A -> ⋃ (repl (trace_qcls A R a) F) ≡ F a.
Proof.
  intros hF ha. refine (trans (fequal ⋃ (_ : _ ≡ setSingl (F a))) (union_singl _)).
  apply ZFext; intros y hy.
  - apply in_repl in hy. destruct hy as [b [hb e]]. apply inSetSingl.
    exact (trans e (trace_qcls_const A R F a b hF ha (sndS (trace_qcls_inv _ _ _ _ hb)))).
  - apply inSetSingl in hy. apply in_repl. exists a. split; [exact (trace_qcls_self _ _ _ ha)|exact hy].
Qed.


(** Regression: a true, trace-encoded binary relation really relates every
    two domain values. Relation evaluation must not use graph application. *)
Definition universal_trace_relation A :=
  trace_lam A (fun _ => trace_lam A (fun _ => oneS)).

Lemma universal_trace_related A a b : a ∈ A -> b ∈ A ->
  trace_qrel (universal_trace_relation A) a b.
Proof.
  intros first second. unfold trace_qrel, universal_trace_relation.
  pose proof (trace_beta A (fun _ => trace_lam A (fun _ => oneS)) a first) as outer.
  pose proof (trace_beta A (fun _ => oneS) b second) as inner.
  exact (transpS (fun X => ∅ ∈ X)
    (sym (trans (fequal (fun F => trace_app F b) outer) inner)) empty_in_oneS).
Qed.

Lemma universal_trace_classes A a b : a ∈ A -> b ∈ A ->
  trace_qcls A (universal_trace_relation A) a ≡
  trace_qcls A (universal_trace_relation A) b.
Proof.
  intros first second. apply trace_qcls_eq, trace_qeqv_rel;
    [exact first | exact second | exact (universal_trace_related A a b first second)].
Qed.
End ModelTraceQuotientRelations.
