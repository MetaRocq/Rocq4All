(* Distributed under the terms of the MIT license. *)
(** * Determinism of normalization up to universes

    Two terms that are equal up to equivalent universes have normal forms
    that are equal as normal forms. The proof follows the determinism of
    normalization ([normal_derivation_det]), with the two derivations about
    related terms rather than identical ones. This is what relates two
    instances of a declared term at universe instances with equal normal
    forms, which the closure lemma needs for the types of constants and the
    types of projections. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICInduction
  PCUICEquality PCUICUnivSubst PCUICUnivSubstitutionConv.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section UnivEq.
Context {cf : checker_flags} (φ : UnivConstraintSet.t).

(** Equality up to equivalent universes, with universe instances compared
    pointwise (no variance: the global environment is empty). *)
Definition ueq (t u : term) : Type :=
  eq_term_upto_univ empty_global_env (compare_universe φ) (compare_sort φ) Conv t u.

(** Pointwise equivalent instances give equivalent instances of a
    universe. *)
Lemma val_subst_instance_eq {u u' v} l :
  cmp_universe_instance (eq_universe φ) u u' -> satisfies v φ ->
  val v (subst_instance_universe u l) = val v (subst_instance_universe u' l).
Proof.
  intros hu hv.
  rw (subst_instance_universe_val u l v (subst_instance_valuation u' v)); [reflexivity| |].
  2: now rw subst_instance_universe_val'.
  intro n. cbn. revert n. induction hu as [|a a' u u' ha hu IH]; intros [|n]; cbn; try reflexivity.
  - exact (ha v hv).
  - exact (IH n).
Qed.

Lemma eq_universe_subst_instance {u u'} l :
  cmp_universe_instance (eq_universe φ) u u' ->
  eq_universe φ (subst_instance_universe u l) (subst_instance_universe u' l).
Proof. intros hu v hv. exact (val_subst_instance_eq l hu hv). Qed.

Lemma cmp_instance_subst_instance {u u'} i :
  cmp_universe_instance (eq_universe φ) u u' ->
  cmp_universe_instance (compare_universe φ Conv) (subst_instance u i) (subst_instance u' i).
Proof.
  intro hu. unfold cmp_universe_instance, subst_instance. cbn. unfold subst_instance_instance.
  induction i as [|a i IH]; cbn; constructor; [|exact IH].
  exact (eq_universe_subst_instance a hu).
Qed.

Lemma compare_sort_subst_instance {u u'} s :
  cmp_universe_instance (eq_universe φ) u u' ->
  compare_sort φ Conv (subst_instance_sort u s) (subst_instance_sort u' s).
Proof.
  intro hu. destruct s; cbn; try exact I. exact (eq_universe_subst_instance t hu).
Qed.

(** Two instances of a term at pointwise equivalent universe instances. *)
Lemma ueq_subst_instance {u u'} t :
  cmp_universe_instance (eq_universe φ) u u' -> ueq (subst_instance u t) (subst_instance u' t).
Proof.
  intro hu. unfold ueq. generalize 0 as napp.
  induction t using term_forall_list_ind; intro napp; cbn; try solve [constructor].
  - constructor. induction X; cbn; constructor; auto.
  - constructor. exact (compare_sort_subst_instance s hu).
  - constructor; auto; reflexivity.
  - constructor; auto; reflexivity.
  - constructor; auto; reflexivity.
  - constructor; auto.
  - constructor. exact (cmp_instance_subst_instance u0 hu).
  - constructor. cbn. exact (cmp_instance_subst_instance u0 hu).
  - constructor. cbn. exact (cmp_instance_subst_instance u0 hu).
  - destruct X as (Xpars & Xidx & _ & Xr). constructor.
    + cbn. repeat split.
      * clear -Xpars. cbn. revert Xpars. generalize (pparams p). intros l0 X. induction X; cbn; constructor; auto.
      * clear -Xidx. cbn. revert Xidx. generalize (pindices p). intros l0 X. induction X; cbn; constructor; auto.
      * exact (cmp_instance_subst_instance _ hu).
      * cbn. reflexivity.
      * exact (Xr 0).
    + exact (IHt 0).
    + clear -X0. unfold eq_branches. induction X0 as [|b l [_ hb] _ IH]; cbn; constructor; auto.
      split; [reflexivity|exact (hb 0)].
  - constructor. auto.
  - constructor. unfold eq_mfixpoint. induction X as [|d m [hty hbd] _ IH]; cbn; constructor; auto.
  - constructor. unfold eq_mfixpoint. induction X as [|d m [hty hbd] _ IH]; cbn; constructor; auto.
  - destruct p as [? [] ]; cbn in X |- *; constructor; try constructor; cbn in *; auto.
    all: destruct X as (Xt & Xd & Xv).
    + exact (eq_universe_subst_instance _ hu).
    + exact (Xd 0).
    + exact (Xt 0).
    + clear -Xv. induction Xv; cbn; constructor; auto.
Qed.

End UnivEq.
