(* Distributed under the terms of the MIT license. *)
(** Annotation transport, independent of a guard implementation. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICAnnotationSkeleton
  PCUICSigmaCalculus PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
Set Default Goal Selector "!".

Lemma annotation_skeleton_rename f t :
  annotation_skeleton (rename f t) = rename f (annotation_skeleton t).
Proof.
  induction t in f |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_shift, map_branch_shift in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Lemma annotation_skeleton_up k s s' :
  (forall i, annotation_skeleton (s i) = s' i) ->
  forall i, annotation_skeleton (up k s i) = up k s' i.
Proof.
  intros h i. rw /up. destruct (k <=? i); cbn; [|reflexivity].
  rw annotation_skeleton_rename h //.
Qed.

Lemma annotation_skeleton_inst_gen s s' t :
  (forall i, annotation_skeleton (s i) = s' i) ->
  annotation_skeleton (inst s t) = inst s' (annotation_skeleton t).
Proof.
  induction t in s, s' |- * using term_forall_list_ind; intros hs; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_shift, map_branch_shift in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy;
    repeat progress (f_equal; solve_all; eauto using annotation_skeleton_up).
Qed.

Lemma annotation_skeleton_inst s t :
  annotation_skeleton (inst s t) = inst (fun i => annotation_skeleton (s i)) (annotation_skeleton t).
Proof. now apply annotation_skeleton_inst_gen. Qed.

Lemma skeleton_inst_mfix mfix σ :
  map skeleton_def (inst_mfix mfix σ) =
  inst_mfix (map skeleton_def mfix) (fun i => annotation_skeleton (σ i)).
Proof.
  rw /inst_mfix !map_map length_map. apply map_ext => d.
  rw /skeleton_def /map_def /map_def_su /=. f_equal.
  - apply annotation_skeleton_inst.
  - apply annotation_skeleton_inst_gen. now apply annotation_skeleton_up.
Qed.

Lemma subst_instance_sort_type0 u : subst_instance_sort u Sort.type0 = Sort.type0.
Proof.
  rw /subst_instance_sort /Sort.type0 /subst_instance /subst_instance_universe /Universe.make.
  rw Universe.concat_map_singleton. f_equal.
  apply Universe.eq_univ, LevelExprSet.eq_leibniz. intros x.
  cbn [subst_instance_level_expr]. rw Universes.spec_plus. cbn [fst snd subst_instance_level].
  rw /Universe.of_level. setoid_rewrite LevelExprSet.singleton_spec. split.
  - intros [x' [-> ->]]. reflexivity.
  - intros ->. exists LevelExpr.set. split; reflexivity.
Qed.

#[local] Hint Rewrite subst_instance_sort_type0 : map.

Lemma annotation_skeleton_subst_instance u t :
  annotation_skeleton (subst_instance u t) = subst_instance u (annotation_skeleton t).
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate, map_branch in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; repeat progress (f_equal; solve_all).
  all: first [exact (eq_sym (subst_instance_sort_type0 u))|exact (subst_instance_sort_type0 u)].
Qed.

Lemma skeleton_subst_instance_mfix mfix u :
  map skeleton_def (subst_instance_mfix mfix u) = subst_instance_mfix (map skeleton_def mfix) u.
Proof.
  rw /subst_instance_mfix !map_map. apply map_ext => d.
  rw /skeleton_def /map_def_su /=. f_equal.
  - apply annotation_skeleton_subst_instance.
  - apply annotation_skeleton_subst_instance.
  - symmetry. apply subst_instance_sort_type0.
Qed.

(** ** Name erasure

    The guard runs on the skeleton with its binder names erased ([nl]),
    which commutes with the same operations ([PCUICFixShapeNameless.v]). *)
