(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import ReflectEq.
From MetaRocq.Common Require Import Universes uGraph PropTypeCumulativity.

(** The candidate order uses the same graph procedure on universe
    expressions. Only the [Prop] to [Type] comparison is added. *)
Definition check_leqb_prop_type_gen
    (check : UnivConstraint.t -> bool) (source target : Sort.t) : bool :=
  match source, target with
  | Sort.sProp, Sort.sType _ => true
  | _, _ => check_leqb_sort_gen check source target
  end.

Definition check_leqb_prop_type (m : universe_model) :=
  check_leqb_prop_type_gen (checkb m).

Lemma check_leqb_prop_type_spec_gen
    (m : universe_model) (uctx : ContextSet.t)
    (invariants : global_uctx_invariants uctx) (model : model_of_uctx m uctx)
    check (correct : check_spec uctx check) source target
    (source_declared : levels_declared_sort uctx source)
    (target_declared : levels_declared_sort uctx target) :
  check_leqb_prop_type_gen check source target = true <->
  PropTypeCumulativity.leq (leq_universe (snd uctx)) source target.
Proof.
  pose proof (check_leqb_sort_spec_gen m uctx invariants model check correct
    source target source_declared target_declared) as existing.
  destruct source, target; try exact existing.
  cbn. intuition.
Qed.

Definition check_leqb_prop_type_spec m uctx invariants model :=
  check_leqb_prop_type_spec_gen m uctx invariants model (checkb m)
    (checkb_spec m uctx invariants model).

(** The new edge is one-way, so mutual comparison still computes the
    existing sort equality. This holds for every constraint callback. *)
Lemma check_leqb_prop_type_mutual check source target :
  (check_leqb_prop_type_gen check source target &&
   check_leqb_prop_type_gen check target source)%bool =
  check_eqb_sort_gen check source target.
Proof.
  destruct source, target;
    cbn [check_leqb_prop_type_gen check_leqb_sort_gen check_eqb_sort_gen
      leqb_sort_gen leqb_sort_];
    try reflexivity.
  unfold check_leqb_sort_gen, check_eqb_sort_gen.
  assert (symmetric : @ReflectEq.eqb Sort.t _ (Sort.sType t0) (Sort.sType t) =
                     @ReflectEq.eqb Sort.t _ (Sort.sType t) (Sort.sType t0)).
  { destruct (@ReflectEq.eqb Sort.t _ (Sort.sType t0) (Sort.sType t)) eqn:reverse,
             (@ReflectEq.eqb Sort.t _ (Sort.sType t) (Sort.sType t0)) eqn:forward;
      try reflexivity.
    - apply ReflectEq.eqb_eq in reverse. inversion reverse; subst.
      now rewrite ReflectEq.eqb_refl in forward.
    - apply ReflectEq.eqb_eq in forward. inversion forward; subst.
      now rewrite ReflectEq.eqb_refl in reverse. }
  rewrite symmetric.
  destruct (@ReflectEq.eqb Sort.t _ (Sort.sType t) (Sort.sType t0)); reflexivity.
Qed.
