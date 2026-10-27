(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICUpperBoundEquality
  PCUICUpperBoundInjectivity.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** * Well-formedness of irrelevant universe variance

    A universe position of a cumulative block declared [Variance.Irrelevant]
    is ignored when two fully applied occurrences of the block are compared
    ([PCUICNormalVariance]).  That is sound only for levels that, as Rocq's
    template levels, are determined by the parameters.  The condition below
    says that such a level occurs nowhere in the block's data except

    - in the parameter context [ind_params] (types and sorts),
    - in the conclusion sort [ind_sort] and the arity [ind_type],
    - in the binder annotations: the sorts recorded by [context_decl]
      ([decl_sort]), by [tProd], [tLambda], [tApp], [tLetIn], fixpoint
      definitions and projections, which are checked bounds and duplicate
      the sorts of the types they annotate.

    In particular it occurs in no sort node and no universe instance of the
    indices [ind_indices], of the constructor arguments [cstr_args], of the
    constructor indices [cstr_indices], nor of the projection types
    [proj_type].  A constructor's own type [cstr_type] and [cstr_arity] are
    derived data that re-state the parameters, so they are not inspected.

    The condition, [irrelevant_variance_ok], is defined in [PCUICAst] and is
    part of the well-formedness of inductive declarations: [on_inductive]
    has the field [onVariance], which asks for [inductive_variance_ok], the
    term-signature parameter of [EnvironmentTyping] that PCUIC instantiates
    with [pcuic_inductive_variance_ok] (the variance list has one entry per
    polymorphic level, and the condition above holds).  This file proves
    what the condition buys on the cumulative fragment. *)

(** ** Soundness

    Two instances that agree off the irrelevant positions instantiate a term
    satisfying the condition to the same term up to binder annotation sorts.
    On the cumulative fragment, where annotation sorts are checked bounds that
    conversion ignores, this is [upper_conversion].

    [upper_conversion] also compares the stored annotation TYPES of
    applications and abstractions, which [irr_free] (the well-formedness
    condition, decided on Rocq syntax that has no such annotations) does not
    read.  The theorem therefore asks for [irr_free_annotated], which reads
    them too.  For the declared data of a well-formed block the two differ
    only on those annotations; that the annotations, frozen at the
    declaration's instance, need no separate condition is part of the
    deferred variance-aware conversion of the cumulative fragment. *)
Section Annotated.
  Context (irr : nat -> bool).

  Fixpoint irr_free_annotated (t : term) : bool :=
    match t with
    | tSort s => irr_free_sort irr s
    | tInd _ u args | tConstruct _ _ u args =>
        irr_free_instance irr u && forallb irr_free_annotated args
    | tConst _ u => irr_free_instance irr u
    | tEvar _ args => forallb irr_free_annotated args
    | tProd _ _ _ A B => irr_free_annotated A && irr_free_annotated B
    | tLambda _ _ _ A B t => irr_free_annotated A && irr_free_annotated B && irr_free_annotated t
    | tApp _ _ _ A B f u =>
        irr_free_annotated A && irr_free_annotated B && irr_free_annotated f && irr_free_annotated u
    | tLetIn _ _ b ty u T =>
        irr_free_annotated b && irr_free_annotated ty && irr_free_annotated u && irr_free_annotated T
    | _ => closedu 0 t
    end.
End Annotated.

Definition agree_off (irr : nat -> bool) (u u' : Instance.t) :=
  forall n, irr n = false -> nth_error u n = nth_error u' n.

Section Soundness.
Context (irr : nat -> bool) (u u' : Instance.t) (hag : agree_off irr u u').

Lemma subst_instance_level_expr_agree e :
  irr_level irr (LevelExpr.get_level e) = false ->
  subst_instance_level_expr u e = subst_instance_level_expr u' e.
Proof.
  destruct e as [l k]; cbn. intro h. unfold subst_instance_level_expr; cbn.
  destruct l as [| |n]; cbn in h |- *; try reflexivity.
  now rw (hag n h).
Qed.

Lemma subst_instance_universe_agree e :
  irr_free_universe irr e ->
  subst_instance_universe u e = subst_instance_universe u' e.
Proof.
  intro h. unfold irr_free_universe in h.
  apply LevelExprSet.for_all_spec in h; [|tc].
  rw /subst_instance_universe.
  apply Universe.equal_exprsets => l.
  rw /Universe.concat_map !Universe.fold_union_spec.
  split; intros [le [hin hl]]; exists le; split; try exact hin.
  - rw -subst_instance_level_expr_agree; [|exact hl].
    specialize (h le hin). cbn in h. now apply negb_true_iff in h.
  - rw subst_instance_level_expr_agree; [|exact hl].
    specialize (h le hin). cbn in h. now apply negb_true_iff in h.
Qed.

Lemma subst_instance_sort_agree s :
  irr_free_sort irr s -> subst_instance_sort u s = subst_instance_sort u' s.
Proof.
  destruct s as [| |e]; cbn; try reflexivity.
  intro h. cbn. f_equal. exact (subst_instance_universe_agree e h).
Qed.

Theorem irrelevant_instances_upper_conversion {Σ : global_env_ext} t :
  upper_fragment t -> irr_free_annotated irr t ->
  upper_conversion Σ (subst_instance u t) (subst_instance u' t).
Proof.
  induction 1; cbn [irr_free_annotated subst_instance subst_instance_constr]; intro h;
    unfold is_true in *;
    repeat match goal with h : (_ && _) = true |- _ =>
      apply andb_true_iff in h; destruct h end.
  - apply uc_refl.
  - cbn. rw (subst_instance_sort_agree s h). apply uc_refl.
  - apply uc_prod; [reflexivity|auto|auto].
  - apply uc_lambda; [reflexivity|auto|auto|auto].
  - apply uc_app; [reflexivity|auto|auto|auto|auto].
Qed.

End Soundness.
