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

    The existing comment at [EnvironmentTyping.v] ("A constructor type
    respects the given variance") has no definition behind it: [ind_variance]
    was not checked anywhere, so this condition does not follow from an
    existing one.  It is stated here, over PCUIC terms, and is not (yet) a
    field of [on_inductive]: [EnvironmentTyping] is a functor over an abstract
    term signature, and the kernel checker would have to decide it.  That
    integration is recorded in TO_REVIEW.md. *)

Section IrrelevantFree.
  Context (irr : nat -> bool).

  Definition irr_level (l : Level.t) :=
    match l with
    | Level.lvar n => irr n
    | _ => false
    end.

  Definition irr_free_universe (u : Universe.t) :=
    LevelExprSet.for_all (fun e => negb (irr_level (LevelExpr.get_level e))) u.

  Definition irr_free_sort (s : sort) :=
    match s with
    | sType u => irr_free_universe u
    | _ => true
    end.

  Definition irr_free_instance (u : Instance.t) := forallb irr_free_universe u.

  (** No irrelevant level in a sort node or a universe instance; binder
      annotation sorts are not inspected.  Primitive values are checked
      conservatively: they carry no binder annotation. *)
  Fixpoint irr_free (t : term) : bool :=
    match t with
    | tSort s => irr_free_sort s
    | tInd _ u args | tConstruct _ _ u args =>
        irr_free_instance u && forallb irr_free args
    | tConst _ u => irr_free_instance u
    | tEvar _ args => forallb irr_free args
    | tProd _ _ _ A B => irr_free A && irr_free B
    | tLambda _ _ _ A B t => irr_free A && irr_free B && irr_free t
    | tApp _ _ _ A B f u => irr_free A && irr_free B && irr_free f && irr_free u
    | tLetIn _ _ b ty u T => irr_free b && irr_free ty && irr_free u && irr_free T
    | tCase _ p c brs =>
        irr_free_instance p.(puinst) && irr_free_sort p.(psort)
        && forallb irr_free p.(pparams) && forallb irr_free p.(pindices)
        && irr_free p.(preturn) && irr_free c
        && forallb (fun br => irr_free br.(bbody)) brs
    | tProj _ u pars _ c => irr_free_instance u && forallb irr_free pars && irr_free c
    | tFix mfix _ | tCoFix mfix _ =>
        forallb (fun d => irr_free d.(dtype) && irr_free d.(dbody)) mfix
    | tPrim _ => closedu 0 t
    | _ => true
    end.

  Definition irr_free_decl (d : context_decl) :=
    irr_free d.(decl_type) && option_default irr_free d.(decl_body) true.

  Definition irr_free_context (Γ : context) := forallb irr_free_decl Γ.
End IrrelevantFree.

Definition irrelevant_positions (v : list Variance.t) (n : nat) : bool :=
  match nth_error v n with
  | Some Variance.Irrelevant => true
  | _ => false
  end.

Definition irrelevant_variance_ok_body (irr : nat -> bool) (idecl : one_inductive_body) :=
  irr_free_context irr idecl.(ind_indices)
  && forallb (fun c => irr_free_context irr c.(cstr_args)
                      && forallb (irr_free irr) c.(cstr_indices)) idecl.(ind_ctors)
  && forallb (fun p => irr_free irr p.(proj_type)) idecl.(ind_projs).

(** The well-formedness condition on a block's variance declaration. *)
Definition irrelevant_variance_ok (mdecl : mutual_inductive_body) : bool :=
  match mdecl.(ind_variance) with
  | None => true
  | Some v => forallb (irrelevant_variance_ok_body (irrelevant_positions v)) mdecl.(ind_bodies)
  end.

(** ** Soundness

    Two instances that agree off the irrelevant positions instantiate a term
    satisfying the condition to the same term up to binder annotation sorts.
    On the cumulative fragment, where annotation sorts are checked bounds that
    conversion ignores, this is [upper_conversion]. *)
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
  upper_fragment t -> irr_free irr t ->
  upper_conversion Σ (subst_instance u t) (subst_instance u' t).
Proof.
  induction 1; cbn [irr_free subst_instance subst_instance_constr]; intro h;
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
