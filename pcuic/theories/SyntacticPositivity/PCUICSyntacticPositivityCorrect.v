(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import
  PCUICAst PCUICInduction PCUICLiftSubst PCUICWeakeningEnv PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.SyntacticPositivity Require Import
  PCUICSyntacticPositivity PCUICSyntacticPositivityUniformParameters.
From Stdlib Require Import ssreflect ssrbool.
Import PCUICEnvironment.

(** Adapt the syntactic constructor check to PCUIC's positivity interface. *)
Definition syntactic_positivity_checker (_ : global_env_ext) kn mib i T :=
  positive_constructor kn #|mib.(ind_bodies)| i T.

(** The syntactic criterion also checks lifts at uniform positions. *)
Definition syntactic_positivity_criterion : PositivityCriterion :=
  positivity_criterion_of_bool check_syntactic_positivity.

Section ConstraintExtension.
  Context {Σ Σ' : global_env_ext}.
  Context (constraints :
    UnivConstraintSet.Subset (global_ext_constraints Σ) (global_ext_constraints Σ')).

  Local Lemma syntactic_eq_sort_weaken s s' :
    syntactic_eq_sort Σ s s' = true -> syntactic_eq_sort Σ' s s' = true.
  Proof.
    rw !syntactic_eq_sort_spec. now apply eq_sort_subset.
  Qed.

  Local Lemma trivial_arity_lift_weaken T s' :
    trivial_arity_lift Σ T s' = true -> trivial_arity_lift Σ' T s' = true.
  Proof.
    revert T. fix ih 1. intros T. destruct T; cbn; try discriminate.
    - exact (syntactic_eq_sort_weaken _ _).
    - intros [equal rest]%andb_true_iff.
      apply andb_true_iff. split; [now apply syntactic_eq_sort_weaken|now apply ih].
  Qed.

  Local Lemma trivial_parameter_lifts_weaken arg :
    trivial_parameter_lifts Σ arg = true -> trivial_parameter_lifts Σ' arg = true.
  Proof.
    revert arg. fix ih 1. intros arg. destruct arg; cbn; try discriminate; auto.
    all: intros [equal rest]%andb_true_iff; apply andb_true_iff;
      split; [eauto using syntactic_eq_sort_weaken, trivial_arity_lift_weaken|now apply ih].
  Qed.

  Local Lemma check_uniform_field_lifts_weaken kn ninds u count ty :
    check_uniform_field_lifts Σ kn ninds u count ty = true ->
    check_uniform_field_lifts Σ' kn ninds u count ty = true.
  Proof.
    revert ty. fix ih 1. intros ty. destruct ty; cbn; auto.
    all: match goal with
    | |- (if ?test then _ else _) = true -> _ =>
      destruct test; [|easy];
      rw !forallb_forall; intros checked arg member;
      apply trivial_parameter_lifts_weaken, checked, member
    end.
  Qed.

  Local Lemma check_uniform_parameter_lifts_weaken kn mib :
    check_uniform_parameter_lifts Σ kn mib = true ->
    check_uniform_parameter_lifts Σ' kn mib = true.
  Proof.
    unfold check_uniform_parameter_lifts. cbn zeta.
    rw !forallb_forall. intros checked body member.
    specialize (checked body member).
    rw !forallb_forall in checked |- *. intros ctor constructor_member.
    specialize (checked ctor constructor_member).
    rw !forallb_forall in checked |- *. intros field field_member.
    specialize (checked field field_member).
    destruct field as [na [value|] ty s]; cbn in *; auto.
    now apply check_uniform_field_lifts_weaken.
  Qed.
End ConstraintExtension.

Section UniverseSubstitution.
  Context {cf : checker_flags} {Σ Σ' : global_env_ext} {u : Instance.t}.
  Context (constraints :
    valid_constraints (global_ext_constraints Σ')
      (subst_instance_cstrs u (global_ext_constraints Σ))).

  Local Lemma syntactic_eq_sort_instance s s' :
    syntactic_eq_sort Σ s s' = true ->
    syntactic_eq_sort Σ' (subst_instance_sort u s) (subst_instance_sort u s') = true.
  Proof.
    rw !syntactic_eq_sort_spec.
    exact (eq_sort_subst_instance _ _ u constraints s s').
  Qed.

  Local Lemma trivial_arity_lift_instance T s' :
    trivial_arity_lift Σ T s' = true ->
    trivial_arity_lift Σ' T@[u] (subst_instance_sort u s') = true.
  Proof.
    revert T. fix ih 1. intros T. destruct T; cbn; try discriminate.
    - exact (syntactic_eq_sort_instance _ _).
    - intros [equal rest]%andb_true_iff.
      apply andb_true_iff. split; [|now apply ih].
      rw -subst_instance_arity_up_sort. now apply syntactic_eq_sort_instance.
  Qed.

  (** Triviality of the lifts is preserved by a valid universe instance. *)
  Lemma trivial_parameter_lifts_instance arg :
    trivial_parameter_lifts Σ arg = true -> trivial_parameter_lifts Σ' arg@[u] = true.
  Proof.
    revert arg. fix ih 1. intros arg. destruct arg; cbn; try discriminate; auto.
    all: intros [equal rest]%andb_true_iff; apply andb_true_iff;
      split; [eauto using syntactic_eq_sort_instance, trivial_arity_lift_instance|now apply ih].
  Qed.
End UniverseSubstitution.

(** Extending the constraints preserves every accepted universe equality. *)
#[export] Instance syntactic_positivity_stable : @PositivityStable syntactic_positivity_criterion.
Proof.
  constructor.
  intros Σ Σ' φ kn mib [universes _ _ _] [accepted].
  apply box. unfold check_syntactic_positivity in *.
  move/andP: accepted => [shape lifts]. apply/andP. split; auto.
  eapply check_uniform_parameter_lifts_weaken; [|exact lifts].
  apply global_ext_constraints_app. exact (proj2 universes).
Qed.

(** Staged arities have neither constructors nor elimination metadata. *)
Lemma syntactic_positivity_full_of_completed {P Σ kn mib i body} :
  on_inductive (pc := syntactic_positivity_criterion) P Σ kn mib ->
  nth_error mib.(ind_bodies) i = Some body ->
  body.(ind_kelim) <> None ->
  check_syntactic_positivity Σ kn mib = true.
Proof.
  intros formed selected completed.
  destruct (on_inductive_positive formed) as [staged|[accepted]]; [|exact accepted].
  pose proof (f_equal (fun block => nth_error block.(ind_bodies) i) staged) as empty.
  cbn [arities_decl ind_bodies] in empty.
  rw nth_error_map selected in empty. injection empty as empty.
  exfalso. apply completed. rw -empty. reflexivity.
Qed.

(** Recover the structural part of syntactic positivity for a completed block. *)
Lemma syntactic_positivity_of_completed {P Σ kn mib i body} :
  on_inductive (pc := syntactic_positivity_criterion) P Σ kn mib ->
  nth_error mib.(ind_bodies) i = Some body ->
  body.(ind_kelim) <> None ->
  check_syntactic_positivity_shape kn mib = true.
Proof.
  intros formed selected completed.
  pose proof (syntactic_positivity_full_of_completed formed selected completed) as check.
  now apply andb_true_iff in check as [? _].
Qed.

(** Recover the uniform lift check for an individual constructor assumption. *)
Lemma checked_uniform_field_lifts Σ kn mib body ctor field :
  check_uniform_parameter_lifts Σ kn mib = true ->
  In body mib.(ind_bodies) ->
  In ctor body.(ind_ctors) ->
  In field ctor.(cstr_args) ->
  field.(decl_body) = None ->
  check_uniform_field_lifts Σ kn #|mib.(ind_bodies)| (abstract_ind_instance mib)
    (count_uniform_parameters kn mib) field.(decl_type) = true.
Proof.
  unfold check_uniform_parameter_lifts. cbn zeta.
  intros accepted member ctor_member field_member assumption_field.
  apply forallb_forall with (x := body) in accepted; [|exact member].
  apply forallb_forall with (x := ctor) in accepted; [|exact ctor_member].
  apply forallb_forall with (x := field) in accepted; [|exact field_member].
  now rw assumption_field in accepted.
Qed.

Lemma syntactic_constructor_positivity_of_formation P Σ kn mib i body j ctor :
  on_inductive (pc := syntactic_positivity_criterion) P Σ kn mib ->
  nth_error mib.(ind_bodies) i = Some body ->
  nth_error body.(ind_ctors) j = Some ctor ->
  positive_constructor kn #|mib.(ind_bodies)| i ctor.(cstr_type) = true.
Proof.
  intros formed selected constructed.
  destruct (on_inductive_positive formed) as [staged|[accepted]].
  - pose proof (f_equal (fun block => nth_error block.(ind_bodies) i) staged) as empty.
    cbn [arities_decl ind_bodies] in empty.
    rw nth_error_map selected in empty. injection empty as empty.
    assert (constructors_empty : body.(ind_ctors) = []) by
      (rw -empty; reflexivity).
    rw constructors_empty in constructed. destruct j; discriminate.
  - unfold check_syntactic_positivity, check_syntactic_positivity_shape in accepted.
    move/andP: accepted => [/andP [_ checked] _].
    destruct (check_mutual_inductive_body_spec (fun i ctor => positive_constructor kn #|mib.(ind_bodies)| i ctor.(cstr_type)) mib) as [positive|]; [|discriminate].
    exact (positive_mutual_inductive_body_constructor _ _ _ _ _ _ positive selected constructed).
Qed.

(** Skip the uniform prefix in declaration order, counting assumptions only.
    The generator leaves a let immediately after the last uniform assumption
    in the non-uniform suffix, so it must be rejected here too. *)
Fixpoint parameters_without_lets (uniform : nat) (params : context) : bool :=
  match params with
  | [] => true
  | d :: params =>
    match uniform, d.(decl_body) with
    | 0, Some _ => false
    | 0, None => parameters_without_lets 0 params
    | S n, None => parameters_without_lets n params
    | S _, Some _ => parameters_without_lets uniform params
    end
  end.

Definition indices_without_lets (mib : mutual_inductive_body) : bool :=
  forallb (fun body => forallb (fun d => match d.(decl_body) with None => true | Some _ => false end) body.(ind_indices))
    mib.(ind_bodies).

Lemma syntactic_positivity_no_lets kn mib :
  check_syntactic_positivity_shape kn mib = true ->
  (parameters_without_lets 0 (List.rev mib.(ind_params)) = true) /\
  indices_without_lets mib = true.
Proof.
  unfold check_syntactic_positivity_shape, indices_without_lets.
  move/andP => [/andP [params indices] _].
  assert (context_check : forall ctx,
    forallb (fun d => match d.(decl_body) with None => true | Some _ => false end) ctx =
    is_assumption_context ctx).
  { induction ctx as [|[na [value|] A s] ctx ih]; cbn; auto. }
  assert (parameter_check : forall ctx, parameters_without_lets 0 ctx =
    forallb (fun d => match d.(decl_body) with None => true | Some _ => false end) ctx).
  { induction ctx as [|[na [value|] A s] ctx ih]; cbn; auto. }
  split.
  - rw parameter_check.
    assert (all_params : forallb (fun d => match d.(decl_body) with None => true | Some _ => false end)
      mib.(ind_params) = true) by now rw context_check.
    apply forallb_forall. intros d member.
    apply (proj1 (forallb_forall _ _) all_params d). now apply in_rev.
  - apply forallb_forall. intros body member. rw context_check.
    exact (proj1 (forallb_forall _ _) indices body member).
Qed.

(** Positivity of fields under substitution. *)

Lemma positive_argument_absent kn ninds t :
  no_ind_occ kn t = true -> positive_argument kn ninds t = true.
Proof.
  destruct t; cbn [positive_argument]; intro absent; now rw absent.
Qed.

Lemma positive_argument_subst kn ninds t values k
    (free : forallb (no_ind_occ kn) values = true) :
  positive_argument kn ninds t = true ->
  positive_argument kn ninds (subst values k t) = true.
Proof.
  induction t using term_forall_list_ind in k |- *; intro positive.
  all: match type of positive with
    | positive_argument _ _ ?t = true =>
      destruct (no_ind_occ kn t) eqn:absent
    end.
  all: try solve [apply positive_argument_absent;
    exact (no_ind_occ_subst kn _ values k free absent)].
  all: cbn [positive_argument] in positive; rw absent in positive; try discriminate.
  - apply andb_true_iff in positive as [domain codomain].
    cbn [subst positive_argument].
    destruct (no_ind_occ kn (tProd n sA sB (subst values k t1)
      (subst values (S k) t2))); [reflexivity|].
    apply andb_true_iff. split; [|now apply IHt2].
    exact (no_ind_occ_subst kn t1 values k free domain).
  - apply andb_true_iff in positive as [prefix body].
    apply andb_true_iff in prefix as [value domain].
    cbn [subst positive_argument].
    destruct (no_ind_occ kn (tLetIn n sB (subst values k t1)
      (subst values k t2) (subst values (S k) t3) (subst values (S k) t4)));
      [reflexivity|].
    apply andb_true_iff. split; [|now apply IHt3].
    apply andb_true_iff. split;
      eapply no_ind_occ_subst; eassumption.
  - cbn [subst positive_argument].
    destruct (no_ind_occ kn (tInd i u (map (subst values k) args)));
      [reflexivity|].
    apply andb_true_iff in positive as [head arguments].
    rw head. cbn. rw forallb_map.
    apply All_forallb. eapply All_impl; [exact (forallb_All _ _ arguments)|].
    intros arg absent_arg. exact (no_ind_occ_subst kn arg values k free absent_arg).
  - cbn [subst positive_argument no_ind_occ].
    destruct (no_ind_occ kn (subst values k t)); [reflexivity|now apply IHt].
  - cbn [subst positive_argument no_ind_occ].
    destruct (no_ind_occ kn (subst values k t2)); [reflexivity|now apply IHt2].
Qed.
