(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Recursion.Specification Require Import RecursionHelpers.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivity.
From Stdlib Require Import ssreflect ssrbool.
Import PCUICEnvironment.

(** Adapt the syntactic constructor check to PCUIC's positivity interface. *)
Definition syntactic_positivity_checker : pcuic_positivity_checker :=
  fun _ kn mib i T => positive_constructor kn #|mib.(ind_bodies)| i T.

Definition syntactic_positivity_criterion : PositivityCriterion :=
  positivity_criterion_of_bool (fun _ => check_syntactic_positivity).

(** Acceptance is independent of the environment. *)
Lemma syntactic_positivity_stable : @PositivityStable syntactic_positivity_criterion.
Proof.
  constructor.
  intros Σ Σ' φ kn mib agreement accepted. exact accepted.
Qed.

(** Staged arities have neither constructors nor elimination metadata. *)
Lemma syntactic_positivity_of_completed {P Σ kn mib i body} :
  on_inductive (pc := syntactic_positivity_criterion) P Σ kn mib ->
  nth_error mib.(ind_bodies) i = Some body ->
  body.(ind_kelim) <> None ->
  check_syntactic_positivity kn mib = true.
Proof.
  intros formed selected completed.
  destruct (on_inductive_positive formed) as [staged|[accepted]]; [|exact accepted].
  pose proof (f_equal (fun block => nth_error block.(ind_bodies) i) staged) as empty.
  cbn [arities_decl ind_bodies] in empty.
  rw nth_error_map selected in empty. injection empty as empty.
  exfalso. apply completed. rw -empty. reflexivity.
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
  - unfold check_syntactic_positivity in accepted.
    move/andP: accepted => [_ checked].
    destruct (check_mutual_inductive_body_spec (fun i ctor => positive_constructor kn #|mib.(ind_bodies)| i ctor.(cstr_type)) mib) as [positive|]; [|discriminate].
    exact (positive_mutual_inductive_body_constructor _ _ _ _ _ _ positive selected constructed).
Qed.

Lemma syntactic_positivity_no_lets kn mib :
  check_syntactic_positivity kn mib = true ->
  (parameters_without_lets 0 (List.rev mib.(ind_params)) = true) /\
  indices_without_lets mib = true.
Proof.
  unfold check_syntactic_positivity, indices_without_lets.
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
