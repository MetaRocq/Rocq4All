(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses
  PCUICUpperBoundTyping PCUICUpperBoundPrincipality PCUICUpperBoundBidirectional
  PCUICUpperBoundEvaluation PCUICUpperBoundSubtyping.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition upper_accept_result Σ fuel (inferred : option term) A : bool :=
  match inferred with Some P => upper_subtyping_accept Σ fuel P A | None => false end.
Definition upper_bounds_ok {cf : checker_flags} Σ (na : aname) sa sb : bool :=
  wf_sortb Σ sa && wf_sortb Σ sb && eqb (relevance_of_sort sa) (binder_relevance na).

(** Structurally recursive validation, with a separate beta-step budget per
    comparison. A success is a certified principal type; None is inconclusive
    (including invalid input, unsupported syntax, or insufficient budget).
    Nested conditionals ensure sorting checks precede use of their types. *)
Fixpoint upper_infer_bounded {cf : checker_flags} Σ fuel Γ t : option term :=
  match t with
  | tRel i => upper_read_variable Γ i
  | tSort s => if wf_sortb Σ s then Some (tSort (Sort.super s)) else None
  | tProd na sa sb A B =>
      if upper_bounds_ok Σ na sa sb then
        if upper_accept_result Σ fuel (upper_infer_bounded Σ fuel Γ A) (tSort sa) then
          if upper_accept_result Σ fuel (upper_infer_bounded Σ fuel (Γ ,, vass na sa A) B) (tSort sb)
          then Some (tSort (Sort.sort_of_product sa sb)) else None
        else None
      else None
  | tLambda na sa sb A B b =>
      if upper_bounds_ok Σ na sa sb then
        if upper_accept_result Σ fuel (upper_infer_bounded Σ fuel Γ A) (tSort sa) then
          if upper_accept_result Σ fuel (upper_infer_bounded Σ fuel (Γ ,, vass na sa A) B) (tSort sb) then
            if upper_accept_result Σ fuel (upper_infer_bounded Σ fuel (Γ ,, vass na sa A) b) B
            then Some (tProd na sa sb A B) else None
          else None
        else None
      else None
  | tApp na sa sb A B f u =>
      if upper_bounds_ok Σ na sa sb then
        if upper_accept_result Σ fuel (upper_infer_bounded Σ fuel Γ A) (tSort sa) then
          if upper_accept_result Σ fuel (upper_infer_bounded Σ fuel (Γ ,, vass na sa A) B) (tSort sb) then
            if upper_accept_result Σ fuel (upper_infer_bounded Σ fuel Γ f) (tProd na sa sb A B) then
              if upper_accept_result Σ fuel (upper_infer_bounded Σ fuel Γ u) A
              then Some (subst10 u B) else None
            else None
          else None
        else None
      else None
  | _ => None
  end.

(** Unlike a check against an externally sorted target, this interface checks
    the expected type too, at the caller's supplied universe bound. The
    context is still supplied by the caller; no context validator is claimed. *)
Definition upper_check_at {cf : checker_flags} Σ fuel Γ t A s : bool :=
  if wf_sortb Σ s then
    if upper_accept_result Σ fuel (upper_infer_bounded Σ fuel Γ A) (tSort s)
    then upper_accept_result Σ fuel (upper_infer_bounded Σ fuel Γ t) A else false
  else false.

Section Soundness.
Context {cf : checker_flags} {Σ : global_env_ext}.
Lemma upper_bounds_ok_sound na sa sb : upper_bounds_ok Σ na sa sb = true ->
  wf_sort Σ sa /\ wf_sort Σ sb /\ isSortRelOpt sa (Some (binder_relevance na)).
Proof.
  unfold upper_bounds_ok. intro accepted.
  repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H end.
  split; [apply (elimT (wf_sort_reflect Σ)); assumption|].
  split; [apply (elimT (wf_sort_reflect Σ)); assumption|]. now apply eqb_eq.
Qed.
Lemma upper_accept_result_sound fuel Γ t A inferred :
  (forall P, inferred = Some P -> upper_infers Σ Γ t P) ->
  upper_accept_result Σ fuel inferred A = true -> upper_checks Σ Γ t A.
Proof.
  destruct inferred as [P|]; cbn [upper_accept_result]; [|discriminate].
  intros typed accepted. econstructor; [apply typed; reflexivity|].
  now apply (upper_subtyping_accept_sound Σ fuel).
Qed.

Theorem upper_infer_bounded_sound fuel Γ t P : upper_infer_bounded Σ fuel Γ t = Some P ->
  upper_infers Σ Γ t P.
Proof.
  induction t in Γ, P |- *; cbn [upper_infer_bounded]; intro run; try discriminate.
  - apply ui_rel, upper_read_lookup. exact run.
  - match type of run with context [wf_sortb Σ ?s] => destruct (wf_sortb Σ s) eqn:valid end; inversion run; subst.
    apply ui_sort, (elimT (wf_sort_reflect Σ)). exact valid.
  - match type of run with context [upper_bounds_ok Σ ?na ?sa ?sb] => destruct (upper_bounds_ok Σ na sa sb) eqn:bounds end; [|discriminate].
    repeat match type of run with context [if ?b then _ else _] => destruct b eqn:?; [|discriminate] end.
    inversion run; subst. destruct (upper_bounds_ok_sound _ _ _ bounds) as [wsa [wsb rel]].
    apply ui_prod; try assumption; eapply upper_accept_result_sound; eauto.
  - match type of run with context [upper_bounds_ok Σ ?na ?sa ?sb] => destruct (upper_bounds_ok Σ na sa sb) eqn:bounds end; [|discriminate].
    repeat match type of run with context [if ?b then _ else _] => destruct b eqn:?; [|discriminate] end.
    inversion run; subst. destruct (upper_bounds_ok_sound _ _ _ bounds) as [wsa [wsb rel]].
    apply ui_lambda; try assumption; eapply upper_accept_result_sound; eauto.
  - match type of run with context [upper_bounds_ok Σ ?na ?sa ?sb] => destruct (upper_bounds_ok Σ na sa sb) eqn:bounds end; [|discriminate].
    repeat match type of run with context [if ?b then _ else _] => destruct b eqn:?; [|discriminate] end.
    inversion run; subst. destruct (upper_bounds_ok_sound _ _ _ bounds) as [wsa [wsb rel]].
    eapply ui_app; try assumption; eapply upper_accept_result_sound; eauto.
Qed.

Lemma upper_accept_result_more fuel extra inferred inferred' A :
  (forall P, inferred = Some P -> inferred' = Some P) ->
  upper_accept_result Σ fuel inferred A = true -> upper_accept_result Σ (fuel + extra) inferred' A = true.
Proof.
  destruct inferred as [P|]; cbn [upper_accept_result]; [|discriminate].
  intros stable accepted. unfold upper_accept_result. rw (stable P eq_refl).
  exact (upper_subtyping_accept_more _ _ _ _ _ accepted).
Qed.

Theorem upper_infer_bounded_more fuel extra Γ t P : upper_infer_bounded Σ fuel Γ t = Some P ->
  upper_infer_bounded Σ (fuel + extra) Γ t = Some P.
Proof.
  induction t in Γ, P |- *; cbn [upper_infer_bounded]; intro run; try discriminate; try exact run.
  all: repeat match type of run with context [if ?b then _ else _] =>
    destruct b eqn:?; [|discriminate] end.
  all: inversion run; subst.
  all: repeat match goal with
    |- context [upper_accept_result ?environment ?budget ?result ?A] =>
      let accepted := fresh "accepted" in
      assert (accepted : upper_accept_result environment budget result A = true)
        by (eapply upper_accept_result_more; [|eassumption]; intros; eauto);
      rw accepted
    end; reflexivity.
Qed.

Corollary upper_infer_bounded_typing fuel Γ t P : upper_infer_bounded Σ fuel Γ t = Some P ->
  upper_typing Σ Γ t P.
Proof. intro run. apply upper_infers_sound. exact (upper_infer_bounded_sound _ _ _ _ run). Qed.
Corollary upper_infer_bounded_principal fuel Γ t P : upper_infer_bounded Σ fuel Γ t = Some P ->
  upper_read_type Γ t = Some P /\ forall A, upper_typing Σ Γ t A -> upper_subtype Σ P A.
Proof.
  intro run. pose proof (upper_infer_bounded_sound _ _ _ _ run) as inferred.
  split; [exact (upper_infers_read inferred)|intros A typed; exact (upper_infers_principal inferred typed)].
Qed.
Theorem upper_check_at_sound fuel Γ t A s : upper_check_at Σ fuel Γ t A s = true ->
  upper_typing Σ Γ A (tSort s) /\ upper_typing Σ Γ t A.
Proof.
  unfold upper_check_at. destruct (wf_sortb Σ s) eqn:wfs; [|discriminate].
  destruct (upper_accept_result Σ fuel (upper_infer_bounded Σ fuel Γ A) (tSort s)) eqn:sorts;
    [|discriminate]. intro accepted.
  assert (sorted : upper_typing Σ Γ A (tSort s)).
  { eapply upper_checks_sound.
    - eapply upper_accept_result_sound; [intros; eapply upper_infer_bounded_sound; eassumption|exact sorts].
    - apply ut_sort, (elimT (wf_sort_reflect Σ)). exact wfs. }
  split; [exact sorted|]. eapply upper_checks_sound; [|exact sorted].
  eapply upper_accept_result_sound; [intros; eapply upper_infer_bounded_sound; eassumption|exact accepted].
Qed.
Theorem upper_check_at_more fuel extra Γ t A s : upper_check_at Σ fuel Γ t A s = true ->
  upper_check_at Σ (fuel + extra) Γ t A s = true.
Proof.
  unfold upper_check_at. destruct (wf_sortb Σ s); [|discriminate].
  destruct (upper_accept_result Σ fuel (upper_infer_bounded Σ fuel Γ A) (tSort s)) eqn:sorts;
    [|discriminate]. intro accepted.
  assert (sorts' : upper_accept_result Σ (fuel + extra)
    (upper_infer_bounded Σ (fuel + extra) Γ A) (tSort s) = true).
  { eapply upper_accept_result_more; [intros; eapply upper_infer_bounded_more; eassumption|exact sorts]. }
  rw sorts'. eapply upper_accept_result_more; [intros; eapply upper_infer_bounded_more; eassumption|exact accepted].
Qed.
End Soundness.
