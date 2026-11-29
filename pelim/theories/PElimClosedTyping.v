(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PElim Require Import PElimTyping.
From MetaRocq.PElim.Syntax Require Import PElimClosed.
Import PElimEnvTyping PElimEnvironment PElimLookup.

Section ClosedTyping.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).

(** The subject of a local typing judgment is scoped in its context. *)
Lemma subject_closed Σ Γ t A :
  typing scheme Σ Γ t A -> closedn #|Γ| t.
Proof.
  revert Σ Γ t A. fix ih 5.
  intros Σ Γ t A typed. destruct typed; cbn [closedn length]; try reflexivity.
  - apply Nat.ltb_lt. now eapply nth_error_Some_length.
  - apply andb_true_iff. split; [exact (ih _ _ _ _ l.2.π2.1)|exact (ih _ _ _ _ typed)].
  - apply andb_true_iff. split.
    + apply andb_true_iff. split; [exact (ih _ _ _ _ l.2.π2.1)|exact (ih _ _ _ _ typed1)].
    + exact (ih _ _ _ _ typed2).
  - apply/andP; split; [|exact (ih _ _ _ _ typed1)].
    apply/andP; split; [|exact (ih _ _ _ _ typed2)].
    apply/andP; split; [exact (ih _ _ _ _ l.1)|exact (ih _ _ _ _ l.2.π2.1)].
  - apply/andP; split; [|exact (ih _ _ _ _ typed3)].
    apply/andP; split; [|exact (ih _ _ _ _ typed2)].
    apply/andP; split; [exact (ih _ _ _ _ l.2.π2.1)|exact (ih _ _ _ _ typed1)].
  - induction c0; cbn; [reflexivity| |exact IHc0].
    apply andb_true_iff. split; [exact (ih _ _ _ _ t0)|exact IHc0].
  - induction c0; cbn; [reflexivity| |exact IHc0].
    apply andb_true_iff. split; [exact (ih _ _ _ _ t0)|exact IHc0].
  - apply andb_true_iff. split.
    + clear typed1 e typed2. induction c1; cbn; [reflexivity| |exact IHc1].
      apply andb_true_iff. split; [exact (ih _ _ _ _ t0)|exact IHc1].
    + exact (ih _ _ _ _ typed1).
  - destruct p1; cbn; try reflexivity.
    apply/andP; split; [|exact (ih _ _ _ _ hty)].
    apply/andP; split; [|exact (ih _ _ _ _ hdef)].
    induction hvalue as [|value values checked rest scoped]; cbn; [reflexivity|].
    apply andb_true_iff. split; [exact (ih _ _ _ _ checked)|exact scoped].
  - exact (ih _ _ _ _ typed1).
  - now apply (ih _ _ _ _ typed).
  - exact (ih _ _ _ _ typed1).
  - exact (ih _ _ _ _ typed1).
  - apply/andP. split; [exact (ih _ _ _ _ typed2)|exact (ih _ _ _ _ typed1)].
Qed.

(** A formed inductive arity has a closed parameter and index context. *)
Lemma inductive_arity_context_closed {pc : PElimGlobalMaps.PositivityCriterion}
    Σ kn mib component :
  PElimGlobalMaps.on_inductive (pc := pc)
    (lift_typing (typing scheme)) Σ kn mib ->
  In component mib.(ind_bodies) ->
  closedn_ctx 0 (mib.(ind_params) ,,, component.(ind_indices)).
Proof.
  intros formed member. apply In_nth_error in member as [i selected].
  pose proof (Alli_nth_error _ _ _ _ _ _ (PElimGlobalMaps.onInductives formed) selected)
    as component_formation.
  destruct (PElimGlobalMaps.onArity component_formation) as [_ [s [arity _]]].
  pose proof (subject_closed _ _ _ _ arity) as closed.
  cbn [j_typ length] in closed.
  rw (PElimGlobalMaps.ind_arity_eq component_formation) !closedn_it_mkProd_or_LetIn in closed.
  rw closedn_ctx_app. apply/andP. move/andP: closed => [params /andP [indices _]].
  now split.
Qed.

(** Lookup in a well-formed environment supplies closure of every arity telescope
    in the selected mutual block. *)
Lemma declared_inductive_arity_context_closed
    (pc : PElimGlobalMaps.PositivityCriterion) (Σ : global_env) kn mib component :
  wf pc scheme Σ ->
  lookup_env Σ kn = Some (InductiveDecl mib) ->
  In component mib.(ind_bodies) ->
  closedn_ctx 0 (mib.(ind_params) ,,, component.(ind_indices)).
Proof.
  intros formed declared member.
  destruct (PElimGlobalMaps.lookup_on_global_env formed declared)
    as [Σ' [_ [_ on_decl]]].
  exact (inductive_arity_context_closed _ _ _ _ on_decl member).
Qed.
End ClosedTyping.

Section GlobalClosure.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (pc : PElimGlobalMaps.PositivityCriterion) (Σ : global_env).
Context (formed : wf pc scheme Σ).

(** Constant types and values are closed by their original formation judgments. *)
Lemma declared_constant_closed kn decl :
  declared_constant Σ kn decl ->
  closedn 0 decl.(cst_type) ×
    (forall body, decl.(cst_body) = Some body -> closedn 0 body).
Proof.
  intros declared.
  assert (found : lookup_env Σ kn = Some (ConstantDecl decl)).
  { apply lookup_global_Some_iff_In_NoDup; [|exact declared].
    eapply PElimGlobalMaps.NoDup_on_global_decls. exact formed.2. }
  destruct (PElimGlobalMaps.lookup_on_global_env formed found) as [prefix [_ [_ local]]].
  change (PElimGlobalMaps.on_constant_decl
    (lift_typing (typing scheme)) prefix kn decl) in local.
  destruct local as [checked _].
  cbn in checked. destruct decl.(cst_body) as [body|] eqn:body_at.
  - destruct checked as [value [s [domain _]]]. split.
    + exact (subject_closed _ _ _ _ _ domain).
    + intros value' [= <-]. exact (subject_closed _ _ _ _ _ value).
  - destruct checked as [_ [s [domain _]]]. split.
    + exact (subject_closed _ _ _ _ _ domain).
    + discriminate.
Qed.

(** An instantiated inductive telescope remains closed at depth zero. *)
Lemma declared_inductive_telescope_closed ind mib idecl u :
  declared_inductive Σ ind mib idecl ->
  closedn_ctx 0 (ind_telescope mib idecl u).
Proof.
  intros [declared selected].
  assert (found : lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib)).
  { apply lookup_global_Some_iff_In_NoDup; [|exact declared].
    eapply PElimGlobalMaps.NoDup_on_global_decls. exact formed.2. }
  unfold ind_telescope.
  rw closedn_subst_instance_context.
  eapply declared_inductive_arity_context_closed; [exact formed|exact found|].
  exact (nth_error_In _ _ selected).
Qed.
End GlobalClosure.
