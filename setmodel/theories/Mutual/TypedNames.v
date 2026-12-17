(* Distributed under the terms of the MIT license. *)
(** * A well-typed term mentions only declared names

    [names_ok Q t]: every global name of [t] that the locality predicate
    [wfm] of the set model looks at (constants, inductives of [tInd],
    [tConstruct], [tCase], [tProj] and [tNat]) satisfies [Q].  It recurses
    exactly where [wfm] does and is true on the other nodes.

    [typed_names_ok]: a term typed in a well-formed environment satisfies
    [names_ok] for the names the environment declares; the proof is an
    induction on typing ([typing_ind_env]), as [typecheck_ind_occ_ok] in
    [Nested/ModelTypedOccurrences.v].  The file is generic (no set model
    content). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICNatLiteralShape.

Set Default Goal Selector "!".

Fixpoint names_ok (Q : kername -> bool) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => names_ok Q A && names_ok Q B
  | tLambda _ _ _ A B t => names_ok Q A && names_ok Q B && names_ok Q t
  | tLetIn _ _ b B t T => names_ok Q b && names_ok Q B && names_ok Q t && names_ok Q T
  | tApp _ _ _ A B u w => names_ok Q A && names_ok Q B && names_ok Q u && names_ok Q w
  | tConst c _ => Q c
  | tNat ind _ => Q ind.(inductive_mind)
  | tStr _ _ e => names_ok Q e
  | tInd ind _ args => Q ind.(inductive_mind) && forallb (names_ok Q) args
  | tConstruct ind _ _ args => Q ind.(inductive_mind) && forallb (names_ok Q) args
  | tCase ci p c brs =>
    Q ci.(ci_ind).(inductive_mind) && forallb (names_ok Q) p.(pparams) && forallb (names_ok Q) p.(pindices) &&
    names_ok Q c && forallb (fun br => names_ok Q br.(bbody)) brs
  | tProj p _ _ _ c => Q p.(proj_ind).(inductive_mind) && names_ok Q c
  | tFix mfix _ => forallb (test_def (names_ok Q) (names_ok Q)) mfix
  | tUp _ _ A => names_ok Q A
  | tUpA T _ f => names_ok Q T && names_ok Q f
  | _ => true
  end.

Lemma names_ok_impl (P Q : kername -> bool) t : (forall c, P c -> Q c) -> names_ok P t -> names_ok Q t.
Proof.
  intros hPQ. induction t using term_forall_list_ind; cbn; intros h; rtoProp; try solve_all.
  all: try (repeat split; solve_all; fail).
  all: try (unfold test_def in *; cbn in *; rtoProp; intuition eauto; fail).
Qed.

Lemma names_ok_lift Q n k t : names_ok Q t -> names_ok Q (lift n k t).
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; intros h; rtoProp; try solve_all.
  all: try (repeat split; solve_all; fail).
  all: try (unfold test_def in *; cbn in *; rtoProp; intuition eauto; fail).
Qed.

(** Substituting variables keeps the names. *)
Lemma names_ok_subst_rels Q i k t :
  names_ok Q t -> names_ok Q (subst (repeat (tRel 0) i) k t).
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; intros h; rtoProp; try solve_all.
  all: try (repeat split; solve_all; fail).
  all: try (unfold test_def in *; cbn in *; rtoProp; intuition eauto; fail).
  destruct (k <=? n); [|reflexivity].
  destruct nth_error as [b|] eqn:e; [|reflexivity].
  apply nth_error_In, repeat_spec in e. subst b. reflexivity.
Qed.

(** The names a global environment declares. *)
Definition declb (Σ : global_env) (c : kername) : bool := isSome (lookup_env Σ c).

Lemma ctx_inst_names {cf : checker_flags} {pc : PositivityCriterion} {gc : GuardChecker} {Σ : global_env_ext} {Q Γ args Δ} :
  ctx_inst (fun Γ t T => (Σ ⨾ Γ ⊢ t : T) × names_ok Q t) Γ args Δ ->
  forallb (names_ok Q) args.
Proof. induction 1; cbn; auto. now rw t0.2. Qed.

Section Typed.
Context {positivity_criterion : PositivityCriterion}.

Lemma declared_minductive_declb {cf : checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ} {c mdecl} :
  declared_minductive Σ c mdecl -> declb Σ c.
Proof.
  intros d. pose proof (declared_minductive_to_gen (wfΣ := wfΣ) d) as hm.
  unfold declared_minductive_gen in hm. unfold declb. now rw hm.
Qed.

Lemma declared_constant_declb {cf : checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ} {c decl} :
  declared_constant Σ c decl -> declb Σ c.
Proof.
  intros d. pose proof (declared_constant_to_gen (wfΣ := wfΣ) d) as hm.
  unfold declared_constant_gen in hm. unfold declb. now rw hm.
Qed.

Theorem typecheck_names_ok {cf : checker_flags} {gc : GuardChecker} :
  env_prop (fun Σ Γ t T => names_ok (declb Σ.1) t)
           (fun Σ Γ j => lift_wfb_term (names_ok (declb Σ.1)) j)
           (fun Σ Γ => unit).
Proof.
  apply typing_ind_env; intros; cbn in *; rtoProp; auto.
  - destruct X as (Htm & s & (_ & Hty) & _). unfold lift_wfb_term.
    destruct (j_term j); cbn in *; rtoProp; [destruct Htm|]; auto.
  - unfold lift_wfb_term in H0; cbn in H0; rtoProp; auto.
  - match goal with h : declared_constant _ _ _ |- _ => exact (declared_constant_declb (wfΣ := wfΣ) h) end.
  - split; [exact (declared_minductive_declb (wfΣ := wfΣ) isdecl.p1)|exact (ctx_inst_names X0)].
  - split; [exact (declared_minductive_declb (wfΣ := wfΣ) isdecl.p1.p1)|exact (ctx_inst_names X0)].
  - pose proof (ctx_inst_names X2) as hpi. rw forallb_app in hpi. rtoProp. subst indices.
    repeat split; auto; [exact (declared_minductive_declb (wfΣ := wfΣ) isdecl.p1)|].
    clear -X4. induction X4; cbn; auto. rw IHX4 andb_true_r. repeat match goal with h : _ × _ |- _ => destruct h end; auto.
  - split; [exact (declared_minductive_declb (wfΣ := wfΣ) isdecl.p1.p1.p1)|auto].
  - unfold test_def, on_def_type, on_def_body, lift_wfb_term in *; cbn in *. solve_all.
  - unfold declb; cbn.
    match goal with
    | found : lookup_env _ _ = Some (InductiveDecl _) |- _ => now rw found
    end.
Qed.

Lemma typed_names_ok {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ t T :
  wf Σ.1 -> Σ ⨾ Γ ⊢ t : T -> names_ok (declb Σ.1) t.
Proof. intros wfΣ ty. exact (env_prop_typing typecheck_names_ok Σ wfΣ Γ t T ty). Qed.

Lemma wf_local_names_ok {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ :
  wf Σ.1 -> wf_local Σ Γ -> forallb (fun d => names_ok (declb Σ.1) d.(decl_type)) Γ.
Proof.
  intros wfΣ. induction 1; cbn; try reflexivity.
  all: apply/andP; split; [|assumption].
  all: match goal with h : lift_typing0 _ _ |- _ =>
         destruct h as [_ [s' [hty _]]]; exact (typed_names_ok _ _ _ _ wfΣ hty) end.
Qed.

End Typed.
