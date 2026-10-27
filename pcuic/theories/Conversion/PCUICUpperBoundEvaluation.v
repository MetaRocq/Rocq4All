(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICUpperBoundEquality PCUICUpperBoundInjectivity PCUICUpperBoundTyping
  PCUICUpperBoundReduction PCUICUpperBoundComparison PCUICUpperBoundSubtyping.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

(** One deterministic contextual beta step. Root beta takes priority;
    otherwise applications expose their function before visiting their
    argument and annotations. Products/lambdas visit every supported field.
    Stored universe bounds and binder names are retained. *)
Fixpoint upper_reduce_once (t : term) : option term :=
  match t with
  | tProd na sa sb A B =>
      match upper_reduce_once A with
      | Some A' => Some (tProd na sa sb A' B)
      | None => option_map (fun B' => tProd na sa sb A B') (upper_reduce_once B)
      end
  | tLambda na sa sb A B b =>
      match upper_reduce_once A with
      | Some A' => Some (tLambda na sa sb A' B b)
      | None => match upper_reduce_once B with
        | Some B' => Some (tLambda na sa sb A B' b)
        | None => option_map (fun b' => tLambda na sa sb A B b') (upper_reduce_once b)
        end
      end
  | tApp na sa sb A B f u =>
      match f with
      | tLambda _ _ _ _ _ b => Some (subst10 u b)
      | _ => match upper_reduce_once f with
        | Some f' => Some (tApp na sa sb A B f' u)
        | None => match upper_reduce_once u with
          | Some u' => Some (tApp na sa sb A B f u')
          | None => match upper_reduce_once A with
            | Some A' => Some (tApp na sa sb A' B f u)
            | None => option_map (fun B' => tApp na sa sb A B' f u) (upper_reduce_once B)
            end
          end
        end
      end
  | _ => None
  end.

Local Ltac reduce_cases :=
  repeat match goal with
  | H : context [match upper_reduce_once ?t with _ => _ end] |- _ =>
      destruct (upper_reduce_once t) eqn:?
  | H : context [option_map _ (upper_reduce_once ?t)] |- _ =>
      destruct (upper_reduce_once t) eqn:?
  end; cbn in *; try discriminate.

Theorem upper_reduce_once_sound {t u} : upper_reduce_once t = Some u -> upper_step t u.
Proof.
  induction t in u |- *; cbn [upper_reduce_once]; intro run; try discriminate.
  - reduce_cases; inversion run; subst; eauto using ur_prod_domain, ur_prod_codomain.
  - reduce_cases; inversion run; subst; eauto using ur_lambda_domain, ur_lambda_codomain, ur_lambda_body.
  - destruct t3; try (inversion run; subst; apply ur_beta).
    all: reduce_cases; inversion run; subst;
      eauto using ur_app_function, ur_app_argument, ur_app_domain, ur_app_codomain.
Qed.

Theorem upper_reduce_once_stuck {t} : upper_reduce_once t = None ->
  forall u, ~ upper_step t u.
Proof.
  intros stopped u step. revert stopped. induction step; cbn [upper_reduce_once]; intro stopped;
    try discriminate.
  all: try (reduce_cases; congruence).
  all: destruct f; reduce_cases; congruence.
Qed.

Fixpoint upper_fragmentb (t : term) : bool :=
  match t with
  | tRel _ | tSort _ => true
  | tProd _ _ _ A B => upper_fragmentb A && upper_fragmentb B
  | tLambda _ _ _ A B t => upper_fragmentb A && upper_fragmentb B && upper_fragmentb t
  | tApp _ _ _ A B f u => upper_fragmentb A && upper_fragmentb B && upper_fragmentb f && upper_fragmentb u
  | _ => false
  end.

Lemma upper_fragmentb_spec t : upper_fragmentb t = true <-> upper_fragment t.
Proof.
  split.
  - induction t; cbn [upper_fragmentb]; intro supported; try discriminate;
      repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H end;
      constructor; auto.
  - intro supported. induction supported; cbn [upper_fragmentb]; now rw ?IHsupported1 ?IHsupported2 ?IHsupported3 ?IHsupported4.
Qed.

(** The budget counts beta steps, not syntax visits. Even budget zero can
    return an already normal supported term. None means exhausted budget or
    an unsupported endpoint, never a typing/conversion rejection. *)
Fixpoint upper_normalize (fuel : nat) (t : term) : option term :=
  match upper_reduce_once t with
  | None => if upper_fragmentb t then Some t else None
  | Some u => match fuel with 0 => None | S rest => upper_normalize rest u end
  end.

Theorem upper_normalize_sound fuel t n : upper_normalize fuel t = Some n ->
  upper_steps t n /\ upper_fragment n /\ forall u, ~ upper_step n u.
Proof.
  induction fuel in t |- *; cbn [upper_normalize]; destruct (upper_reduce_once t) eqn:step.
  - discriminate.
  - destruct (upper_fragmentb t) eqn:supported; intro answer; inversion answer; subst.
    split; [constructor|]. split; [now apply upper_fragmentb_spec|now apply upper_reduce_once_stuck].
  - intro answer. destruct (IHfuel _ answer) as [steps [supported normal]].
    split; [eapply urs_cons; [now apply upper_reduce_once_sound|exact steps]|auto].
  - destruct (upper_fragmentb t) eqn:supported; intro answer; inversion answer; subst.
    split; [constructor|]. split; [now apply upper_fragmentb_spec|now apply upper_reduce_once_stuck].
Qed.

Theorem upper_normalize_more fuel t n extra : upper_normalize fuel t = Some n ->
  upper_normalize (fuel + extra) t = Some n.
Proof.
  induction fuel in t |- *; cbn [Nat.add upper_normalize]; destruct (upper_reduce_once t) eqn:step.
  - discriminate.
  - intro answer. destruct extra; cbn [Nat.add upper_normalize]; try rw step; exact answer.
  - apply IHfuel.
  - intro answer. exact answer.
Qed.

Theorem upper_normalize_unique fuel more t n m :
  upper_normalize fuel t = Some n -> upper_normalize more t = Some m -> n = m.
Proof.
  intros left right. pose proof (upper_normalize_more _ _ _ more left) as left'.
  pose proof (upper_normalize_more _ _ _ fuel right) as right'.
  rw Nat.add_comm in right'. congruence.
Qed.

Section Typed.
Context {cf : checker_flags} {Σ : global_env_ext}.
Theorem upper_normalize_typing {Γ t A fuel n} : upper_typing Σ Γ t A -> upper_wf_context Σ Γ ->
  upper_normalize fuel t = Some n -> upper_typing Σ Γ n A.
Proof.
  intros typed valid answer. destruct (upper_normalize_sound _ _ _ answer) as [steps _].
  eapply upper_typing_steps; eassumption.
Qed.

(** This theorem consumes strong normalization of this input. It does NOT
    establish strong normalization of all typed terms in the fragment. *)
Theorem upper_normalize_of_accessible {Γ t A} :
  Acc (fun u t => upper_step t u) t -> upper_typing Σ Γ t A -> upper_wf_context Σ Γ ->
  exists fuel n, upper_normalize fuel t = Some n.
Proof.
  intro accessible. induction accessible as [t acc IH]. intros typed valid.
  destruct (upper_reduce_once t) as [u|] eqn:step.
  - pose proof (upper_reduce_once_sound step) as reduction.
    destruct (IH u reduction (upper_typing_step typed _ reduction valid) valid) as [fuel [n run]].
    exists (S fuel), n. cbn [upper_normalize]. now rw step.
  - exists 0, t. cbn [upper_normalize]. rw step.
    pose proof (proj2 (upper_fragmentb_spec t) (upper_typing_fragment typed)) as supported.
    now rw supported.
Qed.
End Typed.

(** Reducing acceptance shortcuts. False remains inconclusive, including
    exhaustion; these functions do not claim a negative decision. *)
Definition upper_conversion_accept Σ fuel t u : bool :=
  match upper_normalize fuel t, upper_normalize fuel u with
  | Some n, Some m => upper_conversion_shortcut Σ n m
  | _, _ => false
  end.
Definition upper_subtyping_accept Σ fuel t u : bool :=
  match upper_normalize fuel t, upper_normalize fuel u with
  | Some n, Some m => upper_subtyping_shortcut Σ n m
  | _, _ => false
  end.
Theorem upper_conversion_accept_sound Σ fuel t u : upper_conversion_accept Σ fuel t u = true ->
  upper_conversion Σ t u.
Proof.
  unfold upper_conversion_accept. destruct (upper_normalize fuel t) as [n|] eqn:left; [|discriminate].
  destruct (upper_normalize fuel u) as [m|] eqn:right; [|discriminate]. intro accepted.
  destruct (upper_normalize_sound _ _ _ left) as [steps _].
  destruct (upper_normalize_sound _ _ _ right) as [steps' _].
  eapply uc_trans; [exact (upper_steps_conversion steps)|].
  eapply uc_trans; [now apply upper_conversion_shortcut_sound|].
  apply uc_sym, upper_steps_conversion. exact steps'.
Qed.
Theorem upper_subtyping_accept_sound Σ fuel t u : upper_subtyping_accept Σ fuel t u = true ->
  upper_subtype Σ t u.
Proof.
  unfold upper_subtyping_accept. destruct (upper_normalize fuel t) as [n|] eqn:left; [|discriminate].
  destruct (upper_normalize fuel u) as [m|] eqn:right; [|discriminate]. intro accepted.
  destruct (upper_normalize_sound _ _ _ left) as [steps _].
  destruct (upper_normalize_sound _ _ _ right) as [steps' _].
  eapply upper_subtype_trans; [apply upper_subtype_conversion; exact (upper_steps_conversion steps)|].
  eapply upper_subtype_trans; [now apply upper_subtyping_shortcut_sound|].
  apply upper_subtype_conversion, uc_sym, upper_steps_conversion. exact steps'.
Qed.

Theorem upper_conversion_accept_more Σ fuel t u extra : upper_conversion_accept Σ fuel t u = true ->
  upper_conversion_accept Σ (fuel + extra) t u = true.
Proof.
  unfold upper_conversion_accept. destruct (upper_normalize fuel t) eqn:left; [|discriminate].
  destruct (upper_normalize fuel u) eqn:right; [|discriminate]. intro accepted.
  rw (upper_normalize_more _ _ _ extra left) (upper_normalize_more _ _ _ extra right). exact accepted.
Qed.
Theorem upper_subtyping_accept_more Σ fuel t u extra : upper_subtyping_accept Σ fuel t u = true ->
  upper_subtyping_accept Σ (fuel + extra) t u = true.
Proof.
  unfold upper_subtyping_accept. destruct (upper_normalize fuel t) eqn:left; [|discriminate].
  destruct (upper_normalize fuel u) eqn:right; [|discriminate]. intro accepted.
  rw (upper_normalize_more _ _ _ extra left) (upper_normalize_more _ _ _ extra right). exact accepted.
Qed.
Corollary upper_subtyping_accept_typing {cf : checker_flags} {Σ Γ t A B s fuel} :
  upper_typing Σ Γ t A -> upper_typing Σ Γ B (tSort s) ->
  upper_subtyping_accept Σ fuel A B = true -> upper_typing Σ Γ t B.
Proof.
  intros typed sorted accepted. eapply ut_subsume; [exact typed|exact sorted|].
  exact (upper_subtyping_accept_sound _ _ _ _ accepted).
Qed.
