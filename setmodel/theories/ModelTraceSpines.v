(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelTraceJudgments.

(** Curried function evaluation in the trace model. Telescope membership
    is explicit: it is not reverse-inferred from membership of an empty
    trace in a product. No nonpropositional sort-tag premise is needed. *)
Module ModelTraceSpines (Import Z : IZFU).
Include ModelTraceJudgments.ModelTraceJudgments Z.
Import L.
Set Default Goal Selector "!".

Fixpoint pi_lam_sem (g : genv) (v : valuation) (n : nat)
    (body : (nat -> ZFSet) -> ZFSet) (T : term) (ρ : nat -> ZFSet) : ZFSet :=
  match n, T with
  | 0, _ => body ρ
  | S n, tProd _ _ _ A B =>
      trace_lam (interp g v ρ A) (fun a => pi_lam_sem g v n body B (scons a ρ))
  | S _, _ => ∅
  end.

Fixpoint tele_in (g : genv) (v : valuation) (T : term) (ρ : nat -> ZFSet)
    (xs : list ZFSet) {struct xs} : SProp :=
  match xs, T with
  | [], _ => TrueS
  | x :: xs, tProd _ _ _ A B =>
      x ∈ interp g v ρ A ∧ tele_in g v B (scons x ρ) xs
  | _ :: _, _ => FalseS
  end.

Fixpoint args_env (g : genv) (v : valuation) (γ : nat -> ZFSet)
    (l : list app_annot) (ρ : nat -> ZFSet) : nat -> ZFSet :=
  match l with
  | [] => ρ
  | a :: l => args_env g v γ l (scons (interp g v γ a.(aa_arg)) ρ)
  end.

Lemma spine_pi_lam g v γ w l : forall H T ρ body,
  tele_in g w T ρ (map (fun a => interp g v γ a.(aa_arg)) l) ->
  interp g v γ H ≡ pi_lam_sem g w #|l| body T ρ ->
  interp g v γ (mkApps H l) ≡ body (args_env g v γ l ρ).
Proof.
  induction l as [|a l IH]; intros H T ρ body; cbn.
  - intros _ same. exact same.
  - destruct T; try solve [intros impossible; destruct impossible].
    intros [member rest] same.
    apply (IH (mkApp a H) T2 (scons (interp g v γ a.(aa_arg)) ρ) body rest).
    cbn [mkApp interp].
    refine (trans (fequal (fun F => trace_app F _) same) _).
    exact (trace_beta _ _ _ member).
Qed.

(** The actual leading product declarations, in outermost-first order.
    Unlike [tsat]'s defaulting operations this checks that all requested
    arguments really have a product binder. *)
Fixpoint product_prefix n (T : term) : option context :=
  match n, T with
  | 0, _ => Some []
  | S n, tProd na sA _ A B =>
      option_map (cons (vass na sA A)) (product_prefix n B)
  | S _, _ => None
  end.

Lemma tele_in_from_tsat g v xs : forall T Δ ρ,
  product_prefix #|xs| T = Some Δ -> tsat g v Δ ρ xs -> tele_in g v T ρ xs.
Proof.
  induction xs as [|x xs IH]; intros T Δ ρ prefix members.
  - exact ttS.
  - destruct T; try discriminate prefix.
    cbn in prefix. destruct (product_prefix #|xs| T2) as [tail|] eqn:found;
      [ | discriminate prefix].
    injection prefix as <-. destruct members as [member rest]. split.
    + exact member.
    + exact (IH T2 tail (scons x ρ) found rest).
Qed.

(** The semantic context-instance certificates are the same ones passed
    by the soundness induction's typed argument premises. No product
    membership inversion or normalization/injectivity axiom is used. *)
Lemma spine_from_context_instance Σ g Γ l T Δ H body :
  product_prefix #|l| T = Some Δ ->
  ctx_inst (fun E t A => Box (holds Σ g E t A)) Γ (map aa_arg l) Δ ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  interp g v γ H ≡ pi_lam_sem g v #|l| body T γ ->
  interp g v γ (mkApps H l) ≡ body (args_env g v γ l γ).
Proof.
  intros prefix arguments v γ hv hγ same. apply (spine_pi_lam g v γ v l H T γ body).
  - eapply tele_in_from_tsat.
    + now rewrite map_length.
    + pose proof (ctx_inst_sem Σ g Γ (map aa_arg l) Δ arguments v γ hv hγ) as members.
      rewrite map_map in members. exact members.
  - exact same.
Qed.

(** Two binders may both have a propositional result annotation. The
    semantic spine still evaluates, including when the proof trace is
    empty. Its argument evidence is not reconstructed from that trace. *)
Lemma two_propositional_binders g v γ w H na nb sA sB A B T ρ body x y :
  let l := [mk_app_annot na sA Sort.sProp A B x;
            mk_app_annot nb sB Sort.sProp B T y] in
  let schema := tProd na sA Sort.sProp A (tProd nb sB Sort.sProp B T) in
  tele_in g w schema ρ (map (fun a => interp g v γ a.(aa_arg)) l) ->
  interp g v γ H ≡ pi_lam_sem g w 2 body schema ρ ->
  interp g v γ (mkApps H l) ≡ body (args_env g v γ l ρ).
Proof. intros l schema. exact (spine_pi_lam g v γ w l H schema ρ body). Qed.

End ModelTraceSpines.
