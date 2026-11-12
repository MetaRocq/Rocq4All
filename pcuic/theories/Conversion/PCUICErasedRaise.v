(* Distributed under the terms of the MIT license. *)
(** The raise of the arguments of a movable telescope, read on the erasure. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable PCUICProductChains PCUICIndMovable.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICErasedMovableTest PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedBeta PCUICUnivSubst PCUICLiftSubst.
From Stdlib Require Import Lia.

Set Default Goal Selector "!".

(** The argument of an entry whose type is, under its lifts, a sort gains a
    lift; the argument of an entry whose type is, under its lifts, an arity
    over an earlier entry gains an arity lift at the raised domain; the
    other arguments are kept.  The declared type is read through
    [up_core]: on a typed telescope this is the classification the erased
    test makes (TO_REVIEW notes 152.5 and 153.2). *)
Definition raise_arg_e (u uJ : Instance.t) (sJ : list term) (ty a : term) : term :=
  match up_core ty with
  | tSort l => tUp (subst_instance_sort u l) (subst_instance_sort uJ l) a
  | tProd na sA sB D C =>
    match up_core D, up_core C with
    | tRel _, tSort l =>
      tUpA (tProd na (subst_instance_sort uJ sA) (Sort.super (subst_instance_sort u l))
              (subst0 sJ D@[uJ]) (tSort (subst_instance_sort u l)))
        (subst_instance_sort uJ l) a
    | _, _ => a
    end
  | _ => a
  end.

Fixpoint raise_args_from_e (u uJ : Instance.t) (sJ : list term) (tel : context)
    (args : list term) : list term :=
  match tel, args with
  | d :: tel, a :: args =>
    let a' := raise_arg_e u uJ sJ d.(decl_type) a in
    a' :: raise_args_from_e u uJ (a' :: sJ) tel args
  | _, _ => []
  end.

Definition raise_args_e (u uJ : Instance.t) (tel : context) (args : list term) : list term :=
  raise_args_from_e u uJ [] tel args.

Lemma raise_arg_e_up_shape u uJ sJ ty a : up_shape a (raise_arg_e u uJ sJ ty a).
Proof.
  unfold raise_arg_e. destruct (up_core ty); try constructor.
  match goal with |- context [match up_core ?D with _ => _ end] => destruct (up_core D) end;
    try constructor.
  match goal with |- context [match up_core ?C with _ => _ end] => destruct (up_core C) end;
    constructor.
Qed.

Lemma raise_args_from_e_up_shape u uJ sJ tel args :
  #|args| = #|tel| -> All2 up_shape args (raise_args_from_e u uJ sJ tel args).
Proof.
  revert sJ args. induction tel as [|d tel ih]; intros sJ [|a args] hlen; cbn in hlen |- *;
    try discriminate; constructor.
  - apply raise_arg_e_up_shape.
  - apply ih. lia.
Qed.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section ErasedRaise.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

(** ** Along the lifts of a declared type, at an instance and a substitution *)

Lemma along_typed ty : forall Γ s k u S,
  Σ ;;; Γ |- subst s k ty@[u] : tSort S ->
  ∑ S0, Σ ;;; Γ |- subst s k (up_core ty)@[u] : tSort S0.
Proof.
  induction ty; intros Γ0 s0 k0 u0 S0 h; try (exists S0; exact h).
  cbn in h |- *. destruct (inversion_tUp h) as [hA _]. exact (IHty _ _ _ _ _ hA).
Qed.

Lemma along_lower ty : forall Γ s k u S t,
  Σ ;;; Γ |- subst s k ty@[u] : tSort S ->
  Σ ;;; Γ |- t : subst s k ty@[u] -> Σ ;;; Γ |- t : subst s k (up_core ty)@[u].
Proof.
  induction ty; intros Γ0 s0 k0 u0 S0 t0 h ht; try exact ht.
  cbn in h, ht |- *. destruct (inversion_tUp h) as [hA [w l]].
  exact (IHty _ _ _ _ _ _ hA (type_Lower _ _ _ _ _ _ ht hA w l)).
Qed.

Lemma along_raise ty : forall Γ s k u S t,
  Σ ;;; Γ |- subst s k ty@[u] : tSort S ->
  Σ ;;; Γ |- t : subst s k (up_core ty)@[u] -> Σ ;;; Γ |- t : subst s k ty@[u].
Proof.
  induction ty; intros Γ0 s0 k0 u0 S0 t0 h ht; try exact ht.
  cbn in h, ht |- *. destruct (inversion_tUp h) as [hA [w l]].
  exact (type_Raise _ _ _ _ _ _ (IHty _ _ _ _ _ _ hA ht) hA w l).
Qed.

Lemma along_chain_to ty : forall Γ s k u S,
  Σ ;;; Γ |- subst s k ty@[u] : tSort S ->
  Chain Σ Γ (subst s k ty@[u]) (subst s k (up_core ty)@[u]).
Proof.
  induction ty; intros Γ0 s0 k0 u0 S0 h; try apply chain_nil.
  cbn in h |- *. destruct (inversion_tUp h) as [hA [w l]].
  exact (chain_lower hA w l (IHty _ _ _ _ _ hA)).
Qed.

Lemma along_chain_from ty : forall Γ s k u S,
  Σ ;;; Γ |- subst s k ty@[u] : tSort S ->
  Chain Σ Γ (subst s k (up_core ty)@[u]) (subst s k ty@[u]).
Proof.
  intros. apply chain_sym. eapply along_chain_to; eassumption.
Qed.

(** ** The shape of a declared type whose instance is a type *)

Section Shapes.
Context {Γ : context} {s : list term} {k : nat} {u : Instance.t} {S : sort} {ty : term}
        (h : Σ ;;; Γ |- subst s k ty@[u] : tSort S).

Lemma core_not_upA T0 s0 f : up_core ty = tUpA T0 s0 f -> False.
Proof.
  intro e. destruct (along_typed _ _ _ _ _ _ h) as [S0 h0].
  rewrite e in h0. cbn in h0. exact (upA_not_sorted wfΣ hNorm hInj h0).
Qed.

Ltac core_cases E :=
  try solve [exfalso; exact (up_core_not_up _ _ _ _ E)];
  try solve [exfalso; exact (core_not_upA _ _ _ E)].

Lemma shape_sort l : ea ty = tSort l -> up_core ty = tSort l.
Proof.
  intro e. rewrite -ea_up_core in e.
  destruct (up_core ty) eqn:E; cbn in e; try discriminate e; core_cases E. exact e.
Qed.

Lemma shape_rel j : ea ty = tRel j -> up_core ty = tRel j.
Proof.
  intro e. rewrite -ea_up_core in e.
  destruct (up_core ty) eqn:E; cbn in e; try discriminate e; core_cases E. exact e.
Qed.

Lemma shape_prod n a b j l : ea ty = tProd n a b (tRel j) (tSort l) ->
  ∑ na sA sB D C, (up_core ty = tProd na sA sB D C) × (ea D = tRel j) × (ea C = tSort l).
Proof.
  intro e. rewrite -ea_up_core in e.
  destruct (up_core ty) eqn:E; cbn in e; try discriminate e; core_cases E.
  pose proof (f_equal (fun t => match t with tProd _ _ _ D _ => D | _ => t end) e) as eD.
  pose proof (f_equal (fun t => match t with tProd _ _ _ _ C => C | _ => t end) e) as eC.
  cbn in eD, eC. do 5 eexists. split; [reflexivity|split; assumption].
Qed.

Lemma shape_atom : Er.first_order 0 (ea ty) = true ->
  forall s' k' u', subst s' k' (up_core ty)@[u'] = up_core ty.
Proof.
  rewrite -ea_up_core.
  destruct (up_core ty) eqn:E; cbn; try discriminate; core_cases E.
  all: match goal with |- context [map ea ?l] => destruct l end; cbn; try discriminate.
  all: intros hc s' k' u'; f_equal; apply closedu_subst_instance_instance; exact hc.
Qed.

End Shapes.

(** ** The telescope invariant *)

Lemma wf_tel_head Γ d (R : context) :
  wf_local Σ (Γ ,,, List.rev (d :: R)) -> wf_local Σ (Γ ,, d ,,, List.rev R).
Proof.
  cbn [List.rev]. unfold app_context, snoc. rewrite -app_assoc. exact (fun x => x).
Qed.

Lemma wf_tel_sorted Γ na sd T (R : context) :
  wf_local Σ (Γ ,, vass na sd T ,,, List.rev R) -> ∑ S0, Σ ;;; Γ |- T : tSort S0.
Proof.
  intro h. apply All_local_env_app_inv in h as [h _].
  apply All_local_env_tip in h as [_ h].
  destruct h as [_ [s0 [h _]]]. exists s0. exact h.
Qed.

Lemma wf_tel_step Γ na sd T (R : context) y :
  wf_local Σ (Γ ,, vass na sd T ,,, List.rev R) -> Σ ;;; Γ |- y : T ->
  wf_local Σ (Γ ,,, List.rev (subst_telescope [y] 0 R)).
Proof.
  intros h hy. rewrite rev_subst_telescope.
  refine (substitution_wf_local (Γ' := [vass na sd T]) _ h).
  constructor; [constructor|]. rewrite subst_empty. exact hy.
Qed.

End ErasedRaise.
End AbstractPositivity.
