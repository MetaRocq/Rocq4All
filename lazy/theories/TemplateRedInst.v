(* Distributed under the terms of the MIT license. *)
(** * TemplateRedInst.v — [red1t] reflects through universe instantiation
      (WP-U7f2c part (1), LAZY_URP_NOFUEL.md §2.7 (iii))

    Every [red1t] step of an instantiated term [s@[u]] (in an instantiated
    context) is the instance of a [red1t] step of [s]: the reduction is
    universe-blind, its rules only CARRY instances ([rt_delta] substitutes
    the constant's instance into its body, the case contexts substitute the
    match's [puinst]), never compare or look one up.  Hence accessibility
    transports from [s] to [s@[u]] for ANY [u] ([acc_red1t_si]); with
    [Normalization.acc_red1t] at a declaration's own universe context this
    gives the accessibility of every instance of a declared term, consistent
    or not.

    The proof is an induction on the step with [s] generalised.  The head
    rules use the commutation of [subst_instance] with [lift], [subst],
    [mkApps] and with itself ([si_two], from the universe lemmas of
    [PCUICUnivSubstitutionConv]), and the commutation of every [tred_]
    auxiliary with it ([unfold_si], [fix_context_si], [context_values_si],
    [branch_context_si], [predicate_context_si]) or its invariance
    ([fix_relevance_si], [isConstruct_app_si]). *)

From Stdlib Require Import List Arith Lia Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
From MetaRocq.Lazy Require Import TemplateRed TemplateRedNb LazyAstLemmas.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The instance of a (Template) context. *)
Definition si_ctx (u : Instance.t) (Γ : E.context) : E.context := B.map_context (subst_instance u) Γ.

Local Abbreviation si u := (@subst_instance term _ u).

Lemma si_length u Γ : #|si_ctx u Γ| = #|Γ|.
Proof. apply length_map. Qed.

Lemma si_ctx_app u Δ Γ : si_ctx u (Δ ++ Γ) = si_ctx u Δ ++ si_ctx u Γ.
Proof. apply map_app. Qed.

(** ** Commutations on terms *)

Lemma si_mkApps u f args : (mkApps f args)@[u] = mkApps f@[u] (map (si u) args).
Proof. destruct args; [reflexivity|]. destruct f; cbn; try reflexivity. now rewrite map_app. Qed.

Lemma si_isApp u t : isApp t@[u] = isApp t.
Proof. destruct t; reflexivity. Qed.

Lemma si_lift u : forall t n k, (lift n k t)@[u] = lift n k t@[u].
Proof.
  induction t using ast_ind; intros n0 k0; cbn; fold (si u) in *.
  all: try solve [f_equal; auto].
  - f_equal. rewrite !map_map. apply map_ext_Forall. fmp. auto.
  - f_equal; auto. rewrite !map_map. apply map_ext_Forall. fmp. auto.
  - destruct p as [pu ps pc pr pi]; unfold map_predicate; cbn in *. f_equal; [f_equal| |].
    + rewrite !map_map. apply map_ext_Forall. fmp. auto.
    + auto.
    + destruct pi as [l|]; cbn; [|reflexivity]. specialize (H0 _ eq_refl).
      f_equal. rewrite !map_map. apply map_ext_Forall. fmp. auto.
    + auto.
    + rewrite !map_map. apply map_ext_Forall. fmp. destruct x; unfold map_branch; cbn in *. f_equal; auto.
  - f_equal. rewrite !map_map, length_map. apply map_ext_Forall. fmp. destruct x, Hx; unfold map_def; cbn in *. f_equal; auto.
  - f_equal. rewrite !map_map, length_map. apply map_ext_Forall. fmp. destruct x, Hx; unfold map_def; cbn in *. f_equal; auto.
  - f_equal; auto. rewrite !map_map. apply map_ext_Forall. fmp. auto.
Qed.

Lemma si_subst u : forall t s k, (subst s k t)@[u] = subst (map (si u) s) k t@[u].
Proof.
  induction t using ast_ind; intros s0 k0; cbn; fold (si u) in *.
  all: try solve [f_equal; auto].
  - destruct (Nat.leb k0 n); [|reflexivity]. rewrite nth_error_map.
    destruct (nth_error s0 (n - k0)); cbn; [apply si_lift|now rewrite length_map].
  - f_equal. rewrite !map_map. apply map_ext_Forall. fmp. auto.
  - rewrite si_mkApps, IHt. f_equal. rewrite !map_map. apply map_ext_Forall. fmp. auto.
  - destruct p as [pu ps pc pr pi]; unfold map_predicate; cbn in *. f_equal; [f_equal| |].
    + rewrite !map_map. apply map_ext_Forall. fmp. auto.
    + auto.
    + destruct pi as [l|]; cbn; [|reflexivity]. specialize (H0 _ eq_refl).
      f_equal. rewrite !map_map. apply map_ext_Forall. fmp. auto.
    + auto.
    + rewrite !map_map. apply map_ext_Forall. fmp. destruct x; unfold map_branch; cbn in *. f_equal; auto.
  - f_equal. rewrite !map_map, length_map. apply map_ext_Forall. fmp. destruct x, Hx; unfold map_def; cbn in *. f_equal; auto.
  - f_equal. rewrite !map_map, length_map. apply map_ext_Forall. fmp. destruct x, Hx; unfold map_def; cbn in *. f_equal; auto.
  - f_equal; auto. rewrite !map_map. apply map_ext_Forall. fmp. auto.
Qed.

Lemma si_subst0 u s t : (subst0 s t)@[u] = subst0 (map (si u) s) t@[u].
Proof. apply si_subst. Qed.

(** Instantiating twice is instantiating with the composite instance; the
    universe half is [PCUICUnivSubstitutionConv]'s. *)
Lemma si_two u u0 : forall t, t@[u0]@[u] = t@[u0@[u]].
Proof.
  induction t using ast_ind; cbn; fold (si u) (si u0) (si (u0@[u])) in *.
  all: try solve [f_equal; auto].
  all: try solve [f_equal; apply PCUICUnivSubstitutionConv.subst_instance_two_instance].
  all: try solve [f_equal; apply PCUICUnivSubstitutionConv.subst_instance_univ_two].
  - f_equal. rewrite !map_map. apply map_ext_Forall. fmp. auto.
  - f_equal; auto. rewrite !map_map. apply map_ext_Forall. fmp. auto.
  - destruct p as [pu ps pc pr pi]; unfold map_predicate; cbn in *. f_equal; [f_equal| |].
    all: try solve [apply PCUICUnivSubstitutionConv.subst_instance_two_instance | auto].
    all: try (rewrite !map_map; apply map_ext_Forall; fmp; solve [auto]).
    all: try (rewrite !map_map; apply map_ext_Forall; fmp; destruct x; unfold map_branch; cbn in *; f_equal; solve [auto]).
    destruct pi as [l|]; cbn; [|reflexivity]. specialize (H0 _ eq_refl).
    f_equal. rewrite !map_map. apply map_ext_Forall. fmp. auto.
  - f_equal. rewrite !map_map. apply map_ext_Forall. fmp. destruct x, Hx; unfold map_def; cbn in *. f_equal; auto.
  - f_equal. rewrite !map_map. apply map_ext_Forall. fmp. destruct x, Hx; unfold map_def; cbn in *. f_equal; auto.
  - f_equal; auto.
    + apply PCUICUnivSubstitutionConv.subst_instance_univ0_two.
    + rewrite !map_map. apply map_ext_Forall. fmp. auto.
Qed.

Lemma si_map_two u u0 (l : list term) : map (si u) (map (si u0) l) = map (si u0@[u]) l.
Proof. rewrite map_map. apply map_ext. intros; apply si_two. Qed.

Lemma si_ctx_two u u0 Γ : si_ctx u (B.map_context (si u0) Γ) = B.map_context (si u0@[u]) Γ.
Proof.
  unfold si_ctx, B.map_context. rewrite map_map. apply map_ext.
  intros [na [b|] ty]; unfold B.map_decl; cbn; now rewrite !si_two.
Qed.

(** ** The [tred_] auxiliaries *)

(** Fixpoints. *)

Lemma recursive_subst_si u b ds :
  tred_recursive_subst b (map (map_def (si u) (si u)) ds) = map (si u) (tred_recursive_subst b ds).
Proof.
  unfold tred_recursive_subst. rewrite length_map. induction #|ds| as [|n IH]; [reflexivity|].
  cbn. rewrite IH. destruct b; reflexivity.
Qed.

Lemma unfold_si u b ds idx :
  tred_unfold b (map (map_def (si u) (si u)) ds) idx =
  option_map (fun nf => (fst nf, (snd nf)@[u])) (tred_unfold b ds idx).
Proof.
  unfold tred_unfold. rewrite nth_error_map. destruct (nth_error ds idx) as [d|]; [|reflexivity]. cbn.
  rewrite recursive_subst_si, si_subst0. reflexivity.
Qed.

(** As [LazyFrontRaw.tele_si] (restated: that file is far downstream). *)
Lemma telescope_binder_si k u t : tred_telescope_binder k t@[u] = tred_telescope_binder k t.
Proof.
  revert k. induction t; intros k; cbn; try reflexivity; fold (si u) in *.
  all: try (destruct k; [reflexivity|apply IHt2]).
  all: apply IHt3.
Qed.

Lemma fix_relevance_si u ds idx :
  tred_fix_relevance (map (map_def (si u) (si u)) ds) idx = tred_fix_relevance ds idx.
Proof.
  unfold tred_fix_relevance. rewrite nth_error_map. destruct (nth_error ds idx) as [d|]; [|reflexivity]. cbn.
  now rewrite telescope_binder_si.
Qed.

Lemma fix_context_si u ds :
  tred_fix_context (map (map_def (si u) (si u)) ds) = si_ctx u (tred_fix_context ds).
Proof.
  unfold tred_fix_context, si_ctx, B.map_context. rewrite map_rev. f_equal.
  rewrite mapi_map, map_mapi. apply mapi_ext. intros k d. unfold B.map_decl. cbn. now rewrite si_lift.
Qed.

Lemma isConstruct_app_si u t : tred_isConstruct_app t@[u] = tred_isConstruct_app t.
Proof. destruct t; try reflexivity. cbn. destruct t; reflexivity. Qed.

(** Contexts. *)

Lemma context_values_outer_si u ctx : forall values args,
  tred_context_values_outer (si_ctx u ctx) (map (si u) values) (map (si u) args) =
  option_map (fun va => (map (si u) (fst va), map (si u) (snd va))) (tred_context_values_outer ctx values args).
Proof.
  induction ctx as [|[na [b|] ty] ctx IH]; intros values args; cbn; [reflexivity| |].
  - rewrite <- si_subst0. change (si u (subst0 values b) :: map (si u) values) with (map (si u) (subst0 values b :: values)).
    apply IH.
  - destruct args as [|a args]; cbn; [reflexivity|]. change (si u a :: map (si u) values) with (map (si u) (a :: values)).
    apply IH.
Qed.

Lemma context_values_si u ctx args :
  tred_context_values (si_ctx u ctx) (map (si u) args) = option_map (map (si u)) (tred_context_values ctx args).
Proof.
  unfold tred_context_values. replace (List.rev (si_ctx u ctx)) with (si_ctx u (List.rev ctx)) by apply map_rev.
  change (@nil term) with (map (si u) []) at 1. rewrite context_values_outer_si.
  destruct (tred_context_values_outer (List.rev ctx) [] args) as [[vs [|r rest]]|]; reflexivity.
Qed.

Lemma subst_context_si u subs k ctx :
  tred_subst_context (map (si u) subs) k (si_ctx u ctx) = si_ctx u (tred_subst_context subs k ctx).
Proof.
  induction ctx as [|[na [b|] ty] ctx IH]; cbn; [reflexivity| |];
    unfold si_ctx, B.map_context in *; rewrite IH, length_map; unfold B.map_decl; cbn; now rewrite ?si_subst.
Qed.

Lemma context_names_si u names ctx :
  tred_context_names names (si_ctx u ctx) = option_map (si_ctx u) (tred_context_names names ctx).
Proof.
  revert ctx. induction names as [|nm names IH]; intros [|d ctx]; cbn; try reflexivity.
  change (map (B.map_decl (si u)) ctx) with (si_ctx u ctx). rewrite IH.
  destruct (tred_context_names names ctx); reflexivity.
Qed.

Lemma context_arguments_si u ctx k : tred_context_arguments (si_ctx u ctx) k = tred_context_arguments ctx k.
Proof.
  revert k. induction ctx as [|[na [b|] ty] ctx IH]; intros k; cbn; [reflexivity| |]; now rewrite IH.
Qed.

Lemma context_arguments_map_si u ctx k : map (si u) (tred_context_arguments ctx k) = tred_context_arguments ctx k.
Proof.
  revert k. induction ctx as [|[na [b|] ty] ctx IH]; intros k; cbn; [reflexivity| |]; rewrite ?map_app; now rewrite IH.
Qed.

Lemma parameter_values_si u md inst params :
  tred_parameter_values md inst@[u] (map (si u) params) = option_map (map (si u)) (tred_parameter_values md inst params).
Proof. unfold tred_parameter_values. rewrite <- si_ctx_two. apply context_values_si. Qed.

Lemma branch_context_si u ind md cd inst params names :
  tred_branch_context ind md cd inst@[u] (map (si u) params) names =
  option_map (si_ctx u) (tred_branch_context ind md cd inst params names).
Proof.
  unfold tred_branch_context. rewrite parameter_values_si.
  destruct (tred_parameter_values md inst params) as [values|]; cbn; [|reflexivity].
  rewrite <- si_ctx_two, subst_context_si. apply context_names_si.
Qed.

Lemma predicate_context_si u ci md id (p : predicate term) :
  tred_predicate_context ci md id (map_predicate (subst_instance u) (si u) (si u) p) =
  option_map (si_ctx u) (tred_predicate_context ci md id p).
Proof.
  unfold tred_predicate_context. cbn. rewrite parameter_values_si.
  destruct (tred_parameter_values md (puinst p) (pparams p)) as [values|]; cbn; [|reflexivity].
  destruct (pcontext p) as [|self names]; [reflexivity|].
  rewrite <- si_ctx_two, subst_context_si, context_names_si.
  destruct (tred_context_names names _) as [ind|]; cbn; [|reflexivity].
  rewrite si_length, context_arguments_si. f_equal. unfold si_ctx, B.map_context. cbn. f_equal.
  unfold B.map_decl. cbn. f_equal. rewrite si_mkApps, map_app, context_arguments_map_si, !map_map.
  unfold E.vass. do 3 f_equal. apply map_ext. intros; symmetry; apply si_lift.
Qed.

(** ** Shape inversions *)

Lemma map_split_inv {A B} (f : A -> B) : forall l pre x post, pre ++ x :: post = map f l ->
  { pre0 & { x0 & { post0 & (l = pre0 ++ x0 :: post0) * (pre = map f pre0) * (x = f x0) * (post = map f post0) } } }.
Proof.
  induction l as [|y l IH]; intros pre x post E; [destruct pre; discriminate|].
  destruct pre as [|z pre]; cbn in E; injection E as E1 E2.
  - subst. exists [], y, l. repeat split.
  - destruct (IH _ _ _ E2) as (pre0 & x0 & post0 & [[[-> ->] ->] ->]). subst.
    exists (y :: pre0), x0, post0. repeat split.
Qed.

Lemma si_mkApps_inv u t h args : mkApps h args = t@[u] -> isApp h = false ->
  { h0 & { args0 & (t = mkApps h0 args0) * (h = h0@[u]) * (args = map (si u) args0) } }.
Proof.
  intros E Hh. destruct args as [|a args].
  - exists t, []. repeat split. exact E.
  - rewrite mkApps_tApp_normal in E by (assumption || discriminate).
    destruct t; cbn in E; try discriminate E. injection E as E1 E2.
    exists t, args0. repeat split; [|exact E1|exact E2].
    symmetry. apply mkApps_tApp_normal.
    + rewrite <- (si_isApp u). change (subst_instance_constr u t) with t@[u] in E1. now rewrite <- E1.
    + destruct args0; discriminate.
Qed.

Lemma nth_error_map_inv {A B} (f : A -> B) l n y : nth_error (map f l) n = Some y -> { x & (nth_error l n = Some x) * (y = f x) }.
Proof.
  rewrite nth_error_map. destruct (nth_error l n) as [x|]; cbn; intros E; [|discriminate]. injection E as <-. now exists x.
Qed.

Lemma option_map_inv {A B} (f : A -> B) o y : option_map f o = Some y -> { x & (o = Some x) * (y = f x) }.
Proof. destruct o as [x|]; cbn; intros E; [|discriminate]. injection E as <-. now exists x. Qed.

Lemma skipn_map_si {A B} (f : A -> B) n l : skipn n (map f l) = map f (skipn n l).
Proof. revert l. induction n; intros [|a l]; cbn; auto. Qed.

(** Peel one constructor of an instantiated term: [H : C .. = s@[u]] with [s] a
    variable becomes [s = C' ..] with the components instantiated. *)
Ltac si_peel :=
  repeat match goal with
  | H : ?x = @subst_instance term _ ?u ?s |- _ =>
      is_var s; tryif is_var x then fail else
      lazymatch x with
      | mkApps _ _ => fail
      | _ => destruct s; cbn in H; try discriminate H; fold (si u) in H; injection H; clear H; intros; subst
      end
  | H : ?x = subst_instance_constr ?u ?s |- _ =>
      is_var s; tryif is_var x then fail else
      lazymatch x with
      | mkApps _ _ => fail
      | _ => destruct s; cbn in H; try discriminate H; fold (si u) in H; injection H; clear H; intros; subst
      end
  | H : _ :: _ = map _ ?l |- _ => is_var l; destruct l; cbn in H; try discriminate H; injection H; clear H; intros; subst
  end.

(** ** The reflection *)

Section Inv.
Context (decls : E.global_declarations) (u : Instance.t).

(** Split an instantiated list position [l1 ++ a :: l2]. *)
Ltac si_split :=
  match goal with H : _ ++ _ :: _ = map _ _ |- _ =>
    destruct (map_split_inv _ _ _ _ _ H) as (?pre & ?x & ?post & [[[?El -> ] ->] ->]); clear H;
    try (is_var_eq El; subst) end
with is_var_eq E := match type of E with ?a = _ => is_var a end.

(** Close a congruence: the reduct is the IH's, the equation by computation. *)
Ltac si_close rule := eexists; split; [|eapply rule; eassumption]; cbn; fold (si u); rewrite ?map_app; reflexivity.

Lemma red1t_si_inv_gen Γ' s' r' (h : red1t decls Γ' s' r') :
  forall Γ s, Γ' = si_ctx u Γ -> s' = s@[u] -> { r & (r' = r@[u]) * red1t decls Γ s r }.
Proof.
  induction h; intros Γ0 s0 EΓ Es; subst Γ; si_peel.
  (* beta *)
  - exists (mkApps (subst0 [t] s0_2) args0). split; [now rewrite si_mkApps, si_subst0|]. apply rt_beta.
  (* zeta *)
  - exists (subst0 [s0_1] s0_3). split; [now rewrite si_subst0|]. apply rt_zeta.
  (* rel *)
  - destruct (nth_error_map_inv _ _ _ _ e) as [d0 [Hd ->]]. cbn in e0.
    destruct (option_map_inv _ _ _ e0) as [b0 [Hb ->]].
    exists (lift (S n) 0 b0). split; [symmetry; apply si_lift|]. eapply rt_rel; eassumption.
  (* delta *)
  - exists (subst_instance u1 body). split; [symmetry; apply si_two|]. eapply rt_delta; eassumption.
  (* iota *)
  - destruct (si_mkApps_inv u _ _ _ H0 eq_refl) as (h0 & args1 & [[-> Eh] ->]).
    si_peel.
    destruct (nth_error_map_inv _ _ _ _ e2) as [br0 [Hbr ->]].
    pose proof (eq_trans (eq_sym (branch_context_si u (ci_ind ci0) md cd (puinst type_info) (pparams type_info)
      (bcontext br0))) e3) as E3.
    destruct (option_map_inv _ _ _ E3) as [F0 [HF ->]].
    rewrite skipn_map_si, context_values_si in e4. destruct (option_map_inv _ _ _ e4) as [V0 [HV ->]].
    exists (subst0 V0 (bbody br0)). split; [now rewrite si_subst0|].
    eapply rt_iota; try eassumption. now rewrite length_map in l.
  (* fix *)
  - pose proof (eq_trans (eq_sym (unfold_si u false mfix0 idx0)) e) as E.
    destruct (option_map_inv _ _ _ E) as [[n0 f0] [Hu Hnf]]. cbn in Hnf. injection Hnf as -> ->.
    destruct (nth_error_map_inv _ _ _ _ e0) as [a0 [Ha ->]].
    rewrite isConstruct_app_si in e1. rewrite fix_relevance_si in e2.
    exists (mkApps f0 args0). split; [symmetry; apply si_mkApps|]. eapply rt_fix; eassumption.
  (* cofix under a projection *)
  - match goal with H : mkApps (tCoFix _ _) _ = _ |- _ =>
      destruct (si_mkApps_inv u _ _ _ H eq_refl) as (h0 & args1 & [[-> Eh] ->]); clear H end.
    si_peel.
    match goal with E : tred_unfold true _ _ = _ |- _ =>
      pose proof (eq_trans (eq_sym (unfold_si u true _ _)) E) as E' end.
    destruct (option_map_inv _ _ _ E') as [[n0 f0] [Hu Hnf]]. cbn in Hnf. injection Hnf as -> ->.
    exists (tProj proj (mkApps f0 args1)). split; [cbn; fold (si u); now rewrite si_mkApps|]. eapply rt_cofix_proj; eassumption.
  (* proj *)
  - match goal with H : mkApps (tConstruct _ _ _) _ = _ |- _ =>
      destruct (si_mkApps_inv u _ _ _ H eq_refl) as (h0 & args1 & [[-> Eh] ->]); clear H end.
    si_peel.
    destruct (nth_error_map_inv _ _ _ _ e) as [a0 [Ha ->]].
    exists a0. split; [reflexivity|]. eapply rt_proj; eassumption.
  (* prod, lambda, let *)
  - destruct (IHh Γ0 s0_1 eq_refl eq_refl) as [r [-> hr]]. si_close rt_prod_l.
  - destruct (IHh (E.vass na0 s0_1 :: Γ0) s0_2 eq_refl eq_refl) as [r [-> hr]]. si_close rt_prod_r.
  - destruct (IHh Γ0 s0_1 eq_refl eq_refl) as [r [-> hr]]. si_close rt_lam_l.
  - destruct (IHh (E.vass na0 s0_1 :: Γ0) s0_2 eq_refl eq_refl) as [r [-> hr]]. si_close rt_lam_r.
  - destruct (IHh Γ0 s0_1 eq_refl eq_refl) as [r [-> hr]]. si_close rt_let_d.
  - destruct (IHh Γ0 s0_2 eq_refl eq_refl) as [r [-> hr]]. si_close rt_let_ty.
  - destruct (IHh (E.vdef na0 s0_1 s0_2 :: Γ0) s0_3 eq_refl eq_refl) as [r [-> hr]]. si_close rt_let_b.
  (* application *)
  - destruct (IHh Γ0 s0 eq_refl eq_refl) as [r [-> hr]].
    exists (mkApps r args0). split; [symmetry; apply si_mkApps|]. now apply rt_app_l.
  - si_split. destruct (IHh Γ0 x eq_refl eq_refl) as [r [-> hr]]. si_close rt_app_r.
  (* case: parameters, indices, return type, scrutinee, branches *)
  - cbn in e. symmetry in e. si_split. destruct (IHh Γ0 x eq_refl eq_refl) as [r [-> hr]].
    eexists; split; [|eapply rt_case_par; eassumption].
    cbn; unfold tred_set_pparams, map_predicate; cbn; fold (si u). now rewrite map_app.
  - cbn in e. destruct (option_map_inv _ _ _ e) as [L0 [HL EL]]. si_split.
    destruct (IHh Γ0 x eq_refl eq_refl) as [r [-> hr]].
    eexists; split; [|eapply rt_case_ind; [|eassumption]; eassumption].
    cbn; unfold tred_set_pinvert, map_predicate; cbn; fold (si u). now rewrite map_app.
  - pose proof (eq_trans (eq_sym (predicate_context_si u ci0 md id type_info)) e0) as E0.
    destruct (option_map_inv _ _ _ E0) as [D0 [HD ->]].
    destruct (IHh (D0 ++ Γ0) (preturn type_info) (eq_sym (si_ctx_app u D0 Γ0)) eq_refl) as [r [-> hr]].
    eexists; split; [|eapply rt_case_ret; eassumption].
    destruct type_info; reflexivity.
  - destruct (IHh Γ0 s0 eq_refl eq_refl) as [r [-> hr]]. si_close rt_case_scr.
  - si_split. rewrite length_map in e0.
    pose proof (eq_trans (eq_sym (branch_context_si u (ci_ind ci0) md cd (puinst type_info) (pparams type_info)
      (bcontext x))) e1) as E1.
    destruct (option_map_inv _ _ _ E1) as [D0 [HD ->]].
    destruct (IHh (D0 ++ Γ0) (bbody x) (eq_sym (si_ctx_app u D0 Γ0)) eq_refl) as [r [-> hr]].
    exists (tCase ci0 type_info s0 (pre ++ {| bcontext := bcontext x; bbody := r |} :: post)).
    split; [cbn; fold (si u); now rewrite map_app|]. eapply rt_case_br; eassumption.
  (* projection *)
  - destruct (IHh Γ0 s0 eq_refl eq_refl) as [r [-> hr]]. si_close rt_proj_c.
  (* fix and cofix: types and bodies *)
  - si_split. destruct (IHh Γ0 (dtype x) eq_refl eq_refl) as [r [-> hr]]. si_close rt_fix_ty.
  - si_split.
    assert (EC : tred_fix_context (map (map_def (si u) (si u)) pre ++ map_def (si u) (si u) x :: map (map_def (si u) (si u)) post)
        ++ si_ctx u Γ0 = si_ctx u (tred_fix_context (pre ++ x :: post) ++ Γ0))
      by (rewrite si_ctx_app, <- fix_context_si, map_app; reflexivity).
    destruct (IHh _ (dbody x) EC eq_refl) as [r [-> hr]]. si_close rt_fix_body.
  - si_split. destruct (IHh Γ0 (dtype x) eq_refl eq_refl) as [r [-> hr]]. si_close rt_cofix_ty.
  - si_split.
    assert (EC : tred_fix_context (map (map_def (si u) (si u)) pre ++ map_def (si u) (si u) x :: map (map_def (si u) (si u)) post)
        ++ si_ctx u Γ0 = si_ctx u (tred_fix_context (pre ++ x :: post) ++ Γ0))
      by (rewrite si_ctx_app, <- fix_context_si, map_app; reflexivity).
    destruct (IHh _ (dbody x) EC eq_refl) as [r [-> hr]]. si_close rt_cofix_body.
Qed.

Theorem red1t_subst_instance_inv Γ s r' :
  red1t decls (si_ctx u Γ) s@[u] r' -> { r & (r' = r@[u]) * red1t decls Γ s r }.
Proof. intros h. exact (red1t_si_inv_gen _ _ _ h Γ s eq_refl eq_refl). Qed.

(** The same inversion for the non-block fragment [TemplateRedNb.red1t_cnb]
    (W3-HALT H3a; no cofix-under-projection rule, no fixpoint block
    congruence), for the guard-free halting route at an instance. *)
Lemma red1t_cnb_si_inv_gen Γ' s' r' (h : red1t_cnb decls Γ' s' r') :
  forall Γ s, Γ' = si_ctx u Γ -> s' = s@[u] -> { r & (r' = r@[u]) * red1t_cnb decls Γ s r }.
Proof.
  induction h; intros Γ0 s0 EΓ Es; subst Γ; si_peel.
  (* beta *)
  - exists (mkApps (subst0 [t] s0_2) args0). split; [now rewrite si_mkApps, si_subst0|]. apply rtn_beta.
  (* zeta *)
  - exists (subst0 [s0_1] s0_3). split; [now rewrite si_subst0|]. apply rtn_zeta.
  (* rel *)
  - destruct (nth_error_map_inv _ _ _ _ e) as [d0 [Hd ->]]. cbn in e0.
    destruct (option_map_inv _ _ _ e0) as [b0 [Hb ->]].
    match goal with |- context [lift (S ?n) 0 _] => exists (lift (S n) 0 b0) end.
    split; [symmetry; apply si_lift|]. eapply rtn_rel; eassumption.
  (* delta *)
  - exists (subst_instance u1 body). split; [symmetry; apply si_two|]. eapply rtn_delta; eassumption.
  (* iota *)
  - destruct (si_mkApps_inv u _ _ _ H0 eq_refl) as (h0 & args1 & [[-> Eh] ->]).
    si_peel.
    destruct (nth_error_map_inv _ _ _ _ e2) as [br0 [Hbr ->]].
    pose proof (eq_trans (eq_sym (branch_context_si u (ci_ind ci0) md cd (puinst type_info) (pparams type_info)
      (bcontext br0))) e3) as E3.
    destruct (option_map_inv _ _ _ E3) as [F0 [HF ->]].
    rewrite skipn_map_si, context_values_si in e4. destruct (option_map_inv _ _ _ e4) as [V0 [HV ->]].
    exists (subst0 V0 (bbody br0)). split; [now rewrite si_subst0|].
    eapply rtn_iota; try eassumption. now rewrite length_map in l.
  (* fix *)
  - pose proof (eq_trans (eq_sym (unfold_si u false mfix0 idx0)) e) as E.
    destruct (option_map_inv _ _ _ E) as [[n0 f0] [Hu Hnf]]. cbn in Hnf. injection Hnf as -> ->.
    destruct (nth_error_map_inv _ _ _ _ e0) as [a0 [Ha ->]].
    rewrite isConstruct_app_si in e1. rewrite fix_relevance_si in e2.
    exists (mkApps f0 args0). split; [symmetry; apply si_mkApps|]. eapply rtn_fix; eassumption.
  (* proj *)
  - match goal with H : mkApps (tConstruct _ _ _) _ = _ |- _ =>
      destruct (si_mkApps_inv u _ _ _ H eq_refl) as (h0 & args1 & [[-> Eh] ->]); clear H end.
    si_peel.
    destruct (nth_error_map_inv _ _ _ _ e) as [a0 [Ha ->]].
    exists a0. split; [reflexivity|]. eapply rtn_proj; eassumption.
  (* prod, lambda, let *)
  - destruct (IHh Γ0 s0_1 eq_refl eq_refl) as [r [-> hr]]. si_close rtn_prod_l.
  - destruct (IHh (E.vass na0 s0_1 :: Γ0) s0_2 eq_refl eq_refl) as [r [-> hr]]. si_close rtn_prod_r.
  - destruct (IHh Γ0 s0_1 eq_refl eq_refl) as [r [-> hr]]. si_close rtn_lam_l.
  - destruct (IHh (E.vass na0 s0_1 :: Γ0) s0_2 eq_refl eq_refl) as [r [-> hr]]. si_close rtn_lam_r.
  - destruct (IHh Γ0 s0_1 eq_refl eq_refl) as [r [-> hr]]. si_close rtn_let_d.
  - destruct (IHh Γ0 s0_2 eq_refl eq_refl) as [r [-> hr]]. si_close rtn_let_ty.
  - destruct (IHh (E.vdef na0 s0_1 s0_2 :: Γ0) s0_3 eq_refl eq_refl) as [r [-> hr]]. si_close rtn_let_b.
  (* application *)
  - destruct (IHh Γ0 s0 eq_refl eq_refl) as [r [-> hr]].
    exists (mkApps r args0). split; [symmetry; apply si_mkApps|]. now apply rtn_app_l.
  - si_split. destruct (IHh Γ0 x eq_refl eq_refl) as [r [-> hr]]. si_close rtn_app_r.
  (* case: parameters, indices, return type, scrutinee, branches *)
  - cbn in e. symmetry in e. si_split. destruct (IHh Γ0 x eq_refl eq_refl) as [r [-> hr]].
    eexists; split; [|eapply rtn_case_par; eassumption].
    cbn; unfold tred_set_pparams, map_predicate; cbn; fold (si u). now rewrite map_app.
  - cbn in e. destruct (option_map_inv _ _ _ e) as [L0 [HL EL]]. si_split.
    destruct (IHh Γ0 x eq_refl eq_refl) as [r [-> hr]].
    eexists; split; [|eapply rtn_case_ind; [|eassumption]; eassumption].
    cbn; unfold tred_set_pinvert, map_predicate; cbn; fold (si u). now rewrite map_app.
  - pose proof (eq_trans (eq_sym (predicate_context_si u ci0 md id type_info)) e0) as E0.
    destruct (option_map_inv _ _ _ E0) as [D0 [HD ->]].
    destruct (IHh (D0 ++ Γ0) (preturn type_info) (eq_sym (si_ctx_app u D0 Γ0)) eq_refl) as [r [-> hr]].
    eexists; split; [|eapply rtn_case_ret; eassumption].
    destruct type_info; reflexivity.
  - destruct (IHh Γ0 s0 eq_refl eq_refl) as [r [-> hr]]. si_close rtn_case_scr.
  - si_split. rewrite length_map in e0.
    pose proof (eq_trans (eq_sym (branch_context_si u (ci_ind ci0) md cd (puinst type_info) (pparams type_info)
      (bcontext x))) e1) as E1.
    destruct (option_map_inv _ _ _ E1) as [D0 [HD ->]].
    destruct (IHh (D0 ++ Γ0) (bbody x) (eq_sym (si_ctx_app u D0 Γ0)) eq_refl) as [r [-> hr]].
    exists (tCase ci0 type_info s0 (pre ++ {| bcontext := bcontext x; bbody := r |} :: post)).
    split; [cbn; fold (si u); now rewrite map_app|]. eapply rtn_case_br; eassumption.
  (* projection *)
  - destruct (IHh Γ0 s0 eq_refl eq_refl) as [r [-> hr]]. si_close rtn_proj_c.
Qed.

Theorem red1t_cnb_subst_instance_inv Γ s r' :
  red1t_cnb decls (si_ctx u Γ) s@[u] r' -> { r & (r' = r@[u]) * red1t_cnb decls Γ s r }.
Proof. intros h. exact (red1t_cnb_si_inv_gen _ _ _ h Γ s eq_refl eq_refl). Qed.

(** Accessibility transports to every instance. *)
Corollary acc_red1t_si Γ s :
  Acc (fun a b => ∥ red1t decls Γ b a ∥) s ->
  Acc (fun a b => ∥ red1t decls (si_ctx u Γ) b a ∥) s@[u].
Proof.
  induction 1 as [s _ IH]. constructor. intros r' [h].
  destruct (red1t_subst_instance_inv Γ s r' h) as [r [-> hr]].
  exact (IH r (sq hr)).
Qed.

End Inv.
