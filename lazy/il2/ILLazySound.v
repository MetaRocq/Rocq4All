(** * ILLazySound.v — soundness of the tree evaluator (R7c, DESIGN §20 C50; ARCH-A)

    Every value [ILLazyMachine.eval] returns (other than [Tbot]) is well
    formed ([ILLazyInv.ktwf]) and decodes to an [R]-reduct of the decoded
    input configuration: [mkIApps (dsubst es 0 t) as_] for every decoding
    [es] of the environment and [as_] of the arguments.  One induction on
    the depth fuel over the whole mutual block; the thunk invariant of a
    thunk built at fuel [S n] comes from the induction hypothesis at [n];
    forcing an input thunk uses its thunk invariant only.  The global
    table built by [tlink] is well formed ([ktlink_ok]): a δ slot's thunk
    invariant is [kwhnf_sound] at the prefix table plus the δ step [Iatom
    g ~> glob g = strip (gcode g)].

    ARCH-A: [R] is abstract (a preorder with the congruences the rows use,
    containing the machine's [cred F] steps: [HR_F]) and contains the
    kernel steps: T1 without indices ([KR_sing0]), T1 through the guard
    hook ([KR_guard]), T2's node by the whnf hook ([KR_whnf]) and T2's head
    step ([KR_quot]) — the abstract oracle of [lazy/gates/ARCH-PLAN.md] §1,
    the hook specifications as section hypotheses.

    Packet M (one machine): with [R := ired (mr_rd mr) glob Ft], [gr :=
    gr_none] and [hk := hk_none] every kernel hypothesis is vacuous: §15
    states the theorems at that instance ([eval_sound], [apply_sound],
    [force_val_sound], [whnf_sound], [tlink_ok]: the statements before
    ARCH-A, the machine at [gr_none]/[hk_none]); the general theorems keep
    their [k] names ([keval_sound] …, [ktlink_ok]). *)

From Stdlib Require Import List Arith PArith Lia Relations.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode ILLazyInv.
From IL2 Require ILStepCalc.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Local Arguments Thunk.force : simpl never.
Local Arguments Thunk.delay : simpl never.
Local Arguments Thunk.pure : simpl never.

(** ** 1. Lists and spines *)

Definition lastn {A} (k : nat) (l : list A) : list A := skipn (length l - k) l.

Definition spine_args (t : il) : list il := snd (spine t).

Lemma spine_acc_snd : forall t acc, snd (spine_acc t acc) = snd (spine_acc t []) ++ acc.
Proof.
  induction t; intros acc; cbn; try reflexivity.
  rewrite (IHt1 (t2 :: acc)), (IHt1 [t2]). rewrite <- app_assoc. reflexivity.
Qed.

Lemma spine_acc_fst : forall t acc, fst (spine_acc t acc) = app_head t.
Proof. induction t; intros acc; cbn; auto. Qed.

Lemma spine_args_app : forall f a, spine_args (Iapp f a) = spine_args f ++ [a].
Proof. intros. unfold spine_args, spine. cbn. apply spine_acc_snd. Qed.

Lemma spine_len_args : forall t, spine_len t = length (spine_args t).
Proof.
  induction t; try reflexivity. rewrite spine_args_app, length_app. cbn. rewrite IHt1. lia.
Qed.

Lemma spine_decomp : forall t, t = mkIApps (app_head t) (spine_args t).
Proof.
  intros t. pose proof (spine_acc_mkIApps t []) as H. unfold spine_args, spine.
  rewrite <- (spine_acc_fst t []). destruct (spine_acc t []) as [h args]. cbn. rewrite H. reflexivity.
Qed.

Lemma app_head_not_app : forall t f a, app_head t <> Iapp f a.
Proof. induction t; cbn; try discriminate. auto. Qed.

Lemma spine_args_closed : forall k t, iclosed k t = true -> forallb (iclosed k) (spine_args t) = true.
Proof.
  intros k t; induction t; intros H; try reflexivity.
  rewrite spine_args_app, forallb_app. cbn in H |- *. apply andb_prop in H as [H1 H2].
  rewrite IHt1, H2 by exact H1. reflexivity.
Qed.

Lemma spine_args_fixok : forall t, ifix_ok t = true -> forallb ifix_ok (spine_args t) = true.
Proof.
  intros t; induction t; intros H; try reflexivity.
  rewrite spine_args_app, forallb_app. cbn in H |- *. apply andb_prop in H as [H1 H2].
  rewrite IHt1, H2 by exact H1. reflexivity.
Qed.

Lemma forallb_firstn {A} (f : A -> bool) : forall n l, forallb f l = true -> forallb f (firstn n l) = true.
Proof.
  intros n l H. rewrite <- (firstn_skipn n l) in H. rewrite forallb_app in H. apply andb_prop in H. tauto.
Qed.

Lemma forallb_skipn {A} (f : A -> bool) : forall n l, forallb f l = true -> forallb f (skipn n l) = true.
Proof.
  intros n l H. rewrite <- (firstn_skipn n l) in H. rewrite forallb_app in H. apply andb_prop in H. tauto.
Qed.

Lemma tpars_closed_spec : forall t k, tpars_closed t k = true ->
  forallb (iclosed 0) (firstn (spine_len t - k) (spine_args t)) = true.
Proof.
  induction t; intros k H; try (destruct k; reflexivity).
  rewrite spine_args_app. cbn [spine_len]. destruct k as [|k]; cbn [tpars_closed] in H.
  - apply andb_prop in H as [Ha Hf]. rewrite Nat.sub_0_r, spine_len_args.
    rewrite firstn_all2 by (rewrite length_app; cbn; lia). rewrite forallb_app. cbn. rewrite Ha.
    specialize (IHt1 0 Hf). rewrite Nat.sub_0_r, spine_len_args, firstn_all in IHt1. rewrite IHt1. reflexivity.
  - specialize (IHt1 k H). cbn [Nat.sub]. rewrite firstn_app.
    replace (spine_len t1 - k - length (spine_args t1)) with 0 by (rewrite spine_len_args; lia).
    rewrite app_nil_r. exact IHt1.
Qed.

Lemma Forall_rev {A} (P : A -> Prop) : forall l, Forall P l -> Forall P (List.rev l).
Proof. intros l H. apply Forall_forall. intros x Hx. apply in_rev in Hx. rewrite Forall_forall in H. auto. Qed.

Lemma Forall_firstn' {A} (P : A -> Prop) : forall n l, Forall P l -> Forall P (firstn n l).
Proof. intros n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. tauto. Qed.

Lemma Forall_skipn' {A} (P : A -> Prop) : forall n l, Forall P l -> Forall P (skipn n l).
Proof. intros n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. tauto. Qed.

Lemma Forall_nth_error {A} (P : A -> Prop) : forall l i x, Forall P l -> nth_error l i = Some x -> P x.
Proof. intros l i x H E. rewrite Forall_forall in H. apply H. eapply nth_error_In; eauto. Qed.

Lemma Forall_inth {A} (P : A -> Prop) : forall l i x, Forall P l -> inth i l = Some x -> P x.
Proof.
  intros l i x H; revert i; induction H; intros [|i] E; cbn in E; try discriminate.
  - injection E as <-. auto.
  - eauto.
Qed.

Lemma tdecs_split : forall n vs ts, tdecs vs ts -> tdecs (firstn n vs) (firstn n ts) /\ tdecs (skipn n vs) (skipn n ts).
Proof.
  intros n vs ts H. revert n. induction H as [|v vs t ts Hv Hvs IH]; intros [|n]; cbn.
  - split; constructor.
  - split; constructor.
  - split; [constructor|constructor; assumption].
  - destruct (IH n); split; [constructor|]; assumption.
Qed.

Lemma Forall2_tdecs : forall vs ts, tdecs vs ts -> Forall2 tdec vs ts.
Proof. apply tdecs_Forall2. Qed.

Lemma tdecs_rev_app : forall vs1 vs2 ts1 ts2, tdecs vs1 ts1 -> tdecs vs2 ts2 -> tdecs (rev_append vs1 vs2) (rev_append ts1 ts2).
Proof. intros. rewrite !rev_append_rev. apply tdecs_app; [apply tdecs_rev|]; assumption. Qed.

(** ** 2. Calculus facts *)

Section Calc.
Variables (rd : readings) (glob : gidx -> il) (F : flags).
Local Notation R := (ired rd glob F).

Lemma ired_args : forall f l l', Forall2 R l l' -> R (mkIApps f l) (mkIApps f l').
Proof.
  intros f l l' H. revert f. induction H as [|x x' l l' Hx Hl IH]; intros f; cbn; [apply ired_refl|].
  eapply ired_trans; [|apply IH]. apply ired_mkIApps_head. apply ired_app_r. exact Hx.
Qed.

Lemma Forall2_R_refl : forall l, Forall2 R l l.
Proof. induction l; constructor; auto. apply ired_refl. Qed.

Lemma dsubst_cons : forall es x b, forallb (iclosed 0) es = true ->
  isubst [x] 0 (dsubst es 1 b) = dsubst (x :: es) 0 b.
Proof. intros es x b Hes. unfold dsubst. apply (isubst_compose0 _ [x] es Hes). Qed.

Lemma beta1 : forall es na A b ta trest, f_beta F = true -> forallb (iclosed 0) es = true ->
  iclosed 0 ta = true -> iclosed (length es) (Ilam na A b) = true ->
  ired_nb rd glob F (mkIApps (dsubst es 0 (Ilam na A b)) (ta :: trest)) (mkIApps (dsubst (ta :: es) 0 b) trest).
Proof.
  intros es na A b ta trest Hb Hes Hta Hc. cbn [mkIApps]. apply ired_nb_mkIApps_head. apply ired_nb_step.
  rewrite ILStepCalc.dsubst_lam. rewrite <- dsubst_cons by exact Hes. apply crn_head.
  - apply ih_beta. exact Hb.
  - cbn [iclosed]. rewrite Hta, Bool.andb_true_r.
    apply (dsubst_closed es 0 (Ilam na A b)); [exact Hes|]. rewrite Nat.add_0_r. exact Hc.
Qed.

Lemma zeta1 : forall es na d A b, f_zeta F = true -> forallb (iclosed 0) es = true ->
  iclosed 0 d = true -> iclosed (length es) A = true -> iclosed (S (length es)) b = true ->
  ired_nb rd glob F (Ilet na d (dsubst es 0 A) (dsubst es 1 b)) (dsubst (d :: es) 0 b).
Proof.
  intros es na d A b Hz Hes Hd HA Hb. apply ired_nb_step. rewrite <- dsubst_cons by exact Hes. apply crn_head.
  - apply ih_zeta. exact Hz.
  - cbn [iclosed]. rewrite Hd. rewrite (dsubst_closed es 0 A Hes) by (rewrite Nat.add_0_r; exact HA).
    rewrite (dsubst_closed es 1 b Hes) by (rewrite Nat.add_1_r; exact Hb). reflexivity.
Qed.

End Calc.

(** ** 3. Facts about the evaluator that need no induction *)

Section Basic.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (gr : grules) (hk : hooks)
  (R : il -> il -> Prop).
Hypothesis R_refl : forall t, R t t.
Local Notation twf := (ktwf F dA Ft mr R).

Lemma apply_nil : forall n G v, apply F mr gr hk n G v [] = v.
Proof. intros; apply M.apply_nil. Qed.

Lemma apply_bot : forall n G args, apply F mr gr hk n G Tbot args = Tbot.
Proof. intros [|n] G [|a args]; autorewrite with machine0 machineS; reflexivity. Qed.

Lemma force_val_ok : forall v, twf v -> force_val v <> Tbot ->
  twf (force_val v) /\ is_thunk (force_val v) = false /\
  forall T, tdec v T -> exists u, tdec (force_val v) u /\ R T u.
Proof.
  intros v Hw Hne. destruct v as [| | |[[og p] e] th| | | |]; cbn [force_val] in *;
    try (split; [exact Hw|split; [reflexivity|intros T HT; exists T; split; [exact HT|apply R_refl]]]).
  inversion Hw as [| | |? ? ? ? He Hog Hth| | |]; subst.
  destruct Hth as [Hb|(Hw' & Hnt & Hd)]; [contradiction|]. auto.
Qed.

Lemma is_thunk_false : forall v, is_thunk v = false -> forall og th, v <> Tthunk og th.
Proof. intros v H og th ->. discriminate. Qed.

Lemma mkthunk_shape : forall n G p e, exists th, mkthunk F mr gr hk n G p e = Tthunk (None, p, e) th.
Proof. intros [|n] G p e; autorewrite with machine0 machineS; eexists; reflexivity. Qed.

Lemma mkthunk_dec : forall n G p e es, tdecs e es -> iclosed (length e) p = true ->
  tdec (mkthunk F mr gr hk n G p e) (dsubst es 0 p).
Proof. intros n G p e es Hd Hc. destruct (mkthunk_shape n G p e) as [th ->]. constructor; assumption. Qed.

Lemma botthunks_dec : forall ps e es, tdecs e es -> forallb (iclosed (length e)) ps = true ->
  tdecs (botthunks ps e) (map (dsubst es 0) ps).
Proof.
  induction ps as [|p ps IH]; intros e es Hd Hc; cbn in *; [constructor|].
  apply andb_prop in Hc as [Hp Hc]. constructor; [constructor; assumption|auto].
Qed.

Lemma mkthunks_dec : forall n G ps e es, tdecs e es -> forallb (iclosed (length e)) ps = true ->
  tdecs (mkthunks F mr gr hk n G ps e) (map (dsubst es 0) ps).
Proof.
  induction n as [|n IH]; intros G ps e es Hd Hc; [rewrite mkthunks_0; apply botthunks_dec; auto|].
  destruct ps as [|p ps]; rewrite ?mkthunks_S_nil, ?mkthunks_S; cbn in *; [constructor|].
  apply andb_prop in Hc as [Hp Hc]. constructor; [apply mkthunk_dec; auto|auto].
Qed.

Lemma length_mkthunks : forall n G ps e, length (mkthunks F mr gr hk n G ps e) = length ps.
Proof.
  induction n as [|n IH]; intros G ps e.
  - rewrite mkthunks_0. induction ps; cbn; auto.
  - destruct ps; rewrite ?mkthunks_S_nil, ?mkthunks_S; cbn; auto.
Qed.

Lemma botthunk_twf : forall p e, Forall twf e -> iclosed (length e) p = true -> ifix_ok p = true ->
  twf (botthunk p e).
Proof.
  intros p e He Hc Hf. unfold botthunk. constructor; [exact He|split; assumption|].
  left. apply Thunk.force_pure.
Qed.

Lemma botthunks_twf : forall ps e, Forall twf e -> forallb (iclosed (length e)) ps = true ->
  forallb ifix_ok ps = true -> Forall twf (botthunks ps e).
Proof.
  induction ps as [|p ps IH]; intros e He Hc Hf; cbn in *; [constructor|].
  apply andb_prop in Hc as [Hp Hc]. apply andb_prop in Hf as [Hfp Hf].
  constructor; [apply botthunk_twf|]; auto.
Qed.

(** A branch context's let bodies: fixpoint indices in range. *)
Definition ctx_fixok (cx : list (aname * option il)) : bool :=
  forallb (fun d => match snd d with Some b => ifix_ok b | None => true end) cx.

(** [bind_ctx]'s shape, whatever the fuel: its length and its decoding. *)
Lemma bind_ctx_bot_dec : forall parv cx rf parts trf,
  tdecs parv parts -> tdecs rf trf -> length rf = iassum cx ->
  ictx_closed (length parv) (map snd cx) = true ->
  length (bind_ctx_bot parv cx rf) = length cx /\
  tdecs (bind_ctx_bot parv cx rf) (ictx_subst parts (map (option_map strip) (map snd cx)) trf).
Proof.
  intros parv cx; induction cx as [|[na [bd|]] cx IH]; intros rf parts trf Hp Hr Hl Hc; cbn in *.
  - split; [reflexivity|constructor].
  - apply andb_prop in Hc as [Hc Hb]. destruct (IH rf parts trf Hp Hr Hl Hc) as [E1 E2].
    split; [rewrite E1; reflexivity|]. constructor; [|exact E2].
    unfold botthunk. fold (dsubst (ictx_subst parts (map (option_map strip) (map snd cx)) trf ++ List.rev parts) 0 bd).
    constructor.
    + apply tdecs_app; [exact E2|apply tdecs_rev; exact Hp].
    + rewrite length_app, length_rev, E1. rewrite ?length_map in Hb. exact Hb.
  - destruct Hr as [|a rf ta trf Ha Hr]; cbn in Hl; [discriminate|].
    destruct (IH rf parts trf Hp Hr ltac:(lia) Hc) as [E1 E2].
    split; [cbn; rewrite E1; reflexivity|]. constructor; assumption.
Qed.

Lemma bind_ctx_dec : forall n G mask parv cx rf parts trf,
  tdecs parv parts -> tdecs rf trf -> length rf = iassum cx ->
  ictx_closed (length parv) (map snd cx) = true ->
  length (bind_ctx F mr gr hk n G mask parv cx rf) = length cx /\
  tdecs (bind_ctx F mr gr hk n G mask parv cx rf) (ictx_subst parts (map (option_map strip) (map snd cx)) trf).
Proof.
  induction n as [|n IHn]; intros G mask parv cx rf parts trf Hp Hr Hl Hc; [rewrite bind_ctx_0; apply bind_ctx_bot_dec; auto|].
  destruct cx as [|[na [bd|]] cx]; rewrite ?bind_ctx_S_nil, ?bind_ctx_S_let; cbn [map ictx_subst option_map snd length] in *.
  - split; [reflexivity|constructor].
  - apply andb_prop in Hc as [Hc Hb]. destruct (IHn G (tl mask) parv cx rf parts trf Hp Hr Hl Hc) as [E1 E2].
    split; [rewrite E1; reflexivity|]. constructor; [|exact E2].
    fold (dsubst (ictx_subst parts (map (option_map strip) (map snd cx)) trf ++ List.rev parts) 0 bd).
    destruct (hd false mask); [apply mkthunk_dec|unfold botthunk; constructor].
    all: try (apply tdecs_app; [exact E2|apply tdecs_rev; exact Hp]).
    all: rewrite length_app, length_rev, E1; rewrite ?length_map in Hb; exact Hb.
  - destruct Hr as [|a rf ta trf Ha Hr]; cbn in Hl; [discriminate|].
    destruct (IHn G (tl mask) parv cx rf parts trf Hp Hr ltac:(lia) Hc) as [E1 E2].
    rewrite bind_ctx_S_ass. split; [cbn; rewrite E1; reflexivity|]. constructor; assumption.
Qed.

Lemma bind_ctx_bot_twf : forall parv cx rf, Forall twf parv -> Forall twf rf -> length rf = iassum cx ->
  ictx_closed (length parv) (map snd cx) = true -> ctx_fixok cx = true ->
  Forall twf (bind_ctx_bot parv cx rf).
Proof.
  intros parv cx; induction cx as [|[na [bd|]] cx IH]; intros rf Hp Hr Hl Hc Hf; cbn in *; [constructor| |].
  - apply andb_prop in Hc as [Hc Hb]. apply andb_prop in Hf as [Hfb Hf].
    constructor; [|auto]. apply botthunk_twf; [apply Forall_app; split; [auto|apply Forall_rev; exact Hp]| |exact Hfb].
    rewrite length_app, length_rev.
    assert (E : length (bind_ctx_bot parv cx rf) = length cx).
    { clear -Hl. revert rf Hl. induction cx as [|[na' [b'|]] cx IH]; intros rf Hl; cbn in *; auto.
      destruct rf; cbn in *; [discriminate|]. rewrite IH; auto. }
    rewrite E. rewrite ?length_map in Hb. exact Hb.
  - destruct rf as [|a rf]; cbn in Hl; [discriminate|]. inversion Hr; subst. constructor; auto.
Qed.

End Basic.

Lemma length_bind_ctx_bot : forall parv cx rf, length rf = iassum cx -> length (bind_ctx_bot parv cx rf) = length cx.
Proof.
  intros parv cx; induction cx as [|[na [b|]] cx IH]; intros rf Hl; cbn in *; auto.
  destruct rf; cbn in *; [discriminate|]. rewrite IH; auto.
Qed.

Lemma length_bind_ctx : forall F mr gr hk n G mask parv cx rf, length rf = iassum cx ->
  length (bind_ctx F mr gr hk n G mask parv cx rf) = length cx.
Proof.
  intros F mr gr hk n; induction n as [|n IH]; intros G mask parv cx rf Hl; [rewrite bind_ctx_0; apply length_bind_ctx_bot; exact Hl|].
  destruct cx as [|[na [b|]] cx]; rewrite ?bind_ctx_S_nil, ?bind_ctx_S_let; cbn in *; auto.
  destruct rf; cbn in *; [discriminate|]. rewrite bind_ctx_S_ass; cbn. rewrite IH; auto.
Qed.

(** ** 3b. Unfolding the mutual block at [S n] *)

Section Unfold.
Variables (F : flags) (mr : mreadings) (gr : grules) (hk : hooks).
Variables (n : nat) (G : gtab).

(** Packet F: the clause lemmas ([evargs_S] … [eval_force_S],
    [case_fields]) are [ILLazyMachine.M]'s (the sealed machine), same
    names and statements. *)

Lemma grab_S_nonlam : forall fn t rho all skip, is_lam t = false ->
  grab F mr gr hk (S n) G fn t rho all skip = eval F mr gr hk n G t rho all.
Proof. intros fn [] rho all skip H; try discriminate; rewrite grab_S; reflexivity. Qed.

Lemma bind_nest_S_nonlam : forall fn t env rest all skip, is_lam t = false ->
  bind_nest F mr gr hk (S n) G fn t env rest all skip = eval F mr gr hk n G t env rest.
Proof. intros fn [] env rest all skip H; try discriminate; rewrite bind_nest_S; reflexivity. Qed.

End Unfold.

(** ** 4. The specifications of the mutual block, per fuel *)

Section Sound.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).
Variables (gr : grules) (hk : hooks).
(** WP-V6a (G-mix): every global thunk the machine builds is one at the
    thunks' flags [Ft]. *)
Hypothesis HFt_d : forall g, f_delta F g = true -> f_delta Ft g = true.

(** The reduction [R] the decodings are related by (ARCH-A: abstract; the
    instance is [ired] at the thunks' flags extended by the kernel steps
    of the instance's oracle relation): a preorder containing the
    machine's [cred F] steps, a congruence at the positions a row reduces
    in (the head of a spine, an argument, a scrutinee, a [let] body's
    definiens, a product's domain). *)
Variable R : il -> il -> Prop.
Hypothesis R_refl : forall t, R t t.
Hypothesis R_trans : forall t u v, R t u -> R u v -> R t v.
(** Review F1: the machine's own steps are non-block ([cred_nb]: no
    fixpoint block congruence), so [R] need only contain [ired_nb]. *)
Hypothesis HR_F : forall t u, ired_nb (mr_rd mr) glob F t u -> R t u.
Hypothesis R_mkIApps_head : forall f f' args, R f f' -> R (mkIApps f args) (mkIApps f' args).
Hypothesis R_app_r : forall f a a', R a a' -> R (Iapp f a) (Iapp f a').
Hypothesis R_case_scr : forall ci pars pr c c' brs, R c c' -> R (Icase ci pars pr c brs) (Icase ci pars pr c' brs).
Hypothesis R_let_d : forall na d d' A b, R d d' -> R (Ilet na d A b) (Ilet na d' A b).
Hypothesis R_prod_l : forall na A A' B, R A A' -> R (Iprod na A B) (Iprod na A' B).
Hypothesis R_proj : forall p c c', R c c' -> R (Iproj p c) (Iproj p c').

Local Notation twf := (ILLazyInv.ktwf F dA Ft mr R).
Local Notation twf_atom := (ILLazyInv.ktwf_atom F dA Ft mr R).
Local Notation gtab_ok := (ILLazyInv.kgtab_ok F dA Ft mr R).

(** The kernel steps and the hooks' specifications (the abstract oracle:
    [lazy/gates/ARCH-PLAN.md] §1).  T1 without indices: a singleton case
    reduces to its branch, at ANY closed scrutinee (the kernel's
    [Array.is_empty indices]: no conversion; the spec's guard is derived
    from typing at the instance, ARCH-K's [rk_guard_noidx]). *)
Hypothesis KR_sing0 : forall es ci pars pr tv brs b,
  sing_fires F gr ci brs = Some (0, b) -> forallb (iclosed 0) es = true ->
  switch_closed (length es) ci pars pr brs = true -> iclosed 0 tv = true ->
  R (switch_term es ci pars pr tv brs) (dsubst es 0 b).

(** T1 with indices: [hk_guard]'s [Some true] is the guard (Rocq's [!conv]
    succeeded) on the stuck switch it was asked about, for every decoding. *)
Hypothesis KR_guard : forall n G ci pars pr sc brs env k b,
  hk_guard hk n G ci pars pr sc brs env = Some true -> sing_fires F gr ci brs = Some (S k, b) ->
  gtab_ok G -> twf sc -> is_thunk sc = false -> Forall twf env -> switch_closed (length env) ci pars pr brs = true ->
  forall es tv, tdecs env es -> tdec sc tv -> R (switch_term es ci pars pr tv brs) (dsubst es 0 b).

(** T2's node: [hk_whnf] answers a well-formed reduct (Lean's [whnf]). *)
Hypothesis KR_whnf : forall n G v w, hk_whnf hk n G v = Some w -> gtab_ok G -> twf v ->
  twf w /\ forall T, tdec v T -> exists u, tdec w u /\ R T u.

(** T2's head step: the eliminator applied to its arguments up to a
    [Quot.mk] node with three arguments is the function (position 3)
    applied to the node's third argument (Lean's [quot_reduce_rec]). *)
Hypothesis KR_quot : forall q p mk ts M1 M2 M3 T3,
  quot_pos gr (TAid q) = Some p -> gr_quot gr mk = Some QRmk -> length ts = p -> nth_error ts 3 = Some T3 ->
  forallb (iclosed 0) ts = true -> iclosed 0 M1 = true -> iclosed 0 M2 = true -> iclosed 0 M3 = true ->
  R (mkIApps (Iatom q) (ts ++ [mkIApps (Iatom mk) [M1; M2; M3]])) (Iapp T3 M3).

Lemma R_mkIApps_arg : forall f l1 a a' l2, R a a' -> R (mkIApps f (l1 ++ a :: l2)) (mkIApps f (l1 ++ a' :: l2)).
Proof. intros f l1 a a' l2 H. rewrite !mkIApps_app. cbn [mkIApps]. apply R_mkIApps_head, R_app_r, H. Qed.

Lemma R_args : forall f l l', Forall2 R l l' -> R (mkIApps f l) (mkIApps f l').
Proof.
  intros f l l' H. revert f. induction H as [|x x' l l' Hx Hl IH]; intros f; cbn; [apply R_refl|].
  eapply R_trans; [|apply IH]. apply R_mkIApps_head. apply R_app_r. exact Hx.
Qed.

Lemma R_Forall2_refl : forall l, Forall2 R l l.
Proof. induction l; constructor; auto. Qed.

Lemma HR_Fs : forall t u, cred_nb (mr_rd mr) glob F t u -> R t u.
Proof. intros t u H. apply HR_F, ired_nb_step, H. Qed.

Local Notation pap_ok := (ILLazyInv.pap_ok F).

Definition eval_spec (n : nat) : Prop := forall G t env args,
  gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true -> eval F mr gr hk n G t env args <> Tbot ->
  twf (eval F mr gr hk n G t env args) /\
  forall es as_, tdecs env es -> tdecs args as_ ->
    exists u, tdec (eval F mr gr hk n G t env args) u /\ R (mkIApps (dsubst es 0 t) as_) u.

Definition apply_spec (n : nat) : Prop := forall G v args,
  gtab_ok G -> twf v -> Forall twf args -> apply F mr gr hk n G v args <> Tbot ->
  twf (apply F mr gr hk n G v args) /\
  forall T as_, tdec v T -> tdecs args as_ ->
    exists u, tdec (apply F mr gr hk n G v args) u /\ R (mkIApps T as_) u.

Definition evargs_spec (n : nat) : Prop := forall G l env vs,
  gtab_ok G -> Forall twf env ->
  forallb (iclosed (length env)) l = true -> forallb ifix_ok l = true -> evargs F mr gr hk n G l env = Some vs ->
  Forall twf vs /\
  forall es, tdecs env es -> exists ts, tdecs vs ts /\ Forall2 R (map (dsubst es 0) l) ts.

Definition evfields_spec (n : nat) : Prop := forall G t k env acc fs,
  gtab_ok G -> Forall twf env ->
  iclosed (length env) t = true -> ifix_ok t = true -> evfields F mr gr hk n G t k env acc = Some fs ->
  exists vs, fs = vs ++ acc /\ length vs = k /\ k <= spine_len t /\ Forall twf vs /\
    forall es, tdecs env es ->
      exists ts, tdecs vs ts /\ Forall2 R (lastn k (map (dsubst es 0) (spine_args t))) ts.

Definition mkthunk_spec (n : nat) : Prop := forall G p e,
  gtab_ok G -> Forall twf e -> iclosed (length e) p = true -> ifix_ok p = true ->
  twf (mkthunk F mr gr hk n G p e).

Definition mkthunks_spec (n : nat) : Prop := forall G ps e,
  gtab_ok G -> Forall twf e -> forallb (iclosed (length e)) ps = true -> forallb ifix_ok ps = true ->
  Forall twf (mkthunks F mr gr hk n G ps e).

Definition bind_ctx_spec (n : nat) : Prop := forall G mask parv cx rf,
  gtab_ok G -> Forall twf parv -> Forall twf rf -> length rf = iassum cx ->
  ictx_closed (length parv) (map snd cx) = true -> ctx_fixok cx = true ->
  Forall twf (bind_ctx F mr gr hk n G mask parv cx rf).

(** [grab]: the function register [fn] decodes to a term that reduces,
    applied to the arguments, to the λ-nest [t] in [rho] applied to them
    (a closure: the identity; a fixpoint component: the fix step). *)
Definition grab_spec (n : nat) : Prop := forall G fn t rho all skip,
  gtab_ok G -> twf fn -> Forall twf rho -> Forall twf all ->
  iclosed (length rho) t = true -> ifix_ok t = true ->
  (f_beta F = false -> is_lam t = true -> exists t' rho', fn = Tclos t' rho') ->
  (f_beta F = true -> length all < tnest_arity t -> pap_ok fn all skip) ->
  grab F mr gr hk n G fn t rho all skip <> Tbot ->
  twf (grab F mr gr hk n G fn t rho all skip) /\
  forall ES tf tall, tdecs rho ES -> tdec fn tf -> tdecs all tall ->
    R (mkIApps tf tall) (mkIApps (dsubst ES 0 t) tall) ->
    exists u, tdec (grab F mr gr hk n G fn t rho all skip) u /\ R (mkIApps tf tall) u.

Definition bind_nest_spec (n : nat) : Prop := forall G fn t env rest all skip,
  gtab_ok G -> f_beta F = true -> twf fn -> Forall twf env -> Forall twf rest -> Forall twf all ->
  iclosed (length env) t = true -> ifix_ok t = true ->
  (length rest < tnest_arity t -> pap_ok fn all skip) ->
  bind_nest F mr gr hk n G fn t env rest all skip <> Tbot ->
  twf (bind_nest F mr gr hk n G fn t env rest all skip) /\
  forall ES trest tf tall, tdecs env ES -> tdecs rest trest -> tdec fn tf -> tdecs all tall ->
    R (mkIApps tf tall) (mkIApps (dsubst ES 0 t) trest) ->
    exists u, tdec (bind_nest F mr gr hk n G fn t env rest all skip) u /\ R (mkIApps tf tall) u.

Definition enter_fix_spec (n : nat) : Prop := forall G mfix rho i all skip,
  gtab_ok G -> twf (Tfix mfix rho i) -> Forall twf all ->
  (skip = true -> f_fix F = true /\ f_beta F = true /\
     exists d, nth_error mfix i = Some d /\ fd_rel_ok d = true /\
       exists a, nth_error all (fd_rarg d) = Some a /\ tis_ctor a = true) ->
  enter_fix F mr gr hk n G (Tfix mfix rho i) mfix rho i all skip <> Tbot ->
  twf (enter_fix F mr gr hk n G (Tfix mfix rho i) mfix rho i all skip) /\
  forall tf tall, tdec (Tfix mfix rho i) tf -> tdecs all tall ->
    exists u, tdec (enter_fix F mr gr hk n G (Tfix mfix rho i) mfix rho i all skip) u /\ R (mkIApps tf tall) u.

Definition grabrec_spec (n : nat) : Prop := forall G mfix rho i d all,
  gtab_ok G -> twf (Tfix mfix rho i) -> Forall twf all -> nth_error mfix i = Some d ->
  (f_fix F = true -> fd_rel_ok d = true -> forall a, nth_error all (fd_rarg d) = Some a -> is_thunk a = false) ->
  grabrec F mr gr hk n G (Tfix mfix rho i) d (tfix_env_from mfix rho (length mfix)) all <> Tbot ->
  twf (grabrec F mr gr hk n G (Tfix mfix rho i) d (tfix_env_from mfix rho (length mfix)) all) /\
  forall tf tall, tdec (Tfix mfix rho i) tf -> tdecs all tall ->
    exists u, tdec (grabrec F mr gr hk n G (Tfix mfix rho i) d (tfix_env_from mfix rho (length mfix)) all) u /\
      R (mkIApps tf tall) u.

Definition all_spec (n : nat) : Prop :=
  eval_spec n /\ apply_spec n /\ evargs_spec n /\ evfields_spec n /\ mkthunk_spec n /\ mkthunks_spec n /\
  bind_ctx_spec n /\ grab_spec n /\ bind_nest_spec n /\ enter_fix_spec n /\ grabrec_spec n.

(** ** 5. Fuel [0] *)

Lemma all_spec_0 : all_spec 0.
Proof.
  unfold all_spec. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
  - intros G t env args _ _ _ _ _ H. exfalso. apply H. autorewrite with machine0. reflexivity.
  - intros G v args _ Hv _ H. destruct args as [|a args]; [|exfalso; apply H; autorewrite with machine0; reflexivity].
    rewrite apply_nil. split; [exact Hv|]. intros T as_ HT Has. inversion Has; subst.
    exists T. split; [exact HT|apply R_refl].
  - intros G l env vs _ _ _ _ E. destruct l; autorewrite with machine0 in E; [|discriminate]. injection E as <-.
    split; [constructor|]. intros es _. exists []. split; constructor.
  - intros G t k env acc fs _ _ _ _ E. destruct k; autorewrite with machine0 in E; [|discriminate]. injection E as <-.
    exists []. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [constructor|].
    intros es _. exists []. split; [constructor|]. unfold lastn. rewrite Nat.sub_0_r, skipn_all. constructor.
  - intros G p e _ He Hc Hf. autorewrite with machine0. apply botthunk_twf; assumption.
  - intros G ps e _ He Hc Hf. autorewrite with machine0. apply botthunks_twf; assumption.
  - intros G mask parv cx rf _ Hp Hr Hl Hc Hf. autorewrite with machine0. apply bind_ctx_bot_twf; assumption.
  - intros G fn t rho all skip _ _ _ _ _ _ _ _ H. exfalso. apply H. autorewrite with machine0. reflexivity.
  - intros G fn t env rest all skip _ _ _ _ _ _ _ _ _ H. exfalso. apply H. autorewrite with machine0. reflexivity.
  - intros G mfix rho i all skip _ _ _ _ H. exfalso. apply H. autorewrite with machine0. reflexivity.
  - intros G mfix rho i d all _ _ _ _ _ H. exfalso. apply H. autorewrite with machine0. reflexivity.
Qed.

(** ** 6. The rows that build thunks *)

Lemma is_bot_true : forall v, is_bot v = true -> v = Tbot.
Proof. intros [] H; try discriminate; reflexivity. Qed.

Lemma is_bot_false : forall v, is_bot v = false -> v <> Tbot.
Proof. intros [] H; try discriminate; intros E; discriminate E. Qed.

Lemma force_val_bot : forall v, force_val v <> Tbot -> v <> Tbot.
Proof. intros v H ->. apply H. reflexivity. Qed.

(** The thunk invariant of a suspension of [force_val (eval n G p e nil)]. *)
Lemma thunk_inv_eval : forall n G p e th, eval_spec n -> gtab_ok G -> Forall twf e ->
  iclosed (length e) p = true -> ifix_ok p = true ->
  Thunk.force th = force_val (eval F mr gr hk n G p e []) ->
  twf (Tthunk (None, p, e) th).
Proof.
  intros n G p e th IHe HG He Hc Hf Eth. constructor; [exact He|split; assumption|].
  rewrite Eth. destruct (is_bot (force_val (eval F mr gr hk n G p e []))) eqn:Eb; [left; apply is_bot_true; exact Eb|].
  right. apply is_bot_false in Eb. pose proof (force_val_bot _ Eb) as Hne.
  destruct (IHe G p e [] HG He (Forall_nil _) Hc Hf Hne) as [Hw Hd].
  destruct (force_val_ok F dA Ft mr R R_refl _ Hw Eb) as (Hw' & Hnt & Hfd).
  split; [exact Hw'|]. split; [exact Hnt|].
  intros T HT. inversion HT as [| | |p0 e0 th0 es Hes Hcl| | | |]; subst.
  destruct (Hd es [] Hes (tds_nil)) as (u & Hu & Hr). cbn [mkIApps] in Hr.
  destruct (Hfd u Hu) as (u' & Hu' & Hr'). exists u'. split; [exact Hu'|]. eapply R_trans; eauto.
Qed.

Lemma mkthunk_step : forall n, all_spec n -> mkthunk_spec (S n).
Proof.
  intros n (IHe & _) G p e HG He Hc Hf. rewrite mkthunk_S.
  eapply thunk_inv_eval; [exact IHe|exact HG|exact He|exact Hc|exact Hf|]. rewrite Thunk.force_delay. reflexivity.
Qed.

Lemma mkthunks_step : forall n, all_spec n -> mkthunks_spec (S n).
Proof.
  intros n IH G ps e HG He Hc Hf. pose proof (mkthunk_step n IH) as Hmk.
  destruct IH as (_ & _ & _ & _ & IHmk & IHmks & _).
  destruct ps as [|p ps]; rewrite ?mkthunks_S_nil, ?mkthunks_S; [constructor|].
  cbn in Hc, Hf. apply andb_prop in Hc as [Hp Hc]. apply andb_prop in Hf as [Hfp Hf].
  constructor; [apply IHmk|apply IHmks]; auto.
Qed.

Lemma bind_ctx_step : forall n, all_spec n -> bind_ctx_spec (S n).
Proof.
  intros n IH G mask parv cx rf HG Hp Hr Hl Hc Hf.
  destruct IH as (_ & _ & _ & _ & IHmk & _ & IHbc & _).
  destruct cx as [|[na [bd|]] cx]; rewrite ?bind_ctx_S_nil, ?bind_ctx_S_let; [constructor| |].
  - cbn in Hl, Hc, Hf. apply andb_prop in Hc as [Hc Hb]. apply andb_prop in Hf as [Hfb Hf].
    assert (Hs : Forall twf (bind_ctx F mr gr hk n G (tl mask) parv cx rf)) by (apply IHbc; auto).
    constructor; [|exact Hs]. destruct (hd false mask); [apply IHmk; auto|apply botthunk_twf; auto].
    all: try (apply Forall_app; split; [exact Hs|apply Forall_rev; exact Hp]).
    all: rewrite length_app, length_rev;
      rewrite length_bind_ctx by exact Hl; rewrite ?length_map in Hb; exact Hb.
  - destruct rf as [|a rf]; [rewrite bind_ctx_S_ass_nil; constructor|]. rewrite bind_ctx_S_ass. cbn in Hl, Hc, Hf. inversion Hr; subst.
    constructor; [assumption|apply IHbc; auto].
Qed.

(** ** 7. Argument and field runs *)

Lemma evargs_step : forall n, all_spec n -> evargs_spec (S n).
Proof.
  intros n (IHe & _ & IHa & _) G l env vs HG He Hc Hf E.
  destruct l as [|a l]; [rewrite evargs_nil in E|].
  - injection E as <-. split; [constructor|]. intros es _. exists []. split; constructor.
  - rewrite evargs_S in E. cbn in Hc, Hf. apply andb_prop in Hc as [Hca Hc]. apply andb_prop in Hf as [Hfa Hf].
    destruct (is_bot (eval F mr gr hk n G a env [])) eqn:Eb; [discriminate|].
    destruct (evargs F mr gr hk n G l env) as [vs'|] eqn:E'; [|discriminate]. injection E as <-.
    apply is_bot_false in Eb.
    destruct (IHe G a env [] HG He (Forall_nil _) Hca Hfa Eb) as [Hw Hd].
    destruct (IHa G l env vs' HG He Hc Hf E') as [Hws Hds].
    split; [constructor; assumption|].
    intros es Hes. destruct (Hd es [] Hes tds_nil) as (u & Hu & Hr). cbn [mkIApps] in Hr.
    destruct (Hds es Hes) as (ts & Hts & Hrs). exists (u :: ts). split; [constructor; assumption|].
    cbn. constructor; assumption.
Qed.

Lemma lastn_snoc : forall {A} k (l : list A) x, k <= length l -> lastn (S k) (l ++ [x]) = lastn k l ++ [x].
Proof.
  intros A k l x Hk. unfold lastn. rewrite length_app. cbn [length].
  replace (length l + 1 - S k) with (length l - k) by lia.
  rewrite skipn_app. replace (length l - k - length l) with 0 by lia. reflexivity.
Qed.

Lemma lastn_zero : forall {A} (l : list A), lastn 0 l = [].
Proof. intros. unfold lastn. rewrite Nat.sub_0_r. apply skipn_all. Qed.

Lemma evfields_step : forall n, all_spec n -> evfields_spec (S n).
Proof.
  intros n (IHe & _ & _ & IHf & _) G t k env acc fs HG He Hc Hfx E.
  destruct k as [|k]; [rewrite evfields_O in E|rewrite evfields_S in E].
  - injection E as <-. exists []. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    split; [constructor|]. intros es _. exists []. rewrite lastn_zero. split; constructor.
  - destruct t as [| | | | |f a| | | | | |]; try discriminate.
    cbn in Hc, Hfx. apply andb_prop in Hc as [Hcf Hca]. apply andb_prop in Hfx as [Hff Hfa].
    destruct (is_bot (eval F mr gr hk n G a env [])) eqn:Eb; [discriminate|]. apply is_bot_false in Eb.
    destruct (IHe G a env [] HG He (Forall_nil _) Hca Hfa Eb) as [Hw Hd].
    destruct (IHf G f k env _ fs HG He Hcf Hff E) as (vs & -> & Hl & Hk & Hws & Hds).
    exists (vs ++ [eval F mr gr hk n G a env []]). split; [rewrite <- app_assoc; reflexivity|].
    split; [rewrite length_app, Hl; cbn; lia|]. split; [cbn [spine_len]; lia|].
    split; [apply Forall_app; split; [exact Hws|constructor; [exact Hw|constructor]]|].
    intros es Hes. destruct (Hd es [] Hes tds_nil) as (u & Hu & Hr). cbn [mkIApps] in Hr.
    destruct (Hds es Hes) as (ts & Hts & Hrs). exists (ts ++ [u]). split.
    + apply tdecs_app; [exact Hts|constructor; [exact Hu|constructor]].
    + rewrite spine_args_app, map_app. cbn [map]. rewrite lastn_snoc.
      * apply Forall2_app; [exact Hrs|constructor; [exact Hr|constructor]].
      * rewrite length_map, <- spine_len_args. exact Hk.
Qed.

(** ** 8. [apply] *)

Lemma nth_split : forall {A} (l : list A) r x, nth_error l r = Some x -> l = firstn r l ++ x :: skipn (S r) l.
Proof.
  intros A l; induction l as [|y l IH]; intros [|r] x E; cbn in E |- *; try discriminate.
  - injection E as ->. reflexivity.
  - f_equal. apply IH. exact E.
Qed.

Lemma quot_pos_some : forall gr0 a p, quot_pos gr0 a = Some p -> exists q, a = TAid q /\ 3 < p.
Proof.
  intros gr0 a p H. destruct a; cbn in H; try discriminate.
  destruct (gr_quot gr0 g) as [[| |]|]; try discriminate; injection H as <-; eexists; split; [reflexivity|lia|reflexivity|lia].
Qed.

Lemma quot_mk_arg_some : forall gr0 w m3, quot_mk_arg gr0 w = Some m3 ->
  exists mk m1 m2, w = Taccu (TAid mk) [m1; m2; m3] /\ gr_quot gr0 mk = Some QRmk.
Proof.
  intros gr0 w m3 H. destruct w as [| | | | | |x l|]; cbn in H; try discriminate.
  destruct x; try discriminate. destruct l as [|x1 [|x2 [|x3 [|]]]]; try discriminate.
  destruct (gr_quot gr0 g) as [[| |]|] eqn:E; try discriminate. injection H as <-. eauto.
Qed.

Lemma apply_step : forall n, all_spec n -> apply_spec (S n).
Proof.
  intros n (_ & IHap & _ & _ & _ & IHmks & _ & IHg & _ & IHef & _) G v args HG Hv Hargs Hne.
  destruct args as [|a args].
  { rewrite apply_nil in *. split; [exact Hv|]. intros T as_ HT Has. inversion Has; subst.
    exists T. split; [exact HT|apply R_refl]. }
  rewrite apply_S in Hne |- *.
  destruct v as [t rho|f pargs skip|mfix rho i|[[og p] e] th|r np bt prho fs|na vA vB|a0 old|].
  - (* closure *)
    inversion Hv as [? ? Hrho Hc Hf Hl| | | | | |]; subst.
    destruct (IHg G (Tclos t rho) t rho (a :: args) false HG Hv Hrho Hargs Hc Hf) as [Hw Hd].
    + intros _ _. eauto.
    + intros Hb Hlt. cbn. auto.
    + exact Hne.
    + split; [exact Hw|]. intros T as_ HT Has. inversion HT as [? ? es Hes| | | | | | |]; subst.
      apply (Hd es _ as_ Hes HT Has). apply R_refl.
  - (* pap *)
    inversion Hv as [|? ? ? Hwf Hwp Hpo| | | | |]; subst.
    assert (Hall : Forall twf (pargs ++ a :: args)) by (apply Forall_app; auto).
    destruct f as [t rho|? ? ?|mfix rho i|? ?|? ? ? ? ?|? ? ?|? ?|]; try (cbn in Hpo; contradiction).
    + cbn in Hpo. destruct Hpo as (-> & Hb & Hlt).
      inversion Hwf as [? ? Hrho Hc Hf Hl| | | | | |]; subst.
      destruct (IHg G (Tclos t rho) t rho (pargs ++ a :: args) false HG Hwf Hrho Hall Hc Hf) as [Hw Hd].
      * intros Hb'. rewrite Hb in Hb'. discriminate.
      * intros _ Hlt'. cbn. auto.
      * exact Hne.
      * split; [exact Hw|]. intros T as_ HT Has. inversion HT as [|? ? ? tf ts Hf' Hts| | | | | |]; subst.
        rewrite <- mkIApps_app. inversion Hf' as [? ? es Hes| | | | | | |]; subst.
        apply (Hd es _ _ Hes Hf' (tdecs_app _ _ _ _ Hts Has)). apply R_refl.
    + destruct (IHef G mfix rho i (pargs ++ a :: args) skip HG Hwf Hall) as [Hw Hd].
      * intros ->. cbn in Hpo. destruct Hpo as (d & Ed & Hfx & Hrl & Hb & (a' & Ea & Hct) & _).
        split; [exact Hfx|]. split; [exact Hb|]. exists d. split; [exact Ed|]. split; [exact Hrl|].
        exists a'. split; [|exact Hct].
        rewrite nth_error_app1; [exact Ea|]. apply nth_error_Some. congruence.
      * exact Hne.
      * split; [exact Hw|]. intros T as_ HT Has. inversion HT as [|? ? ? tf ts Hf' Hts| | | | | |]; subst.
        rewrite <- mkIApps_app. apply Hd; [exact Hf'|apply tdecs_app; assumption].
  - (* fixpoint *)
    destruct (IHef G mfix rho i (a :: args) false HG Hv Hargs) as [Hw Hd]; [discriminate|exact Hne|].
    split; [exact Hw|]. intros T as_ HT Has. apply Hd; assumption.
  - (* thunk: its invariant *)
    inversion Hv as [| | |? ? ? ? He Hog Hth| | |]; subst.
    destruct Hth as [Hb|(Hw' & Hnt & Hfd)]; [rewrite Hb, apply_bot in Hne; contradiction|].
    destruct (IHap G _ _ HG Hw' Hargs Hne) as [Hw Hd].
    split; [exact Hw|]. intros T as_ HT Has. destruct (Hfd T HT) as (u & Hu & Hr).
    destruct (Hd u as_ Hu Has) as (u' & Hu' & Hr'). exists u'. split; [exact Hu'|].
    eapply R_trans; [apply R_mkIApps_head; exact Hr|exact Hr'].
  - (* block *)
    inversion Hv as [| | | |? ? ? ? ? Hp Hfs Hlp Hcp Hfp Hnp Hla| |]; subst.
    split.
    + constructor; [constructor|]. apply Forall_app. split; [apply IHmks; auto|]. apply Forall_app. auto.
    + intros T as_ HT Has. inversion HT as [| | | | |? ? ? ? ? es ts Hes Hcl Hts| |]; subst.
      rewrite <- mkIApps_app, <- app_assoc. eexists. split; [|apply R_refl].
      constructor; [constructor|]. apply tdecs_app; [apply mkthunks_dec; auto|apply tdecs_app; auto].
  - (* product *)
    split.
    + constructor; [|exact Hargs]. inversion Hv; subst. constructor. exact Hv.
    + intros T as_ HT Has. exists (mkIApps T as_). split; [|apply R_refl]. constructor; [constructor|]; assumption.
  - (* accumulator: T2, or the accumulator grows *)
    inversion Hv as [| | | | | |? ? Ha Hold]; subst.
    assert (Hall : Forall twf (old ++ a :: args)) by (apply Forall_app; auto).
    assert (Hstuck : twf (Taccu a0 (old ++ a :: args)) /\ forall T as_, tdec (Taccu a0 old) T -> tdecs (a :: args) as_ ->
              exists u, tdec (Taccu a0 (old ++ a :: args)) u /\ R (mkIApps T as_) u).
    { split; [constructor; [exact Ha|exact Hall]|].
      intros T as_ HT Has. inversion HT as [| | | | | | |? ? ta ts Hta Hts]; subst.
      exists (mkIApps ta (ts ++ as_)). split; [constructor; [exact Hta|apply tdecs_app; auto]|].
      rewrite mkIApps_app. apply R_refl. }
    destruct (quot_pos gr a0) as [p|] eqn:Eq; [|exact Hstuck].
    destruct (nth_error (old ++ a :: args) p) as [node|] eqn:En; [|exact Hstuck].
    destruct (nth_error (old ++ a :: args) 3) as [fn|] eqn:Ef; [|exact Hstuck].
    destruct (hk_whnf hk n G node) as [w|] eqn:Ew; [|exfalso; apply Hne; reflexivity].
    destruct (quot_mk_arg gr w) as [m3|] eqn:Em; [|exact Hstuck].
    destruct (quot_pos_some _ _ _ Eq) as (q & -> & Hp3).
    destruct (quot_mk_arg_some _ _ _ Em) as (mk & m1 & m2 & -> & Hmk).
    pose proof (Forall_nth_error _ _ _ _ Hall En) as Hwn.
    pose proof (Forall_nth_error _ _ _ _ Hall Ef) as Hwf.
    destruct (KR_whnf n G node _ Ew HG Hwn) as [Hww Hdw].
    inversion Hww as [| | | | | |? ? _ Hwm]; subst.
    inversion Hwm as [|? ? _ Hwm']; subst. inversion Hwm' as [|? ? _ Hwm'']; subst.
    inversion Hwm'' as [|? ? Hw3 _]; subst.
    assert (Hlen : p < length (old ++ a :: args)) by (apply nth_error_Some; congruence).
    assert (Hrest : Forall twf (m3 :: skipn (S p) (old ++ a :: args))) by (constructor; [exact Hw3|apply Forall_skipn'; exact Hall]).
    destruct (IHap G fn _ HG Hwf Hrest Hne) as [Hw Hd]. split; [exact Hw|].
    intros T as_ HT Has. inversion HT as [| | | | | | |? ? ta ts Hta Hts]; subst.
    inversion Hta; subst.
    assert (HTS : tdecs (old ++ a :: args) (ts ++ as_)) by (apply tdecs_app; assumption).
    destruct (tdecs_nth _ _ _ _ HTS En) as (Tn & ETn & HTn).
    destruct (tdecs_nth _ _ _ _ HTS Ef) as (T3 & ET3 & HT3).
    destruct (Hdw Tn HTn) as (W & HW & HrW).
    inversion HW as [| | | | | | |? ? tw tws Htw Htws]; subst. inversion Htw; subst.
    inversion Htws as [|? ? M1 ? HM1 Htws']; subst. inversion Htws' as [|? ? M2 ? HM2 Htws'']; subst.
    inversion Htws'' as [|? ? M3 ? HM3 Hnil]; subst. inversion Hnil; subst.
    pose proof (tdecs_closed _ _ HTS) as HcTS.
    pose proof (tdec_closed _ _ HM1) as HcM1. pose proof (tdec_closed _ _ HM2) as HcM2.
    pose proof (tdec_closed _ _ HM3) as HcM3.
    pose proof (tdecs_length _ _ HTS) as HlTS.
    assert (Hdr : tdecs (m3 :: skipn (S p) (old ++ a :: args)) (M3 :: skipn (S p) (ts ++ as_))).
    { constructor; [exact HM3|]. exact (proj2 (tdecs_split (S p) _ _ HTS)). }
    destruct (Hd T3 _ HT3 Hdr) as (u & Hu & Hr). exists u. split; [exact Hu|].
    rewrite <- mkIApps_app. eapply R_trans; [|exact Hr].
    rewrite (nth_split (ts ++ as_) p Tn ETn) at 1.
    eapply R_trans; [apply R_mkIApps_arg; exact HrW|].
    replace (firstn p (ts ++ as_) ++ mkIApps (Iatom mk) [M1; M2; M3] :: skipn (S p) (ts ++ as_))
      with ((firstn p (ts ++ as_) ++ [mkIApps (Iatom mk) [M1; M2; M3]]) ++ skipn (S p) (ts ++ as_))
      by (rewrite <- app_assoc; reflexivity).
    rewrite mkIApps_app. change (mkIApps T3 (M3 :: skipn (S p) (ts ++ as_))) with
      (mkIApps (Iapp T3 M3) (skipn (S p) (ts ++ as_))).
    apply R_mkIApps_head. apply (KR_quot q p mk _ M1 M2 M3 T3 Eq Hmk).
    + rewrite length_firstn. lia.
    + rewrite nth_error_firstn. destruct (Nat.ltb_spec 3 p); [exact ET3|lia].
    + apply forallb_firstn. exact HcTS.
    + exact HcM1.
    + exact HcM2.
    + exact HcM3.
  - exfalso. apply Hne. reflexivity.
Qed.

(** ** 9. [grab] and [bind_nest]: β over the λ-nest *)

Lemma bind_nest_step : forall n, all_spec n -> bind_nest_spec (S n).
Proof.
  intros n (IHe & _ & _ & _ & _ & _ & _ & _ & IHbn & _) G fn t env rest all skip
    HG Hb Hfn Henv Hrest Hall Hc Hf Hpap Hne.
  destruct (is_lam t) eqn:El.
  2:{ rewrite bind_nest_S_nonlam in Hne |- * by exact El.
      destruct (IHe G t env rest HG Henv Hrest Hc Hf Hne) as [Hw Hd]. split; [exact Hw|].
      intros ES trest tf tall HES Htr Htf Hta Hr. destruct (Hd ES trest HES Htr) as (u & Hu & Hr').
      exists u. split; [exact Hu|]. eapply R_trans; eauto. }
  destruct t as [| | |na A b| | | | | | | |]; try discriminate. rewrite bind_nest_S in Hne |- *.
  destruct rest as [|a rest].
  - split.
    + constructor; [exact Hfn|exact Hall|]. apply Hpap. cbn. lia.
    + intros ES trest tf tall _ _ Htf Hta _. exists (mkIApps tf tall). split; [constructor; assumption|apply R_refl].
  - inversion Hrest as [|? ? Ha Hrest']; subst. pose proof Hc as Hc0. cbn [iclosed ifix_ok] in Hc, Hf.
    apply andb_prop in Hc as [_ Hc]. apply andb_prop in Hf as [_ Hf].
    destruct (IHbn G fn b (a :: env) rest all skip HG Hb Hfn (Forall_cons _ Ha Henv) Hrest' Hall Hc Hf) as [Hw Hd].
    + intros Hlt. apply Hpap. cbn [length tnest_arity]. lia.
    + exact Hne.
    + split; [exact Hw|]. intros ES trest tf tall HES Htr Htf Hta Hr.
      inversion Htr as [|? ? ta trest' Hta' Htr']; subst.
      apply (Hd (ta :: ES) trest' tf tall); [constructor; assumption|exact Htr'|exact Htf|exact Hta|].
      eapply R_trans; [exact Hr|]. apply HR_F, beta1.
      * exact Hb.
      * exact (tdecs_closed _ _ HES).
      * eapply tdec_closed. exact Hta'.
      * rewrite <- (tdecs_length _ _ HES). exact Hc0.
Qed.

Lemma grab_step : forall n, all_spec n -> grab_spec (S n).
Proof.
  intros n (IHe & _ & _ & _ & _ & _ & _ & _ & IHbn & _) G fn t rho all skip
    HG Hfn Hrho Hall Hc Hf Hclos Hpap Hne.
  destruct (is_lam t) eqn:El.
  2:{ rewrite grab_S_nonlam in Hne |- * by exact El.
      destruct (IHe G t rho all HG Hrho Hall Hc Hf Hne) as [Hw Hd]. split; [exact Hw|].
      intros ES tf tall HES Htf Hta Hr. destruct (Hd ES tall HES Hta) as (u & Hu & Hr').
      exists u. split; [exact Hu|]. eapply R_trans; eauto. }
  destruct t as [| | |na A b| | | | | | | |]; try discriminate. rewrite grab_S in Hne |- *.
  destruct (f_beta F) eqn:Hb.
  - destruct (IHbn G fn (Ilam na A b) rho all all skip HG Hb Hfn Hrho Hall Hall Hc Hf) as [Hw Hd].
    + intros Hlt. apply Hpap; auto.
    + exact Hne.
    + split; [exact Hw|]. intros ES tf tall HES Htf Hta Hr. apply (Hd ES tall tf tall); assumption.
  - destruct (Hclos eq_refl eq_refl) as (t' & rho' & ->). split.
    + constructor; [|exact Hall]. constructor; [exact Hb|exact Hfn].
    + intros ES tf tall HES Htf Hta Hr. exists (mkIApps tf tall). split; [|apply R_refl].
      constructor; [constructor; exact Htf|exact Hta].
Qed.

(** ** 10. Fixpoints: [grabrec] and [enter_fix] *)

Lemma fix_body_closed : forall k mfix i j d, iclosed k (Ifix mfix i) = true -> nth_error mfix j = Some d ->
  iclosed (length mfix + k) (fd_body d) = true.
Proof.
  intros k mfix i j d H E. cbn [iclosed] in H. rewrite forallb_forall in H.
  specialize (H d (nth_error_In _ _ E)). destruct d as [[[na ty] ra] b]. apply andb_prop in H as [_ H]. exact H.
Qed.

Lemma fix_body_ok : forall mfix i j d, ifix_ok (Ifix mfix i) = true -> nth_error mfix j = Some d ->
  ifix_ok (fd_body d) = true.
Proof.
  intros mfix i j d H E. cbn [ifix_ok] in H. apply andb_prop in H as [_ H]. rewrite forallb_forall in H.
  specialize (H d (nth_error_In _ _ E)). apply andb_prop in H as [_ H]. exact H.
Qed.

Lemma fix_idx_ok : forall mfix i, ifix_ok (Ifix mfix i) = true -> exists d, nth_error mfix i = Some d.
Proof.
  intros mfix i H. cbn [ifix_ok] in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H _]. apply Nat.ltb_lt in H.
  destruct (nth_error mfix i) as [d|] eqn:E; [eauto|]. apply nth_error_None in E. lia.
Qed.

Lemma tis_ctor_dec : forall v t, tis_ctor v = true -> tdec v t -> iis_ctor_app t = true.
Proof.
  intros v t Hc Hd. destruct v as [| | | | | |[]|]; try discriminate; inversion Hd; subst.
  - apply ILStepCalc.iis_ctor_app_mkIApps.
  - match goal with H : tdec_atom _ _ |- _ => inversion H; subst end. apply ILStepCalc.iis_ctor_app_mkIApps.
Qed.



Lemma treplace_split : forall {A} (l : list A) r x, r < length l -> treplace r x l = firstn r l ++ x :: skipn (S r) l.
Proof.
  intros A l; induction l as [|y l IH]; intros [|r] x H; cbn in H |- *; try lia; [reflexivity|].
  f_equal. apply IH. lia.
Qed.

Lemma tis_ctor_not_thunk : forall v, tis_ctor v = true -> is_thunk v = false.
Proof. intros [] H; try discriminate; reflexivity. Qed.

(** The fix step on the decoding of a fixpoint value applied to [tall]. *)
Lemma fix_step_dec : forall mfix rho i d tf es0 tall a tc,
  f_fix F = true -> fd_rel_ok d = true -> nth_error mfix i = Some d -> iclosed (length rho) (Ifix mfix i) = true ->
  tdecs rho es0 -> tf = dsubst es0 0 (Ifix mfix i) -> forallb (iclosed 0) tall = true ->
  nth_error tall (fd_rarg d) = Some tc -> tis_ctor a = true -> tdec a tc ->
  R (mkIApps tf tall) (mkIApps (dsubst (ifix_subst (ILStepCalc.fix_dec es0 mfix) ++ es0) 0 (fd_body d)) tall).
Proof.
  intros mfix rho i d tf es0 tall a tc Hfx Hrl Ed Hc Hes -> Hcl Et Hct Ha. apply HR_F, ired_nb_step.
  eapply ILStepCalc.fix_red_nb; eauto.
  - exact (tdecs_closed _ _ Hes).
  - rewrite <- (tdecs_length _ _ Hes). exact Hc.
  - eapply tis_ctor_dec; eauto.
Qed.

Lemma tnest_arity_lam : forall t, is_lam t = true <-> tnest_arity t <> 0.
Proof. intros []; cbn; split; congruence. Qed.

Lemma grabrec_step : forall n, all_spec n -> grabrec_spec (S n).
Proof.
  intros n (_ & _ & _ & _ & _ & _ & _ & IHg & _) G mfix rho i d all HG Hfn Hall Ed Hnt Hne.
  pose proof Hfn as Hfn'. inversion Hfn' as [| |? ? ? Hrho Hc Hf| | | |]; subst.
  pose proof (ktwf_tfix_env_from F dA Ft mr R mfix rho i (length mfix) Hfn (le_n _)) as Henv.
  assert (Hcb : iclosed (length (tfix_env_from mfix rho (length mfix))) (fd_body d) = true)
    by (rewrite length_tfix_env_from; eapply fix_body_closed; eauto).
  assert (Hfb : ifix_ok (fd_body d) = true) by (eapply fix_body_ok; eauto).
  rewrite grabrec_S in Hne |- *.
  destruct (nth_error all (fd_rarg d)) as [a|] eqn:En.
  - assert (Hlt : fd_rarg d < length all) by (apply nth_error_Some; congruence).
    assert (Hlt' : (fd_rarg d <? length all) = true) by (apply Nat.ltb_lt; exact Hlt).
    assert (Hle : (length all <=? fd_rarg d) = false) by (apply Nat.leb_gt; exact Hlt).
    rewrite Hlt', Hle in Hne |- *.
    destruct (f_fix F && fd_rel_ok d && true && tis_ctor a) eqn:EA.
    + rewrite Bool.andb_true_r in EA. apply andb_prop in EA as [EA Hct]. apply andb_prop in EA as [Hfx Hrl].
      assert (Hfix : forall tf tall, tdec (Tfix mfix rho i) tf -> tdecs all tall ->
        exists ES, tdecs (tfix_env_from mfix rho (length mfix)) ES /\
          R (mkIApps tf tall) (mkIApps (dsubst ES 0 (fd_body d)) tall)).
      { intros tf tall Htf Hta. inversion Htf as [| |? ? ? es0 Hes0 Hc0 Hi0| | | | |]; subst.
        destruct (tdecs_nth _ _ _ _ Hta En) as (tc & Etc & Hac).
        eexists. split; [eapply tdecs_fix_env; eauto|].
        eapply fix_step_dec; eauto. exact (tdecs_closed _ _ Hta). }
      destruct (f_beta F || (tnest_arity (fd_body d) =? 0)) eqn:EB.
      * destruct (IHg G (Tfix mfix rho i) (fd_body d) (tfix_env_from mfix rho (length mfix)) all true
                    HG Hfn Henv Hall Hcb Hfb) as [Hw Hd].
        -- intros Hb Hl. rewrite Hb in EB. cbn in EB. apply Nat.eqb_eq in EB.
           apply tnest_arity_lam in Hl. contradiction.
        -- intros Hb Hlt2. cbn. exists d. split; [exact Ed|]. split; [exact Hfx|]. split; [exact Hrl|]. split; [exact Hb|].
           split; [|exact Hlt2]. exists a. auto.
        -- exact Hne.
        -- split; [exact Hw|]. intros tf tall Htf Hta. destruct (Hfix tf tall Htf Hta) as (ES & HES & Hr).
           exact (Hd ES tf tall HES Htf Hta Hr).
      * apply Bool.orb_false_iff in EB as [Hb Ha0]. apply Nat.eqb_neq in Ha0. split.
        -- constructor; [|exact Hall]. constructor; [exact Hb|]. constructor; [exact Henv|exact Hcb|exact Hfb|].
           apply tnest_arity_lam. exact Ha0.
        -- intros tf tall Htf Hta. destruct (Hfix tf tall Htf Hta) as (ES & HES & Hr).
           eexists. split; [|exact Hr]. constructor; [|exact Hta]. constructor. constructor; [exact HES|exact Hcb|].
           apply tnest_arity_lam. exact Ha0.
    + split.
      * constructor; [|apply Forall_skipn'; exact Hall].
        econstructor; [exact (Forall_nth_error _ _ _ _ Hall En)|exact Hfn|apply Forall_firstn'; exact Hall|exact Ed| |].
        -- rewrite length_firstn. lia.
        -- intros Hfx Hrl. rewrite Hfx, Hrl in EA. cbn in EA. split; [exact EA|]. apply (Hnt Hfx Hrl a eq_refl).
      * intros tf tall Htf Hta. destruct (tdecs_nth _ _ _ _ Hta En) as (tc & Etc & Hac).
        exists (mkIApps (Iapp (mkIApps tf (firstn (fd_rarg d) tall)) tc) (skipn (S (fd_rarg d)) tall)). split.
        -- constructor; [constructor; [exact Hac|constructor; [exact Htf|]]|].
           ++ exact (proj1 (tdecs_split _ _ _ Hta)).
           ++ exact (proj2 (tdecs_split _ _ _ Hta)).
        -- rewrite (nth_split tall (fd_rarg d) tc Etc) at 1. rewrite mkIApps_app. apply R_refl.
  - assert (Hge : length all <= fd_rarg d) by (apply nth_error_None; exact En).
    assert (Hlt' : (fd_rarg d <? length all) = false) by (apply Nat.ltb_ge; exact Hge).
    assert (Hle : (length all <=? fd_rarg d) = true) by (apply Nat.leb_le; exact Hge).
    rewrite Hlt', Bool.andb_false_r, Hle in Hne |- *. cbn [andb] in Hne |- *. split.
    + constructor; [exact Hfn|exact Hall|]. cbn. exists d. split; [exact Ed|exact Hge].
    + intros tf tall Htf Hta. exists (mkIApps tf tall). split; [constructor; assumption|apply R_refl].
Qed.

Lemma Some_inj : forall {A} (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. injection H as H. exact H. Qed.

Lemma tdecs_replace : forall vs ts r w u, tdecs vs ts -> tdec w u -> r < length vs ->
  tdecs (treplace r w vs) (firstn r ts ++ u :: skipn (S r) ts).
Proof.
  intros vs ts r w u Hd Hu Hr. rewrite treplace_split by exact Hr.
  destruct (tdecs_split r _ _ Hd) as [H1 _]. destruct (tdecs_split (S r) _ _ Hd) as [_ H2].
  apply tdecs_app; [exact H1|constructor; assumption].
Qed.

Lemma Forall_replace : forall {A} (P : A -> Prop) l r x, Forall P l -> P x -> Forall P (treplace r x l).
Proof.
  intros A P l; induction l as [|y l IH]; intros [|r] x H Hx; cbn; auto; inversion H; subst; constructor; auto.
Qed.

Lemma nth_error_replace : forall {A} (l : list A) r x, r < length l -> nth_error (treplace r x l) r = Some x.
Proof. intros A l; induction l as [|y l IH]; intros [|r] x H; cbn in *; try lia; auto. apply IH. lia. Qed.

Lemma length_replace : forall {A} (l : list A) r x, length (treplace r x l) = length l.
Proof. intros A l; induction l as [|y l IH]; intros [|r] x; cbn; auto. Qed.

Lemma enter_fix_step : forall n, all_spec n -> enter_fix_spec (S n).
Proof.
  intros n (_ & _ & _ & _ & _ & _ & _ & IHg & _ & _ & IHgr) G mfix rho i all skip HG Hfn Hall Hskip Hne.
  pose proof Hfn as Hfn'. inversion Hfn' as [| |? ? ? Hrho Hc Hf| | | |]; subst.
  destruct (fix_idx_ok _ _ Hf) as (d & Ed).
  rewrite enter_fix_S, Ed in Hne |- *.
  destruct skip.
  - (* re-entering a skip pap: the recursive argument is a constructor *)
    destruct (Hskip eq_refl) as (Hfx & Hb & d' & Ed' & Hrl & a & Ea & Hct). rewrite Ed in Ed'. injection Ed' as <-.
    pose proof (ktwf_tfix_env_from F dA Ft mr R mfix rho i (length mfix) Hfn (le_n _)) as Henv.
    destruct (IHg G (Tfix mfix rho i) (fd_body d) (tfix_env_from mfix rho (length mfix)) all true HG Hfn Henv Hall)
      as [Hw Hd].
    + rewrite length_tfix_env_from. eapply fix_body_closed; eauto.
    + eapply fix_body_ok; eauto.
    + intros Hb'. rewrite Hb in Hb'. discriminate.
    + intros _ Hlt. cbn. exists d. split; [exact Ed|]. split; [exact Hfx|]. split; [exact Hrl|]. split; [exact Hb|].
      split; [|exact Hlt]. exists a. auto.
    + exact Hne.
    + split; [exact Hw|]. intros tf tall Htf Hta.
      inversion Htf as [| |? ? ? es0 Hes0 Hc0 Hi0| | | | |]; subst.
      destruct (tdecs_nth _ _ _ _ Hta Ea) as (tc & Etc & Hac).
      apply (Hd _ _ tall (tdecs_fix_env mfix rho es0 i Hes0 Hc) Htf Hta).
      eapply fix_step_dec; eauto. exact (tdecs_closed _ _ Hta).
  - destruct (f_fix F && fd_rel_ok d && (fd_rarg d <? length all)) eqn:EA.
    + apply andb_prop in EA as [EA Hlt]. apply andb_prop in EA as [Hfx Hrl]. apply Nat.ltb_lt in Hlt.
      destruct (nth_error all (fd_rarg d)) as [a|] eqn:En.
      2:{ apply nth_error_None in En. lia. }
      assert (Hwa : twf a) by exact (Forall_nth_error _ _ _ _ Hall En).
      destruct a as [| | |[[og p] e] th| | | |].
      4:{ (* a thunk: forced, its value replaces it *)
        inversion Hwa as [| | |? ? ? ? He Hog Hth| | |]; subst.
        destruct Hth as [Hbot|(Hw' & Hnt & Hfd)]; [rewrite Hbot in Hne; cbn in Hne; contradiction|].
        destruct (is_bot (Thunk.force th)) eqn:Eb; [exfalso; apply Hne; reflexivity|].
        destruct (IHgr G mfix rho i d (treplace (fd_rarg d) (Thunk.force th) all) HG Hfn
                    (Forall_replace _ _ _ _ Hall Hw') Ed) as [Hw Hd].
        - intros _ _ a' Ea'. rewrite nth_error_replace in Ea' by exact Hlt. apply Some_inj in Ea'. subst a'. exact Hnt.
        - exact Hne.
        - split; [exact Hw|]. intros tf tall Htf Hta.
          destruct (tdecs_nth _ _ _ _ Hta En) as (tr & Etr & Htr).
          destruct (Hfd tr Htr) as (u & Hu & Hr).
          assert (Hlt' : fd_rarg d < length tall) by (rewrite <- (tdecs_length _ _ Hta); exact Hlt).
          destruct (Hd tf (firstn (fd_rarg d) tall ++ u :: skipn (S (fd_rarg d)) tall) Htf
                      (tdecs_replace _ _ _ _ _ Hta Hu Hlt)) as (u' & Hu' & Hr').
          exists u'. split; [exact Hu'|]. eapply R_trans; [|exact Hr'].
          rewrite (nth_split tall (fd_rarg d) tr Etr) at 1. apply R_mkIApps_arg. exact Hr. }
      all: destruct (IHgr G mfix rho i d all HG Hfn Hall Ed) as [Hw Hd];
        [intros _ _ a' Ea'; rewrite En in Ea'; injection Ea' as <-; reflexivity|exact Hne|];
        split; [exact Hw|]; intros tf tall Htf Hta; exact (Hd tf tall Htf Hta).
    + destruct (IHgr G mfix rho i d all HG Hfn Hall Ed) as [Hw Hd].
      * intros Hfx Hrl a' Ea'. rewrite Hfx, Hrl in EA. cbn in EA. apply Nat.ltb_ge in EA.
        apply nth_error_None in EA. congruence.
      * exact Hne.
      * split; [exact Hw|]. intros tf tall Htf Hta. exact (Hd tf tall Htf Hta).
Qed.

(** ** 11. [eval], row by row *)

Definition eval_post (n : nat) (G : gtab) (t : il) (env args : list tvalue) (v : tvalue) : Prop :=
  twf v /\ forall es as_, tdecs env es -> tdecs args as_ ->
    exists u, tdec v u /\ R (mkIApps (dsubst es 0 t) as_) u.

(** A row ending in [apply] of a value [v] that decodes to a reduct of
    the code. *)
Lemma via_apply : forall n G t env v args, apply_spec n -> gtab_ok G -> Forall twf args -> twf v ->
  apply F mr gr hk n G v args <> Tbot ->
  (forall es, tdecs env es -> exists T, tdec v T /\ R (dsubst es 0 t) T) ->
  eval_post n G t env args (apply F mr gr hk n G v args).
Proof.
  intros n G t env v args IHap HG Hargs Hv Hne Hdec.
  destruct (IHap G v args HG Hv Hargs Hne) as [Hw Hd]. split; [exact Hw|].
  intros es as_ Hes Has. destruct (Hdec es Hes) as (T & HT & Hr).
  destruct (Hd T as_ HT Has) as (u & Hu & Hr'). exists u. split; [exact Hu|].
  eapply R_trans; [apply R_mkIApps_head; exact Hr|exact Hr'].
Qed.

Ltac via := apply via_apply; [assumption|assumption|assumption| |assumption|].

Lemma eval_rel_row : forall n G i env args, all_spec n -> gtab_ok G -> Forall twf env -> Forall twf args ->
  eval F mr gr hk (S n) G (Irel i) env args <> Tbot -> eval_post (S n) G (Irel i) env args (eval F mr gr hk (S n) G (Irel i) env args).
Proof.
  intros n G i env args (_ & IHap & _) HG Henv Hargs Hne. rewrite eval_rel_S in Hne |- *.
  destruct (inth i env) as [v|] eqn:Ei; [|contradiction].
  via; [exact (Forall_inth _ _ _ _ Henv Ei)|].
  intros es Hes. destruct (tdecs_inth _ _ _ _ Hes Ei) as (T & ET & HT). exists T. split; [exact HT|].
  unfold dsubst. cbn [strip isubst Nat.leb]. rewrite Nat.sub_0_r, ET. apply R_refl.
Qed.

Lemma eval_atom_row : forall n G g env args, all_spec n -> gtab_ok G -> Forall twf args ->
  eval F mr gr hk (S n) G (Iatom g) env args <> Tbot -> eval_post (S n) G (Iatom g) env args (eval F mr gr hk (S n) G (Iatom g) env args).
Proof.
  intros n G g env args (_ & IHap & _) HG Hargs Hne. rewrite eval_atom_S in Hne |- *.
  destruct (gget G g) as [v|] eqn:Eg.
  - destruct (kgtab_ok_slot F dA Ft mr R G g v HG Eg) as [Hv Hdv].
    via; [exact Hv|]. intros es _. exists (Iatom g). split; [exact Hdv|apply R_refl].
  - (* WP-U7f3h: a non-δ atom without slot is a free variable, the neutral
       [Taccu (TAid g) nil] (the table's non-δ slot, [tlink_slot]) *)
    destruct (f_delta F g) eqn:Ed; [cbn in Hne; congruence|]. cbn in Hne |- *.
    pose proof (kgtab_ok_free F dA Ft mr R G g HG Eg Ed) as HdAg.
    via; [constructor; [constructor; exact HdAg|constructor]|].
    intros es _. exists (Iatom g). split; [exact (td_accu (TAid g) [] (Iatom g) [] (tda_id g) tds_nil)|apply R_refl].
Qed.

Lemma eval_prod_row : forall n G na A B env args, all_spec n -> gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) (Iprod na A B) = true -> ifix_ok (Iprod na A B) = true ->
  eval F mr gr hk (S n) G (Iprod na A B) env args <> Tbot ->
  eval_post (S n) G (Iprod na A B) env args (eval F mr gr hk (S n) G (Iprod na A B) env args).
Proof.
  intros n G na A B env args (IHe & IHap & _) HG Henv Hargs Hc Hf Hne. rewrite eval_prod_S in Hne |- *.
  destruct (is_bot (eval F mr gr hk n G A env [])) eqn:Eb; [contradiction|]. apply is_bot_false in Eb.
  pose proof Hc as Hc'. pose proof Hf as Hf'. cbn [iclosed ifix_ok] in Hc', Hf'.
  apply andb_prop in Hc' as [HcA HcB]. apply andb_prop in Hf' as [HfA HfB].
  destruct (IHe G A env [] HG Henv (Forall_nil _) HcA HfA Eb) as [HwA HdA].
  via.
  - constructor; [exact HwA|]. constructor; [exact Henv|exact Hc|exact Hf|reflexivity].
  - intros es Hes. destruct (HdA es [] Hes tds_nil) as (uA & HuA & HrA). cbn [mkIApps] in HrA.
    assert (HB : tdec (Tclos (Ilam na A B) env) (dsubst es 0 (Ilam na A B))) by (constructor; auto).
    exists (Iprod na uA (dsubst es 1 B)). split.
    + eapply td_prod; [exact HuA|exact HB].
    + apply R_prod_l. exact HrA.
Qed.

Lemma eval_lam_row : forall n G na A b env args, all_spec n -> gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) (Ilam na A b) = true -> ifix_ok (Ilam na A b) = true ->
  eval F mr gr hk (S n) G (Ilam na A b) env args <> Tbot ->
  eval_post (S n) G (Ilam na A b) env args (eval F mr gr hk (S n) G (Ilam na A b) env args).
Proof.
  intros n G na A b env args (_ & IHap & _) HG Henv Hargs Hc Hf Hne. rewrite eval_lam_S in Hne |- *.
  via; [constructor; auto|].
  intros es Hes. exists (dsubst es 0 (Ilam na A b)). split; [constructor; auto|apply R_refl].
Qed.

Lemma eval_let_row : forall n G na d A b env args, all_spec n -> gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) (Ilet na d A b) = true -> ifix_ok (Ilet na d A b) = true ->
  eval F mr gr hk (S n) G (Ilet na d A b) env args <> Tbot ->
  eval_post (S n) G (Ilet na d A b) env args (eval F mr gr hk (S n) G (Ilet na d A b) env args).
Proof.
  intros n G na d A b env args (IHe & IHap & _) HG Henv Hargs Hc Hf Hne. rewrite eval_let_S in Hne |- *.
  destruct (f_zeta F) eqn:Hz.
  - destruct (is_bot (eval F mr gr hk n G d env [])) eqn:Eb; [contradiction|]. apply is_bot_false in Eb.
    pose proof Hc as Hc'. pose proof Hf as Hf'. cbn [iclosed ifix_ok] in Hc', Hf'.
    apply andb_prop in Hc' as [Hc' HcB]. apply andb_prop in Hc' as [HcD HcA].
    apply andb_prop in Hf' as [Hf' HfB]. apply andb_prop in Hf' as [HfD HfA].
    destruct (IHe G d env [] HG Henv (Forall_nil _) HcD HfD Eb) as [Hwd Hdd].
    destruct (IHe G b _ args HG (Forall_cons _ Hwd Henv) Hargs HcB HfB Hne) as [Hwb Hdb].
    split; [exact Hwb|]. intros es as_ Hes Has.
    destruct (Hdd es [] Hes tds_nil) as (ud & Hud & Hrd). cbn [mkIApps] in Hrd.
    destruct (Hdb (ud :: es) as_ (tds_cons _ _ _ _ Hud Hes) Has) as (u & Hu & Hr).
    exists u. split; [exact Hu|]. eapply R_trans; [|exact Hr]. apply R_mkIApps_head.
    rewrite (tdecs_length _ _ Hes) in HcA, HcB.
    eapply R_trans; [apply R_let_d; exact Hrd|]. apply HR_F, zeta1; auto.
    + exact (tdecs_closed _ _ Hes).
    + exact (tdec_closed _ _ Hud).
  - via.
    + constructor; [constructor; auto|constructor].
    + intros es Hes. exists (dsubst es 0 (Ilet na d A b)). split; [|apply R_refl].
      exact (td_accu _ [] _ [] (tda_let _ _ _ _ _ _ Hes Hc) tds_nil).
Qed.

Lemma eval_ctor_row : forall n G r env args, all_spec n -> gtab_ok G -> Forall twf args ->
  eval F mr gr hk (S n) G (Ictor r) env args <> Tbot ->
  eval_post (S n) G (Ictor r) env args (eval F mr gr hk (S n) G (Ictor r) env args).
Proof.
  intros n G r env args (_ & IHap & _) HG Hargs Hne. rewrite eval_ctor_S in Hne |- *.
  destruct (mr_npars mr r + mr_arity mr r =? 0) eqn:E0.
  - apply Nat.eqb_eq in E0. via.
    + constructor; try constructor; try reflexivity; cbn; lia.
    + intros es _. exists (Ictor r). split; [|apply R_refl].
      exact (td_blk r 0 (Ictor r) [] [] [] [] tds_nil eq_refl tds_nil).
  - via.
    + constructor; constructor.
    + intros es _. exists (Ictor r). split; [|apply R_refl].
      exact (td_accu (TActor r) [] (Ictor r) [] (tda_ctor r) tds_nil).
Qed.

Lemma eval_fix_row : forall n G mfix i env args, all_spec n -> gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) (Ifix mfix i) = true -> ifix_ok (Ifix mfix i) = true ->
  eval F mr gr hk (S n) G (Ifix mfix i) env args <> Tbot ->
  eval_post (S n) G (Ifix mfix i) env args (eval F mr gr hk (S n) G (Ifix mfix i) env args).
Proof.
  intros n G mfix i env args (_ & IHap & _) HG Henv Hargs Hc Hf Hne. rewrite eval_fix_S in Hne |- *.
  via; [constructor; auto|].
  intros es Hes. exists (dsubst es 0 (Ifix mfix i)). split; [|apply R_refl]. constructor; auto.
  cbn [ifix_ok] in Hf. apply andb_prop in Hf as [Hf _]. apply andb_prop in Hf as [Hf _]. apply Nat.ltb_lt. exact Hf.
Qed.

Lemma eval_thunk_row : forall n G p env args, all_spec n -> gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) (Ithunk p) = true -> ifix_ok (Ithunk p) = true ->
  eval F mr gr hk (S n) G (Ithunk p) env args <> Tbot ->
  eval_post (S n) G (Ithunk p) env args (eval F mr gr hk (S n) G (Ithunk p) env args).
Proof.
  intros n G p env args (_ & IHap & _ & _ & IHmk & _) HG Henv Hargs Hc Hf Hne. rewrite eval_thunk_S in Hne |- *.
  cbn [iclosed ifix_ok] in Hc, Hf.
  via; [apply IHmk; auto|].
  intros es Hes. exists (dsubst es 0 p). split; [apply mkthunk_dec; auto|apply R_refl].
Qed.

Lemma eval_force_row : forall n G p env args, all_spec n -> gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) (Iforce p) = true -> ifix_ok (Iforce p) = true ->
  eval F mr gr hk (S n) G (Iforce p) env args <> Tbot ->
  eval_post (S n) G (Iforce p) env args (eval F mr gr hk (S n) G (Iforce p) env args).
Proof.
  intros n G p env args (IHe & IHap & _) HG Henv Hargs Hc Hf Hne. rewrite eval_force_S in Hne |- *.
  cbn [iclosed ifix_ok] in Hc, Hf.
  destruct (is_bot (force_val (eval F mr gr hk n G p env []))) eqn:Eb.
  { apply is_bot_true in Eb. rewrite Eb, apply_bot in Hne. contradiction. }
  apply is_bot_false in Eb.
  destruct (IHe G p env [] HG Henv (Forall_nil _) Hc Hf (force_val_bot _ Eb)) as [Hw Hd].
  destruct (force_val_ok F dA Ft mr R R_refl _ Hw Eb) as (Hw' & _ & Hfd).
  via; [exact Hw'|]. intros es Hes. destruct (Hd es [] Hes tds_nil) as (u & Hu & Hr). cbn [mkIApps] in Hr.
  destruct (Hfd u Hu) as (u' & Hu' & Hr'). exists u'. split; [exact Hu'|]. eapply R_trans; eauto.
Qed.

Lemma ctor_head_some : forall f r, ctor_head f = Some r -> app_head f = Ictor r.
Proof. intros f r H. unfold ctor_head in H. destruct (app_head f); try discriminate. injection H as ->. reflexivity. Qed.

Lemma dsubst_ctor_spine : forall es k t r, app_head t = Ictor r ->
  dsubst es k t = mkIApps (Ictor r) (map (dsubst es k) (spine_args t)).
Proof. intros es k t r Ht. rewrite (spine_decomp t) at 1. rewrite dsubst_mkIApps, Ht. reflexivity. Qed.

Lemma pars_closed_dsubst : forall es ps, forallb (iclosed 0) ps = true -> map (dsubst [] 0) ps = map (dsubst es 0) ps.
Proof.
  intros es ps H. apply map_ext_in. intros p Hp. rewrite forallb_forall in H. specialize (H p Hp).
  unfold dsubst. rewrite isubst_nil, isubst_closed_k; [reflexivity|]. rewrite iclosed_strip. exact H.
Qed.

Lemma eval_app_row : forall n G f a env args, all_spec n -> gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) (Iapp f a) = true -> ifix_ok (Iapp f a) = true ->
  eval F mr gr hk (S n) G (Iapp f a) env args <> Tbot ->
  eval_post (S n) G (Iapp f a) env args (eval F mr gr hk (S n) G (Iapp f a) env args).
Proof.
  intros n G f a env args (IHe & IHap & IHa & IHf & _) HG Henv Hargs Hc Hf Hne. rewrite eval_app_S in Hne |- *.
  destruct (ctor_head f) as [r|] eqn:Eh.
  - assert (Hh : app_head (Iapp f a) = Ictor r) by exact (ctor_head_some _ _ Eh).
    destruct (spine_len (Iapp f a) =? mr_npars mr r + mr_arity mr r) eqn:Es.
    + destruct (evfields F mr gr hk n G (Iapp f a) (mr_arity mr r) env []) as [fs|] eqn:Ef; [|contradiction].
      destruct (IHf G (Iapp f a) (mr_arity mr r) env [] fs HG Henv Hc Hf Ef) as (vs & -> & Hl & Hk & Hws & Hds).
      rewrite app_nil_r in *. apply Nat.eqb_eq in Es.
      assert (Hlen : length (spine_args (Iapp f a)) = mr_npars mr r + mr_arity mr r)
        by (rewrite <- spine_len_args; exact Es).
      assert (Hpc : forallb (iclosed (length env)) (tblock_pars (mr_npars mr r) (Iapp f a)) = true)
        by (rewrite tblock_pars_eq; apply forallb_firstn, spine_args_closed, Hc).
      assert (Hpf : forallb ifix_ok (tblock_pars (mr_npars mr r) (Iapp f a)) = true)
        by (rewrite tblock_pars_eq; apply forallb_firstn, spine_args_fixok, Hf).
      assert (Hpc0 : tpars_closed (Iapp f a) (mr_arity mr r) = true ->
                     forallb (iclosed 0) (tblock_pars (mr_npars mr r) (Iapp f a)) = true).
      { intros Etp. pose proof (tpars_closed_spec _ _ Etp) as H.
        replace (spine_len (Iapp f a) - mr_arity mr r) with (mr_npars mr r) in H by lia.
        rewrite tblock_pars_eq. exact H. }
      assert (Hsplit : forall es, map (dsubst es 0) (spine_args (Iapp f a)) =
                map (dsubst es 0) (tblock_pars (mr_npars mr r) (Iapp f a)) ++
                lastn (mr_arity mr r) (map (dsubst es 0) (spine_args (Iapp f a)))).
      { intros es. rewrite tblock_pars_eq. unfold lastn. fold (spine_args (Iapp f a)). rewrite length_map, Hlen.
        replace (mr_npars mr r + mr_arity mr r - mr_arity mr r) with (mr_npars mr r) by lia.
        rewrite <- (firstn_skipn (mr_npars mr r) (spine_args (Iapp f a))) at 1. rewrite map_app, skipn_map.
        reflexivity. }
      via.
      * constructor.
        -- unfold tblock_env. destruct (tpars_closed (Iapp f a) (mr_arity mr r)); [constructor|exact Henv].
        -- exact Hws.
        -- rewrite tblock_pars_eq, length_firstn. fold (spine_args (Iapp f a)). lia.
        -- unfold tblock_env. destruct (tpars_closed (Iapp f a) (mr_arity mr r)) eqn:Etp; [|exact Hpc].
           apply Hpc0. reflexivity.
        -- exact Hpf.
        -- reflexivity.
        -- exact Hl.
      * intros es Hes. destruct (Hds es Hes) as (ts & Hts & Hrs).
        rewrite (dsubst_ctor_spine es 0 _ r Hh), (Hsplit es). unfold tblock_env.
        destruct (tpars_closed (Iapp f a) (mr_arity mr r)) eqn:Etp.
        -- exists (mkIApps (Ictor r) (map (dsubst [] 0) (tblock_pars (mr_npars mr r) (Iapp f a)) ++ ts)). split.
           ++ constructor; [constructor|apply Hpc0; reflexivity|exact Hts].
           ++ rewrite (pars_closed_dsubst es) by (apply Hpc0; reflexivity).
              apply R_args, Forall2_app; [apply R_Forall2_refl|exact Hrs].
        -- exists (mkIApps (Ictor r) (map (dsubst es 0) (tblock_pars (mr_npars mr r) (Iapp f a)) ++ ts)). split.
           ++ constructor; [exact Hes|exact Hpc|exact Hts].
           ++ apply R_args, Forall2_app; [apply R_Forall2_refl|exact Hrs].
    + destruct (evargs F mr gr hk n G (snd (spine (Iapp f a))) env) as [vs|] eqn:Ea; [|contradiction].
      destruct (IHa G (spine_args (Iapp f a)) env vs HG Henv (spine_args_closed _ _ Hc) (spine_args_fixok _ Hf) Ea)
        as [Hws Hds].
      destruct (IHe G (Ictor r) env (vs ++ args) HG Henv (proj2 (Forall_app _ _ _) (conj Hws Hargs))
                  eq_refl eq_refl Hne) as [Hw Hd].
      split; [exact Hw|]. intros es as_ Hes Has. destruct (Hds es Hes) as (ts & Hts & Hrs).
      destruct (Hd es (ts ++ as_) Hes (tdecs_app _ _ _ _ Hts Has)) as (u & Hu & Hr). exists u. split; [exact Hu|].
      eapply R_trans; [|exact Hr]. rewrite (dsubst_ctor_spine es 0 _ r Hh). rewrite <- mkIApps_app.
      apply R_args. apply Forall2_app; [exact Hrs|apply R_Forall2_refl].
  - destruct (is_bot (eval F mr gr hk n G a env [])) eqn:Eb; [contradiction|]. apply is_bot_false in Eb.
    pose proof Hc as Hc'. pose proof Hf as Hf'. cbn [iclosed ifix_ok] in Hc', Hf'.
    apply andb_prop in Hc' as [Hcf Hca]. apply andb_prop in Hf' as [Hff Hfa].
    destruct (IHe G a env [] HG Henv (Forall_nil _) Hca Hfa Eb) as [Hwa Hda].
    destruct (IHe G f env _ HG Henv (Forall_cons _ Hwa Hargs) Hcf Hff Hne) as [Hw Hd].
    split; [exact Hw|]. intros es as_ Hes Has.
    destruct (Hda es [] Hes tds_nil) as (ua & Hua & Hra). cbn [mkIApps] in Hra.
    destruct (Hd es (ua :: as_) Hes (tds_cons _ _ _ _ Hua Has)) as (u & Hu & Hr). exists u. split; [exact Hu|].
    eapply R_trans; [|exact Hr]. change (dsubst es 0 (Iapp f a)) with (Iapp (dsubst es 0 f) (dsubst es 0 a)).
    cbn [mkIApps]. apply R_mkIApps_head. apply R_app_r. exact Hra.
Qed.

(** *** The match row *)

Lemma iota_br_some : forall ci brs sc br, iota_br F mr ci brs sc = Some br ->
  f_iota F = true /\ tis_ctor sc = true /\ cr_ind (mr_rd mr) (tctor_r sc) = ci_ind_i ci /\
  nth_error brs (cr_c (mr_rd mr) (tctor_r sc)) = Some br /\ tctor_n sc = ci_npar_i ci + iassum (fst br).
Proof.
  intros ci brs sc br H. rewrite iota_br_eq in H. unfold ILLazyMachine.trd in H.
  destruct (f_iota F) eqn:E1; [|discriminate]. destruct (tis_ctor sc) eqn:E2; [|discriminate].
  cbn [andb] in H. destruct (gidx_eqb (cr_ind (mr_rd mr) (tctor_r sc)) (ci_ind_i ci)) eqn:E3; [apply gidx_eqb_eq in E3|discriminate].
  destruct (nth_error brs (cr_c (mr_rd mr) (tctor_r sc))) as [br'|] eqn:E4; [|discriminate].
  destruct (Nat.eqb_spec (tctor_n sc) (ci_npar_i ci + iassum (fst br'))) as [E5|]; [|discriminate].
  injection H as <-. auto 10.
Qed.

Lemma ifix_ok_case_scr : forall ci P Q C B,
  ifix_ok (Icase ci P Q C B) = ifix_ok (Icase ci P Q (Ictor gidx_first) B) && ifix_ok C.
Proof.
  intros. cbn [ifix_ok].
  destruct (forallb ifix_ok P), (ifix_ok Q), (ifix_ok C); cbn; rewrite ?Bool.andb_false_r, ?Bool.andb_true_r; reflexivity.
Qed.

Lemma case_branch_facts : forall k ci pars pr C brs j ctx b,
  iclosed k (Icase ci pars pr C brs) = true -> ifix_ok (Icase ci pars pr C brs) = true ->
  nth_error brs j = Some (ctx, b) ->
  forallb (iclosed k) pars = true /\ forallb ifix_ok pars = true /\
  ictx_closed (length pars) (map snd ctx) = true /\ ctx_fixok ctx = true /\
  iclosed (length ctx + k) b = true /\ ifix_ok b = true.
Proof.
  intros k ci pars pr C brs j ctx b Hc Hf E. cbn [iclosed ifix_ok] in Hc, Hf.
  apply andb_prop in Hc as [Hc Hbc]. apply andb_prop in Hc as [Hc _]. apply andb_prop in Hc as [Hpc _].
  apply andb_prop in Hf as [Hf Hbf]. apply andb_prop in Hf as [Hf _]. apply andb_prop in Hf as [Hpf _].
  rewrite forallb_forall in Hbc, Hbf. pose proof (nth_error_In _ _ E) as Hin.
  specialize (Hbc _ Hin). specialize (Hbf _ Hin). cbn [fst snd] in Hbc, Hbf.
  apply andb_prop in Hbc as [Hctx Hb]. apply andb_prop in Hbf as [Hctxf Hbf].
  rewrite ctxc_ictx_closed in Hctx. auto 10.
Qed.

Lemma skipn_map' : forall {A B} (f : A -> B) k l, skipn k (map f l) = map f (skipn k l).
Proof. intros A B f k; induction k as [|k IH]; intros [|x l]; cbn; auto. Qed.

(** The fields a fired branch binds: well formed, [tctor_n sc - npar]
    of them, decoding to the constructor arguments after the parameters. *)
Lemma case_fields_twf : forall n G npar sc, mkthunks_spec n -> gtab_ok G -> twf sc -> tis_ctor sc = true ->
  Forall twf (case_fields F mr gr hk n G npar sc) /\ length (case_fields F mr gr hk n G npar sc) = tctor_n sc - npar.
Proof.
  intros n G npar sc IHmks HG Hw Hct. destruct sc as [| | | |r np bt prho fs| |a cargs|]; try discriminate; cbn [case_fields tctor_n].
  - inversion Hw as [| | | |? ? ? ? ? Hp Hfs Hlp Hcp Hfp Hnp Hla| |]; subst.
    destruct (Nat.leb_spec (mr_npars mr r) npar).
    + split; [apply Forall_skipn'; exact Hfs|]. rewrite length_skipn. lia.
    + split.
      * apply Forall_app. split; [|exact Hfs]. apply IHmks; auto.
        -- apply forallb_skipn. exact Hcp.
        -- apply forallb_skipn. exact Hfp.
      * rewrite length_app, length_mkthunks, length_skipn, Hlp. lia.
  - destruct a; try discriminate.
    inversion Hw as [| | | | | |? ? Ha Hc]; subst. split; [apply Forall_skipn'; exact Hc|]. apply length_skipn.
Qed.

Lemma case_fields_dec : forall n G npar sc u1, twf sc -> tis_ctor sc = true -> tdec sc u1 ->
  exists cargs, u1 = mkIApps (Ictor (tctor_r sc)) cargs /\ length cargs = tctor_n sc /\
    tdecs (case_fields F mr gr hk n G npar sc) (skipn npar cargs).
Proof.
  intros n G npar sc u1 Hw Hct Hd. destruct sc as [| | | |r np bt prho fs| |a cargs|]; try discriminate.
  - inversion Hw as [| | | |? ? ? ? ? Hp Hfs Hlp Hcp Hfp Hnp Hla| |]; subst.
    inversion Hd as [| | | | |? ? ? ? ? es ts Hes Hcl Hts| |]; subst.
    eexists. split; [reflexivity|]. cbn [tctor_n tctor_r case_fields].
    split; [rewrite length_app, length_map, Hlp, (tdecs_length _ _ Hts); reflexivity|].
    rewrite skipn_app, length_map, Hlp. destruct (Nat.leb_spec (mr_npars mr r) npar).
    + assert (E : skipn npar (map (dsubst es 0) (tblock_pars (mr_npars mr r) bt)) = [])
        by (apply skipn_all2; rewrite length_map, Hlp; lia).
      rewrite E. cbn [app].
      exact (proj2 (tdecs_split _ _ _ Hts)).
    + replace (npar - mr_npars mr r) with 0 by lia. cbn [skipn]. rewrite skipn_map'.
      apply tdecs_app; [|exact Hts]. apply mkthunks_dec; [exact Hes|]. apply forallb_skipn. exact Hcl.
  - destruct a; try discriminate. inversion Hd as [| | | | | | |? ? ta ts Hta Hts]; subst.
    inversion Hta; subst. eexists. split; [reflexivity|]. cbn [tctor_n tctor_r case_fields].
    split; [symmetry; exact (tdecs_length _ _ Hts)|]. exact (proj2 (tdecs_split _ _ _ Hts)).
Qed.

Lemma map_snd_dctx : forall ctx, map snd (dctx ctx) = map (option_map strip) (map snd ctx).
Proof. intros ctx. unfold dctx. rewrite !map_map. reflexivity. Qed.

Lemma iassum_dctx' : forall ctx, iassum (dctx ctx) = iassum ctx.
Proof. induction ctx as [|[na [b|]] ctx IH]; cbn; auto. Qed.

Lemma ictx_subst_none : forall P cx rf, (forall d, In d cx -> d = None) -> length rf = length cx ->
  ictx_subst P cx rf = rf.
Proof.
  intros P cx; induction cx as [|d cx IH]; intros rf H Hl.
  - destruct rf; [reflexivity|discriminate].
  - rewrite (H d (or_introl eq_refl)). destruct rf as [|a rf]; [discriminate|]. cbn. f_equal.
    apply IH; [intros; apply H; right; assumption|cbn in Hl; lia].
Qed.

Lemma iassum_nolet : forall ctx, has_let ctx = false -> iassum ctx = length ctx.
Proof.
  induction ctx as [|[na [b|]] ctx IH]; intros H; cbn in *; [reflexivity|discriminate|]. f_equal. apply IH. exact H.
Qed.

(** The ι step on the decoded stuck match, and its contractum. *)
Lemma iota_red : forall es ci pars pr brs r cargs ctx b,
  f_iota F = true -> cr_ind (mr_rd mr) r = ci_ind_i ci -> nth_error brs (cr_c (mr_rd mr) r) = Some (ctx, b) ->
  length cargs = ci_npar_i ci + iassum ctx -> forallb (iclosed 0) es = true ->
  switch_closed (length es) ci pars pr brs = true -> iclosed 0 (mkIApps (Ictor r) cargs) = true ->
  length (ictx_subst (map (dsubst es 0) pars) (map (option_map strip) (map snd ctx))
            (List.rev (skipn (ci_npar_i ci) cargs))) = length ctx ->
  R (switch_term es ci pars pr (mkIApps (Ictor r) cargs) brs)
    (dsubst (ictx_subst (map (dsubst es 0) pars) (map (option_map strip) (map snd ctx))
               (List.rev (skipn (ci_npar_i ci) cargs)) ++ es) 0 b).
Proof.
  intros es ci pars pr brs r cargs ctx b Hio Hind Ebr Hl Hes Hsw Hcl HS. apply HR_F, ired_nb_step.
  replace (dsubst _ 0 b) with (iiota (ci_npar_i ci) (map (dsubst es 0) pars) cargs (dctx ctx, dsubst es (length ctx) b)).
  - apply crn_head; [|apply switch_term_closed; assumption].
    unfold switch_term. apply ih_iota; [exact Hio|exact Hind| |].
    + unfold dbrs. rewrite nth_error_map, Ebr. reflexivity.
    + cbn [fst]. rewrite iassum_dctx'. exact Hl.
  - unfold iiota. cbn [fst snd]. rewrite map_snd_dctx. unfold dsubst at 1. rewrite <- HS.
    apply isubst_compose0. exact Hes.
Qed.

Lemma sing_fires_brs : forall F0 gr0 ci brs nidx b, sing_fires F0 gr0 ci brs = Some (nidx, b) -> brs = [([], b)].
Proof.
  intros F0 gr0 ci brs nidx b H. unfold sing_fires in H. destruct (f_iota F0), (ci_rel_i ci); try discriminate.
  destruct (gr_sing gr0 (ci_ind_i ci)); [|discriminate].
  destruct brs as [|[[|] b0] [|]]; try discriminate. injection H as _ <-. reflexivity.
Qed.

Lemma eval_case_row : forall n G ci pars pr c brs env args, all_spec n -> gtab_ok G -> Forall twf env ->
  Forall twf args -> iclosed (length env) (Icase ci pars pr c brs) = true -> ifix_ok (Icase ci pars pr c brs) = true ->
  eval F mr gr hk (S n) G (Icase ci pars pr c brs) env args <> Tbot ->
  eval_post (S n) G (Icase ci pars pr c brs) env args (eval F mr gr hk (S n) G (Icase ci pars pr c brs) env args).
Proof.
  intros n G ci pars pr c brs env args (IHe & IHap & _ & _ & _ & IHmks & IHbc & _) HG Henv Hargs Hc Hf Hne.
  rewrite eval_case_S in Hne |- *.
  destruct (is_bot (force_val (eval F mr gr hk n G c env []))) eqn:Eb; [contradiction|]. apply is_bot_false in Eb.
  pose proof Hc as Hc'. rewrite iclosed_case_scr in Hc'. apply andb_prop in Hc' as [Hsw Hcc].
  pose proof Hf as Hf'. rewrite ifix_ok_case_scr in Hf'. apply andb_prop in Hf' as [Hswf Hfc].
  destruct (IHe G c env [] HG Henv (Forall_nil _) Hcc Hfc (force_val_bot _ Eb)) as [Hw0 Hd0].
  destruct (force_val_ok F dA Ft mr R R_refl _ Hw0 Eb) as (Hwsc & Hnt & Hfd).
  (* the scrutinee's decoding *)
  assert (Hscr : forall es, tdecs env es -> exists u1, tdec (force_val (eval F mr gr hk n G c env [])) u1 /\
             R (dsubst es 0 (Icase ci pars pr c brs)) (switch_term es ci pars pr u1 brs)).
  { intros es Hes. destruct (Hd0 es [] Hes tds_nil) as (u0 & Hu0 & Hr0). cbn [mkIApps] in Hr0.
    destruct (Hfd u0 Hu0) as (u1 & Hu1 & Hr1). exists u1. split; [exact Hu1|].
    rewrite dsubst_case. unfold switch_term. apply R_case_scr. eapply R_trans; eauto. }
  destruct (iota_br F mr ci brs (force_val (eval F mr gr hk n G c env []))) as [[ctx b]|] eqn:Ei.
  - (* ι fires *)
    destruct (iota_br_some _ _ _ _ Ei) as (Hio & Hct & Hind & Ebr & Hn). cbn [fst] in Hn.
    destruct (case_branch_facts _ _ _ _ _ _ _ _ _ Hc Hf Ebr) as (Hpc & Hpf & Hctx & Hctxf & Hcb & Hfb).
    destruct (case_fields_twf n G (ci_npar_i ci) _ IHmks HG Hwsc Hct) as [Hwfs Hlfs].
    rewrite Hn in Hlfs. replace (ci_npar_i ci + iassum ctx - ci_npar_i ci) with (iassum ctx) in Hlfs by lia.
    set (fields := case_fields F mr gr hk n G (ci_npar_i ci) (force_val (eval F mr gr hk n G c env []))) in *.
    (* the environment of the branch body and its decoding *)
    assert (HE : exists E', eval F mr gr hk n G b E' args =
               (if has_let ctx then
                  eval F mr gr hk n G b (bind_ctx F mr gr hk n G (used_mask ctx (fvs 0 b)) (mkthunks F mr gr hk n G pars env) ctx (List.rev fields) ++ env) args
                else eval F mr gr hk n G b (List.rev_append fields env) args) /\
               Forall twf E' /\ length E' = length ctx + length env /\
               forall es u1, tdecs env es -> tdec (force_val (eval F mr gr hk n G c env [])) u1 ->
               exists cargs, u1 = mkIApps (Ictor (tctor_r (force_val (eval F mr gr hk n G c env [])))) cargs /\
                 length cargs = ci_npar_i ci + iassum ctx /\
                 tdecs E' (ictx_subst (map (dsubst es 0) pars) (map (option_map strip) (map snd ctx))
                             (List.rev (skipn (ci_npar_i ci) cargs)) ++ es)).
    { destruct (has_let ctx) eqn:Ehl.
      - assert (Hwp : Forall twf (mkthunks F mr gr hk n G pars env)) by (apply IHmks; auto).
        eexists. split; [reflexivity|]. split; [|split].
        + apply Forall_app. split; [|exact Henv]. apply IHbc; auto.
          * apply Forall_rev. exact Hwfs.
          * rewrite length_rev. exact Hlfs.
          * rewrite length_mkthunks. exact Hctx.
        + rewrite length_app, length_bind_ctx; [reflexivity|]. rewrite length_rev. exact Hlfs.
        + intros es u1 Hes Hu1. destruct (case_fields_dec n G (ci_npar_i ci) _ u1 Hwsc Hct Hu1) as (cargs & -> & Hl & Hfd').
          exists cargs. split; [reflexivity|]. split; [rewrite Hl; exact Hn|].
          apply tdecs_app; [|exact Hes].
          refine (proj2 (bind_ctx_dec F mr gr hk n G _ _ ctx _ (map (dsubst es 0) pars) _ _ _ _ _)).
          * apply mkthunks_dec; assumption.
          * apply tdecs_rev. exact Hfd'.
          * rewrite length_rev. exact Hlfs.
          * rewrite length_mkthunks. exact Hctx.
      - eexists. split; [reflexivity|]. split; [|split].
        + rewrite rev_append_rev. apply Forall_app. split; [apply Forall_rev; exact Hwfs|exact Henv].
        + rewrite rev_append_rev, length_app, length_rev, Hlfs, iassum_nolet by exact Ehl. reflexivity.
        + intros es u1 Hes Hu1. destruct (case_fields_dec n G (ci_npar_i ci) _ u1 Hwsc Hct Hu1) as (cargs & -> & Hl & Hfd').
          exists cargs. split; [reflexivity|]. split; [rewrite Hl; exact Hn|].
          rewrite ictx_subst_none.
          * rewrite rev_append_rev. apply tdecs_app; [apply tdecs_rev; exact Hfd'|exact Hes].
          * intros d Hd. apply in_map_iff in Hd as (d0 & <- & Hdd0).
            rewrite (ILStepCalc.has_let_false ctx Ehl d0 Hdd0). reflexivity.
          * rewrite length_rev, !length_map, length_skipn, Hl, Hn, iassum_nolet by exact Ehl. lia. }
    destruct HE as (E' & EE & HwE & HlE & HdE). rewrite <- EE in Hne |- *.
    assert (HcbE : iclosed (length E') b = true) by (rewrite HlE; exact Hcb).
    destruct (IHe G b E' args HG HwE Hargs HcbE Hfb Hne) as [Hw Hd]. split; [exact Hw|].
    intros es as_ Hes Has. destruct (Hscr es Hes) as (u1 & Hu1 & Hr1).
    destruct (HdE es u1 Hes Hu1) as (cargs & -> & Hl & HdE').
    destruct (Hd _ as_ HdE' Has) as (u & Hu & Hr). exists u. split; [exact Hu|].
    eapply R_trans; [|exact Hr]. apply R_mkIApps_head. eapply R_trans; [exact Hr1|].
    pose proof (tdecs_length _ _ HdE') as HlS. rewrite length_app, HlE, (tdecs_length _ _ Hes) in HlS.
    apply iota_red; auto.
    + exact (tdecs_closed _ _ Hes).
    + rewrite <- (tdecs_length _ _ Hes). exact Hsw.
    + exact (tdec_closed _ _ Hu1).
    + lia.
  - (* ι does not fire: T1 ([FCaseInvert]), or the stuck switch *)
    assert (Hstuck : apply F mr gr hk n G (Taccu (TAswitch ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env) nil) args <> Tbot ->
      eval_post (S n) G (Icase ci pars pr c brs) env args
        (apply F mr gr hk n G (Taccu (TAswitch ci pars pr (force_val (eval F mr gr hk n G c env [])) brs env) nil) args)).
    { intros Hne'. via.
      + constructor; [|constructor]. constructor; auto.
      + intros es Hes. destruct (Hscr es Hes) as (u1 & Hu1 & Hr1). exists (switch_term es ci pars pr u1 brs).
        split; [|exact Hr1]. exact (td_accu _ [] _ [] (tda_switch _ _ _ _ _ _ _ _ Hu1 Hes Hsw) tds_nil). }
    destruct (sing_fires F gr ci brs) as [[nidx b]|] eqn:Es; [|exact (Hstuck Hne)].
    pose proof (sing_fires_brs _ _ _ _ _ _ Es) as ->.
    destruct (case_branch_facts _ _ _ _ _ _ 0 [] b Hc Hf eq_refl) as (_ & _ & _ & _ & Hcb & Hfb).
    (* the branch under the same stack *)
    assert (Hbr : (forall es u1, tdecs env es -> tdec (force_val (eval F mr gr hk n G c env [])) u1 ->
                     R (switch_term es ci pars pr u1 [([], b)]) (dsubst es 0 b)) ->
                  eval F mr gr hk n G b env args <> Tbot ->
                  eval_post (S n) G (Icase ci pars pr c [([], b)]) env args (eval F mr gr hk n G b env args)).
    { intros Hstep Hne'. destruct (IHe G b env args HG Henv Hargs Hcb Hfb Hne') as [Hw Hd]. split; [exact Hw|].
      intros es as_ Hes Has. destruct (Hscr es Hes) as (u1 & Hu1 & Hr1).
      destruct (Hd es as_ Hes Has) as (u & Hu & Hr). exists u. split; [exact Hu|].
      eapply R_trans; [|exact Hr]. apply R_mkIApps_head. eapply R_trans; [exact Hr1|]. apply Hstep; assumption. }
    destruct nidx as [|k].
    + (* no index: no hook *)
      apply Hbr; [|exact Hne]. intros es u1 Hes Hu1. apply KR_sing0.
      * exact Es.
      * exact (tdecs_closed _ _ Hes).
      * rewrite <- (tdecs_length _ _ Hes). exact Hsw.
      * exact (tdec_closed _ _ Hu1).
    + (* with indices: the guard hook *)
      destruct (hk_guard hk n G ci pars pr (force_val (eval F mr gr hk n G c env [])) [([], b)] env) as [[|]|] eqn:Eg.
      * apply Hbr; [|exact Hne]. intros es u1 Hes Hu1.
        exact (KR_guard _ _ _ _ _ _ _ _ _ _ Eg Es HG Hwsc Hnt Henv Hsw es u1 Hes Hu1).
      * exact (Hstuck Hne).
      * exfalso. apply Hne. reflexivity.
Qed.

(** *** The projection row *)

Lemma proj_fires_spec : forall p sc, proj_fires F mr p sc = true ->
  f_proj F p = true /\ tis_ctor sc = true /\ cr_ind (mr_rd mr) (tctor_r sc) = pr_ind (mr_rd mr) p /\
  cr_c (mr_rd mr) (tctor_r sc) = 0.
Proof.
  intros p sc H. unfold proj_fires, ILLazyMachine.trd in H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply gidx_eqb_eq in H3. apply Nat.eqb_eq in H4. auto.
Qed.

Lemma proj_red : forall p r cargs T, f_proj F p = true -> cr_ind (mr_rd mr) r = pr_ind (mr_rd mr) p ->
  cr_c (mr_rd mr) r = 0 -> nth_error cargs (pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) = Some T ->
  iclosed 0 (mkIApps (Ictor r) cargs) = true -> R (Iproj p (mkIApps (Ictor r) cargs)) T.
Proof.
  intros p r cargs T Hp Hi Hc Hn Hcl. apply HR_F, ired_nb_step. apply crn_head; [|exact Hcl].
  apply ih_proj; assumption.
Qed.

Lemma eval_proj_row : forall n G p c env args, all_spec n -> gtab_ok G -> Forall twf env ->
  Forall twf args -> iclosed (length env) (Iproj p c) = true -> ifix_ok (Iproj p c) = true ->
  eval F mr gr hk (S n) G (Iproj p c) env args <> Tbot ->
  eval_post (S n) G (Iproj p c) env args (eval F mr gr hk (S n) G (Iproj p c) env args).
Proof.
  intros n G p c env args (IHe & IHap & _ & _ & IHmk & _) HG Henv Hargs Hc Hf Hne.
  rewrite eval_proj_S in Hne |- *. cbn [iclosed ifix_ok] in Hc, Hf.
  destruct (is_bot (force_val (eval F mr gr hk n G c env []))) eqn:Eb; [contradiction|]. apply is_bot_false in Eb.
  destruct (IHe G c env [] HG Henv (Forall_nil _) Hc Hf (force_val_bot _ Eb)) as [Hw0 Hd0].
  destruct (force_val_ok F dA Ft mr R R_refl _ Hw0 Eb) as (Hwsc & Hnt & Hfd).
  assert (Hscr : forall es, tdecs env es -> exists u1, tdec (force_val (eval F mr gr hk n G c env [])) u1 /\
             R (dsubst es 0 (Iproj p c)) (Iproj p u1)).
  { intros es Hes. destruct (Hd0 es [] Hes tds_nil) as (u0 & Hu0 & Hr0). cbn [mkIApps] in Hr0.
    destruct (Hfd u0 Hu0) as (u1 & Hu1 & Hr1). exists u1. split; [exact Hu1|].
    apply R_proj. eapply R_trans; eauto. }
  set (i := pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p) in *.
  assert (Hstuck : (proj_fires F mr p (force_val (eval F mr gr hk n G c env [])) = true ->
                    tctor_n (force_val (eval F mr gr hk n G c env [])) <= i) ->
    apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) []) args <> Tbot ->
    eval_post (S n) G (Iproj p c) env args
      (apply F mr gr hk n G (Taccu (TAproj p (force_val (eval F mr gr hk n G c env []))) []) args)).
  { intros Hpf Hne'. via.
    - constructor; [|constructor]. constructor; assumption.
    - intros es Hes. destruct (Hscr es Hes) as (u1 & Hu1 & Hr1). exists (Iproj p u1). split; [|exact Hr1].
      exact (td_accu _ [] _ [] (tda_proj _ _ _ Hu1) tds_nil). }
  (* a field: its value decodes to the projected argument *)
  assert (Hfield : forall w, twf w ->
    (forall es u1, tdecs env es -> tdec (force_val (eval F mr gr hk n G c env [])) u1 ->
       exists cargs T, u1 = mkIApps (Ictor (tctor_r (force_val (eval F mr gr hk n G c env [])))) cargs /\
         nth_error cargs i = Some T /\ tdec w T) ->
    proj_fires F mr p (force_val (eval F mr gr hk n G c env [])) = true ->
    apply F mr gr hk n G w args <> Tbot -> eval_post (S n) G (Iproj p c) env args (apply F mr gr hk n G w args)).
  { intros w Hw Hwd Hpf Hne'. via; [exact Hw|]. intros es Hes. destruct (Hscr es Hes) as (u1 & Hu1 & Hr1).
    destruct (Hwd es u1 Hes Hu1) as (cargs & T & -> & ET & HT). exists T. split; [exact HT|].
    eapply R_trans; [exact Hr1|]. destruct (proj_fires_spec _ _ Hpf) as (Hp & _ & Hind & Hc0).
    apply proj_red; auto. exact (tdec_closed _ _ Hu1). }
  destruct (proj_fires F mr p (force_val (eval F mr gr hk n G c env []))) eqn:Epf; [|apply Hstuck; [discriminate|exact Hne]].
  pose proof (proj1 (proj2 (proj_fires_spec _ _ Epf))) as Hct.
  destruct (force_val (eval F mr gr hk n G c env [])) as [| | | |r np bt prho fs| |a cargs|] eqn:Esc; try discriminate.
  - (* a block *)
    inversion Hwsc as [| | | |? ? ? ? ? Hp Hfs Hlp Hcp Hfp Hnp Hla| |]; subst np.
    destruct (i <? mr_npars mr r) eqn:Elt.
    + apply Nat.ltb_lt in Elt. destruct (nth_error (tblock_pars (mr_npars mr r) bt) i) as [q|] eqn:Eq.
      * pose proof (nth_error_In _ _ Eq) as Hin. rewrite forallb_forall in Hcp, Hfp.
        apply Hfield; [apply IHmk; auto| |reflexivity|exact Hne].
        intros es u1 Hes Hu1. inversion Hu1 as [| | | | |? ? ? ? ? es' ts Hes' Hcl Hts| |]; subst.
        eexists; exists (dsubst es' 0 q). split; [reflexivity|]. split.
        -- rewrite nth_error_app1 by (rewrite length_map, Hlp; exact Elt). rewrite nth_error_map, Eq. reflexivity.
        -- apply mkthunk_dec; auto.
      * apply nth_error_None in Eq. lia.
    + apply Nat.ltb_ge in Elt. destruct (nth_error fs (i - mr_npars mr r)) as [w|] eqn:Ew.
      * apply Hfield; [exact (Forall_nth_error _ _ _ _ Hfs Ew)| |reflexivity|exact Hne].
        intros es u1 Hes Hu1. inversion Hu1 as [| | | | |? ? ? ? ? es' ts Hes' Hcl Hts| |]; subst.
        destruct (tdecs_nth _ _ _ _ Hts Ew) as (T & ET & HT).
        eexists; exists T. split; [reflexivity|]. split; [|exact HT].
        rewrite nth_error_app2 by (rewrite length_map, Hlp; exact Elt). rewrite length_map, Hlp. exact ET.
      * apply Hstuck; [|exact Hne]. intros _. cbn [tctor_n]. apply nth_error_None in Ew. lia.
  - (* a constructor accumulator *)
    destruct a; try discriminate. inversion Hwsc as [| | | | | |? ? Ha Hcs]; subst.
    destruct (nth_error cargs i) as [w|] eqn:Ew.
    + apply Hfield; [exact (Forall_nth_error _ _ _ _ Hcs Ew)| |reflexivity|exact Hne].
      intros es u1 Hes Hu1. inversion Hu1 as [| | | | | | |? ? ta ts Hta Hts]; subst. inversion Hta; subst.
      destruct (tdecs_nth _ _ _ _ Hts Ew) as (T & ET & HT). exists ts, T. auto.
    + apply Hstuck; [|exact Hne]. intros _. cbn [tctor_n]. apply nth_error_None in Ew. lia.
Qed.

(** ** 12. The induction *)

Lemma eval_step : forall n, all_spec n -> eval_spec (S n).
Proof.
  intros n IH G t env args HG Henv Hargs Hc Hf Hne.
  destruct t as [i|g|na A B|na A b|na d A b|f a|r|ci pars pr c brs|p c|mfix i|p|p].
  - eapply eval_rel_row; eauto.
  - eapply eval_atom_row; eauto.
  - eapply eval_prod_row; eauto.
  - eapply eval_lam_row; eauto.
  - eapply eval_let_row; eauto.
  - eapply eval_app_row; eauto.
  - eapply eval_ctor_row; eauto.
  - eapply eval_case_row; eauto.
  - eapply eval_proj_row; eauto.
  - eapply eval_fix_row; eauto.
  - eapply eval_thunk_row; eauto.
  - eapply eval_force_row; eauto.
Qed.

Lemma all_spec_S : forall n, all_spec n -> all_spec (S n).
Proof.
  intros n IH. split; [apply eval_step; exact IH|].
  split; [apply apply_step; exact IH|]. split; [apply evargs_step; exact IH|].
  split; [apply evfields_step; exact IH|]. split; [apply mkthunk_step; exact IH|].
  split; [apply mkthunks_step; exact IH|]. split; [apply bind_ctx_step; exact IH|].
  split; [apply grab_step; exact IH|]. split; [apply bind_nest_step; exact IH|].
  split; [apply enter_fix_step; exact IH|]. apply grabrec_step; exact IH.
Qed.

Theorem all_spec_all : forall n, all_spec n.
Proof. induction n as [|n IH]; [exact all_spec_0|exact (all_spec_S n IH)]. Qed.


Theorem keval_sound : forall n G t env args, gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true ->
  eval F mr gr hk n G t env args <> Tbot ->
  twf (eval F mr gr hk n G t env args) /\
  forall es as_, tdecs env es -> tdecs args as_ ->
    exists u, tdec (eval F mr gr hk n G t env args) u /\ R (mkIApps (dsubst es 0 t) as_) u.
Proof. intros n. exact (proj1 (all_spec_all n)). Qed.

Theorem kapply_sound : forall n G v args, gtab_ok G -> twf v -> Forall twf args -> apply F mr gr hk n G v args <> Tbot ->
  twf (apply F mr gr hk n G v args) /\
  forall T as_, tdec v T -> tdecs args as_ ->
    exists u, tdec (apply F mr gr hk n G v args) u /\ R (mkIApps T as_) u.
Proof. intros n. exact (proj1 (proj2 (all_spec_all n))). Qed.

Theorem kforce_val_sound : forall v, twf v -> force_val v <> Tbot ->
  twf (force_val v) /\ (forall og th, force_val v <> Tthunk og th) /\
  forall T, tdec v T -> exists u, tdec (force_val v) u /\ R T u.
Proof.
  intros v Hw Hne. destruct (force_val_ok F dA Ft mr R R_refl v Hw Hne) as (H1 & H2 & H3).
  split; [exact H1|]. split; [apply is_thunk_false; exact H2|exact H3].
Qed.

Theorem kwhnf_sound : forall n G t env, gtab_ok G -> Forall twf env ->
  iclosed (length env) t = true -> ifix_ok t = true ->
  whnf F mr gr hk n G t env <> Tbot ->
  twf (whnf F mr gr hk n G t env) /\ (forall og th, whnf F mr gr hk n G t env <> Tthunk og th) /\
  forall es, tdecs env es -> exists u, tdec (whnf F mr gr hk n G t env) u /\ R (dsubst es 0 t) u.
Proof.
  intros n G t env HG Henv Hc Hf Hne. unfold whnf in *.
  destruct (keval_sound n G t env [] HG Henv (Forall_nil _) Hc Hf (force_val_bot _ Hne)) as [Hw Hd].
  destruct (kforce_val_sound _ Hw Hne) as (Hw' & Hnt & Hfd).
  split; [exact Hw'|]. split; [exact Hnt|].
  intros es Hes. destruct (Hd es [] Hes tds_nil) as (u & Hu & Hr). cbn [mkIApps] in Hr.
  destruct (Hfd u Hu) as (u' & Hu' & Hr'). exists u'. split; [exact Hu'|]. eapply R_trans; eauto.
Qed.

(** The other functions of the mutual block, from the same induction. *)
Corollary kevargs_sound : forall n, evargs_spec n.
Proof. intros n. apply (all_spec_all n). Qed.
Corollary kevfields_sound : forall n, evfields_spec n.
Proof. intros n. apply (all_spec_all n). Qed.
Corollary kmkthunk_sound : forall n, mkthunk_spec n.
Proof. intros n. apply (all_spec_all n). Qed.
Corollary kmkthunks_sound : forall n, mkthunks_spec n.
Proof. intros n. apply (all_spec_all n). Qed.
Corollary kbind_ctx_sound : forall n, bind_ctx_spec n.
Proof. intros n. apply (all_spec_all n). Qed.
Corollary kgrab_sound : forall n, grab_spec n.
Proof. intros n. apply (all_spec_all n). Qed.
Corollary kbind_nest_sound : forall n, bind_nest_spec n.
Proof. intros n. apply (all_spec_all n). Qed.
Corollary kenter_fix_sound : forall n, enter_fix_spec n.
Proof. intros n. apply (all_spec_all n). Qed.
Corollary kgrabrec_sound : forall n, grabrec_spec n.
Proof. intros n. apply (all_spec_all n). Qed.

(** ** 14. The global table *)

(** [HdA]: an atom the table leaves blocked may stand blocked. *)
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.

Lemma ktlink_slot_ok : forall gcode ng mfuel G g, gtab_ok G -> gidx_to_nat g < ng ->
  (f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true) ->
  twf (tlink_slot F mr gr hk gcode mfuel G g) /\ tdec (tlink_slot F mr gr hk gcode mfuel G g) (Iatom g).
Proof.
  intros gcode ng mfuel G g HG Hg Hcode. unfold tlink_slot. destruct (f_delta F g) eqn:Ed.
  - destruct (Hcode eq_refl) as [Hstrip Hsc]. unfold iscoped in Hsc.
    apply andb_prop in Hsc as [Hsc _]. apply andb_prop in Hsc as [Hc Hf].
    split; [|constructor]. apply tw_thunk; [constructor|exact (HFt_d g Ed)|].
    rewrite Thunk.force_delay.
    destruct (is_bot (whnf F mr gr hk (pred mfuel) G (gcode g) [])) eqn:Eb; [left; apply is_bot_true; exact Eb|right].
    apply is_bot_false in Eb.
    destruct (kwhnf_sound (pred mfuel) G (gcode g) [] HG (Forall_nil _) Hc Hf Eb) as (Hw & Hnt & Hd).
    split; [exact Hw|]. split.
    + destruct (whnf F mr gr hk (pred mfuel) G (gcode g) []) eqn:Ew; try reflexivity. exfalso. eapply Hnt; reflexivity.
    + intros T HT. inversion HT; subst. destruct (Hd [] tds_nil) as (u & Hu & Hr).
      exists u. split; [exact Hu|]. eapply R_trans; [|exact Hr].
      apply HR_F, ired_nb_step. unfold dsubst. rewrite isubst_nil, Hstrip. apply crn_head; [apply ih_delta; exact Ed|reflexivity].
  - split.
    + constructor; [constructor; exact (HdA g Ed)|constructor].
    + exact (td_accu (TAid g) [] (Iatom g) [] (tda_id g) tds_nil).
Qed.

Theorem ktlink_ok : forall gcode ng mfuel,
  (forall g, gidx_to_nat g < ng -> f_delta F g = true ->
     strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true) ->
  gtab_ok (tlink F mr gr hk gcode ng mfuel).
Proof.
  intros gcode ng mfuel Hcode. unfold tlink.
  assert (Hgen : forall l G, gtab_ok G -> (forall g, In g l -> gidx_to_nat g < ng) ->
            gtab_ok (fold_left (fun G g => gset G g (tlink_slot F mr gr hk gcode mfuel G g)) l G)).
  { induction l as [|g l IH]; intros G HG Hl; cbn [fold_left]; [exact HG|].
    apply IH; [|intros g' Hg'; apply Hl; right; exact Hg'].
    split.
    - intros g' v Eg. rewrite gget_gset in Eg.
      destruct (Nat.eqb_spec (gidx_to_nat g) (gidx_to_nat g')) as [<-%gidx_to_nat_inj|Hne].
      + injection Eg as <-. apply (ktlink_slot_ok gcode ng); [exact HG|apply Hl; left; reflexivity|].
        apply Hcode. apply Hl. left. reflexivity.
      + exact (proj1 HG g' v Eg).
    - intros g' _ Ed. exact (HdA g' Ed). }
  apply Hgen.
  - split; [intros g v Eg; rewrite gget_leaf in Eg; discriminate|intros g _ Ed; exact (HdA g Ed)].
  - intros g Hg. rewrite gidx_seq_spec in Hg. apply in_map_iff in Hg as (k & <- & Hk).
    apply in_seq in Hk. rewrite gidx_to_of. lia.
Qed.


End Sound.

(** ** 15. The instance without kernel steps (packet M)

    [R := ired (mr_rd mr) glob Ft] (a preorder and a congruence: [ILRed]),
    [gr := gr_none]: [sing_fires] and [quot_pos] read nothing, so the
    kernel hypotheses [KR_sing0], [KR_guard], [KR_quot] are vacuous; at
    [hk_none] the whnf hook never answers ([KR_whnf] vacuous).  These are
    the statements before ARCH-A, the machine at [gr_none]/[hk_none] (the
    engines' instance until ARCH-B; at [gr_none] the hooks are never
    called, [ILLazyMachine.eval_none_hk]); [twf]/[gtab_ok] are
    [ktwf]/[kgtab_ok] at this [R]. *)

Section Theorems.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).
(** WP-V6a (G-mix): every reduction the machine performs, and every
    global thunk it builds, is one at the thunks' flags [Ft]. *)
Hypothesis HFt_d : forall g, f_delta F g = true -> f_delta Ft g = true.
Hypothesis HFt_r : forall t u, ired (mr_rd mr) glob F t u -> ired (mr_rd mr) glob Ft t u.
Local Notation rd := (mr_rd mr).
Local Notation twf := (ILLazyInv.twf F dA Ft mr glob).
Local Notation gtab_ok := (ILLazyInv.gtab_ok F dA Ft mr glob).

(** [HdA]: an atom the table leaves blocked may stand blocked. *)
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.

(** The hypotheses of §4's section at the instance. *)
Local Ltac none_tac :=
  intros;
  first
  [ apply ired_refl | eapply ired_trans; eassumption | apply HFt_r, ired_nb_ired; assumption
  | apply ired_mkIApps_head; assumption | apply ired_app_r; assumption | apply ired_case_scr; assumption
  | apply ired_let_d; assumption | apply ired_prod_l; assumption | apply ired_proj; assumption
  | apply HdA; assumption
  | match goal with H : sing_fires _ gr_none _ _ = _ |- _ => rewrite sing_fires_none in H; discriminate H end
  | match goal with H : hk_whnf hk_none _ _ _ = _ |- _ => cbn in H; discriminate H end
  | match goal with H : quot_pos gr_none _ = _ |- _ => rewrite quot_pos_none in H; discriminate H end ].

Theorem eval_sound : forall n G t env args, gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true ->
  eval F mr gr_none hk_none n G t env args <> Tbot ->
  twf (eval F mr gr_none hk_none n G t env args) /\
  forall es as_, tdecs env es -> tdecs args as_ ->
    exists u, tdec (eval F mr gr_none hk_none n G t env args) u /\ ired rd glob Ft (mkIApps (dsubst es 0 t) as_) u.
Proof.
  intros n G t env args.
  apply (keval_sound F dA Ft mr glob gr_none hk_none (ired rd glob Ft)); none_tac.
Qed.

Theorem apply_sound : forall n G v args, gtab_ok G -> twf v -> Forall twf args ->
  apply F mr gr_none hk_none n G v args <> Tbot ->
  twf (apply F mr gr_none hk_none n G v args) /\
  forall T as_, tdec v T -> tdecs args as_ ->
    exists u, tdec (apply F mr gr_none hk_none n G v args) u /\ ired rd glob Ft (mkIApps T as_) u.
Proof.
  intros n G v args.
  apply (kapply_sound F dA Ft mr glob gr_none hk_none (ired rd glob Ft)); none_tac.
Qed.

Theorem force_val_sound : forall v, twf v -> force_val v <> Tbot ->
  twf (force_val v) /\ (forall og th, force_val v <> Tthunk og th) /\
  forall T, tdec v T -> exists u, tdec (force_val v) u /\ ired rd glob Ft T u.
Proof. apply (kforce_val_sound F dA Ft mr (ired rd glob Ft)); none_tac. Qed.

Theorem whnf_sound : forall n G t env, gtab_ok G -> Forall twf env ->
  iclosed (length env) t = true -> ifix_ok t = true ->
  whnf F mr gr_none hk_none n G t env <> Tbot ->
  twf (whnf F mr gr_none hk_none n G t env) /\ (forall og th, whnf F mr gr_none hk_none n G t env <> Tthunk og th) /\
  forall es, tdecs env es -> exists u, tdec (whnf F mr gr_none hk_none n G t env) u /\ ired rd glob Ft (dsubst es 0 t) u.
Proof.
  intros n G t env.
  apply (kwhnf_sound F dA Ft mr glob gr_none hk_none (ired rd glob Ft)); none_tac.
Qed.

Lemma tlink_slot_ok : forall gcode ng mfuel G g, gtab_ok G -> gidx_to_nat g < ng ->
  (f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true) ->
  twf (tlink_slot F mr gr_none hk_none gcode mfuel G g) /\ tdec (tlink_slot F mr gr_none hk_none gcode mfuel G g) (Iatom g).
Proof.
  intros gcode ng mfuel G g.
  apply (ktlink_slot_ok F dA Ft mr glob gr_none hk_none HFt_d (ired rd glob Ft)); none_tac.
Qed.

Theorem tlink_ok : forall gcode ng mfuel,
  (forall g, gidx_to_nat g < ng -> f_delta F g = true ->
     strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true) ->
  gtab_ok (tlink F mr gr_none hk_none gcode ng mfuel).
Proof.
  intros gcode ng mfuel.
  apply (ktlink_ok F dA Ft mr glob gr_none hk_none HFt_d (ired rd glob Ft)); none_tac.
Qed.

End Theorems.

(** ** 16. The same instance at the non-block fragment (review F1)

    [R := ired_nb (mr_rd mr) glob Ft]: §15's theorems with every chain a
    [cred_nb] chain (no fixpoint block congruence), hence typed by
    [Red1aNb.red1a_nb_typing] once decoded.  Not a new proof: §4's section
    is abstract in [R] and its rows take only [ired_nb] steps ([HR_F]) and
    the six non-block congruences.  [HFt_r] is the flags inclusion at
    [ired_nb]. *)

Section TheoremsNb.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).
(** WP-V6a (G-mix): every reduction the machine performs, and every
    global thunk it builds, is one at the thunks' flags [Ft]. *)
Hypothesis HFt_d : forall g, f_delta F g = true -> f_delta Ft g = true.
Hypothesis HFt_r : forall t u, ired_nb (mr_rd mr) glob F t u -> ired_nb (mr_rd mr) glob Ft t u.
Local Notation rd := (mr_rd mr).
Local Notation twf := (ILLazyInv.twf_nb F dA Ft mr glob).
Local Notation gtab_ok := (ILLazyInv.gtab_ok_nb F dA Ft mr glob).

(** [HdA]: an atom the table leaves blocked may stand blocked. *)
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.

(** The hypotheses of §4's section at the instance. *)
Local Ltac none_tac :=
  intros;
  first
  [ apply ired_nb_refl | eapply ired_nb_trans; eassumption | apply HFt_r; assumption
  | apply ired_nb_mkIApps_head; assumption | apply ired_nb_app_r; assumption | apply ired_nb_case_scr; assumption
  | apply ired_nb_let_d; assumption | apply ired_nb_prod_l; assumption | apply ired_nb_proj; assumption
  | apply HdA; assumption
  | match goal with H : sing_fires _ gr_none _ _ = _ |- _ => rewrite sing_fires_none in H; discriminate H end
  | match goal with H : hk_whnf hk_none _ _ _ = _ |- _ => cbn in H; discriminate H end
  | match goal with H : quot_pos gr_none _ = _ |- _ => rewrite quot_pos_none in H; discriminate H end ].

Theorem eval_sound_nb : forall n G t env args, gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true ->
  eval F mr gr_none hk_none n G t env args <> Tbot ->
  twf (eval F mr gr_none hk_none n G t env args) /\
  forall es as_, tdecs env es -> tdecs args as_ ->
    exists u, tdec (eval F mr gr_none hk_none n G t env args) u /\ ired_nb rd glob Ft (mkIApps (dsubst es 0 t) as_) u.
Proof.
  intros n G t env args.
  apply (keval_sound F dA Ft mr glob gr_none hk_none (ired_nb rd glob Ft)); none_tac.
Qed.

Theorem apply_sound_nb : forall n G v args, gtab_ok G -> twf v -> Forall twf args ->
  apply F mr gr_none hk_none n G v args <> Tbot ->
  twf (apply F mr gr_none hk_none n G v args) /\
  forall T as_, tdec v T -> tdecs args as_ ->
    exists u, tdec (apply F mr gr_none hk_none n G v args) u /\ ired_nb rd glob Ft (mkIApps T as_) u.
Proof.
  intros n G v args.
  apply (kapply_sound F dA Ft mr glob gr_none hk_none (ired_nb rd glob Ft)); none_tac.
Qed.

Theorem force_val_sound_nb : forall v, twf v -> force_val v <> Tbot ->
  twf (force_val v) /\ (forall og th, force_val v <> Tthunk og th) /\
  forall T, tdec v T -> exists u, tdec (force_val v) u /\ ired_nb rd glob Ft T u.
Proof. apply (kforce_val_sound F dA Ft mr (ired_nb rd glob Ft)); none_tac. Qed.

Theorem whnf_sound_nb : forall n G t env, gtab_ok G -> Forall twf env ->
  iclosed (length env) t = true -> ifix_ok t = true ->
  whnf F mr gr_none hk_none n G t env <> Tbot ->
  twf (whnf F mr gr_none hk_none n G t env) /\ (forall og th, whnf F mr gr_none hk_none n G t env <> Tthunk og th) /\
  forall es, tdecs env es -> exists u, tdec (whnf F mr gr_none hk_none n G t env) u /\ ired_nb rd glob Ft (dsubst es 0 t) u.
Proof.
  intros n G t env.
  apply (kwhnf_sound F dA Ft mr glob gr_none hk_none (ired_nb rd glob Ft)); none_tac.
Qed.

Lemma tlink_slot_ok_nb : forall gcode ng mfuel G g, gtab_ok G -> gidx_to_nat g < ng ->
  (f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true) ->
  twf (tlink_slot F mr gr_none hk_none gcode mfuel G g) /\ tdec (tlink_slot F mr gr_none hk_none gcode mfuel G g) (Iatom g).
Proof.
  intros gcode ng mfuel G g.
  apply (ktlink_slot_ok F dA Ft mr glob gr_none hk_none HFt_d (ired_nb rd glob Ft)); none_tac.
Qed.

Theorem tlink_ok_nb : forall gcode ng mfuel,
  (forall g, gidx_to_nat g < ng -> f_delta F g = true ->
     strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true) ->
  gtab_ok (tlink F mr gr_none hk_none gcode ng mfuel).
Proof.
  intros gcode ng mfuel.
  apply (ktlink_ok F dA Ft mr glob gr_none hk_none HFt_d (ired_nb rd glob Ft)); none_tac.
Qed.

End TheoremsNb.
