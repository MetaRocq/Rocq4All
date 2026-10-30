(** * ILLazyMono.v — fuel monotonicity of the tree evaluator and its readback (R7c)

    [tle v v']: [v'] is at least as defined as [v].  [Tbot] is below
    everything; otherwise the same constructor with the same codes,
    indices and bits, and the components related; a thunk is below a
    thunk with the same ghost slot and code over a bigger environment
    whose forced value is bigger (or its own forces to [Tbot];
    [Thunk.force] only: the suspensions are sealed).  Values computed
    at different fuels are not equal (each suspension captures its
    fuel), so the evaluator is monotone up to [tle] ([eval_mono] and its
    mutual companions, one induction on the depth fuel); the readback,
    which returns code, is monotone on the nose ([trb_mono]), hence the
    pipeline ([plazy_lazy_tree_mono], [plazy_lazy_mono_tree]).

    **List elements are bot-strict** ([tles]: a [Tbot] element is below
    [Tbot] only).  With the plain componentwise lift the statement of
    [eval_mono] is false ([eval_mono_loose_false] below): [enter_fix]
    inspects the recursive argument on the stack, and a [Tbot] there
    (neither a thunk nor a constructor: the fixpoint accumulates, a
    value) is below a thunk that forces to [Tbot] (the run fails).  The
    evaluator never stores [Tbot] in a list (every value it stores has
    passed an [is_bot] test, or is a thunk), so the strict lift is the
    one its runs satisfy.

    ARCH-A (packet M merged the former [ILKMono] copy): §5–7 are for the
    machine with kernel steps, the hooks' monotonicity as section
    hypotheses: an answer of a hook at a fuel is its answer at every
    larger fuel on larger inputs ([HK_guard_mono]; for [hk_whnf] up to the
    order, [HK_whnf_mono]), and [hk_whnf] never answers [Tbot]
    ([HK_whnf_nonbot]: a [Some Tbot] at a small fuel would read as a stuck
    node there and a [Quot.mk] spine at a larger one); the statements
    keep their [k] names ([keval_mono] …, [ktlink_mono]); §7b states
    [eval_mono], [apply_mono], [whnf_mono], [tlink_mono] at [gr_none],
    where the hooks are never called. *)

(*  Rocq4All port (WP-A1): the core half.  Sections 8 (the force-mode
    readback [trb_mono], over [ILLazyReadback]) and 9 (the pipeline,
    over [Trans*]) stay in il2; the numbering of the other sections is
    il2's. *)

From Stdlib Require Import List Arith Lia PArith.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode.
From IL2 Require ILLazySound ILLazyInv.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Local Arguments Thunk.force : simpl never.
Local Arguments Thunk.delay : simpl never.
Local Arguments Thunk.pure : simpl never.

(** ** 1. The order *)

Inductive tle : tvalue -> tvalue -> Prop :=
| tle_bot : forall v, tle Tbot v
| tle_clos : forall t rho rho', tles rho rho' -> tle (Tclos t rho) (Tclos t rho')
| tle_pap : forall f f' args args' skip, tle f f' -> tles args args' -> tle (Tpap f args skip) (Tpap f' args' skip)
| tle_fix : forall mfix rho rho' i, tles rho rho' -> tle (Tfix mfix rho i) (Tfix mfix rho' i)
| tle_thunk : forall og p e e' th th', tles e e' -> tle (Thunk.force th) (Thunk.force th') ->
    tle (Tthunk (og, p, e) th) (Tthunk (og, p, e') th')
| tle_block : forall r np bt prho prho' fs fs', tles prho prho' -> tles fs fs' ->
    tle (Tblock r np bt prho fs) (Tblock r np bt prho' fs')
| tle_prod : forall na vA vA' vB vB', tle vA vA' -> tle vB vB' -> tle (Tprod na vA vB) (Tprod na vA' vB')
| tle_accu : forall a a' args args', tle_atom a a' -> tles args args' -> tle (Taccu a args) (Taccu a' args')

with tle_atom : tatom -> tatom -> Prop :=
| tla_id : forall g, tle_atom (TAid g) (TAid g)
| tla_ctor : forall r, tle_atom (TActor r) (TActor r)
| tla_clos : forall v v', tle v v' -> tle_atom (TAclos v) (TAclos v')
| tla_let : forall na d A b rho rho', tles rho rho' -> tle_atom (TAlet na d A b rho) (TAlet na d A b rho')
| tla_fix : forall r r' fp fp', tle r r' -> tle fp fp' -> tle_atom (TAfix r fp) (TAfix r' fp')
| tla_proj : forall p v v', tle v v' -> tle_atom (TAproj p v) (TAproj p v')
| tla_switch : forall ci pars pr v v' brs rho rho', tle v v' -> tles rho rho' ->
    tle_atom (TAswitch ci pars pr v brs rho) (TAswitch ci pars pr v' brs rho')
| tla_app : forall v v', tle v v' -> tle_atom (TAapp v) (TAapp v')

(** list elements: bot-strict (see the header) *)
with tles : list tvalue -> list tvalue -> Prop :=
| tles_nil : tles nil nil
| tles_cons : forall v v' vs vs', tle v v' -> (v = Tbot -> v' = Tbot) -> tles vs vs' -> tles (v :: vs) (v' :: vs').

Scheme tle_ind' := Induction for tle Sort Prop
  with tle_atom_ind' := Induction for tle_atom Sort Prop
  with tles_ind' := Induction for tles Sort Prop.
Combined Scheme tle_mutind from tle_ind', tle_atom_ind', tles_ind'.

(** WP-U7f3h: the tables have the same domain (an atom without slot is
    read as a free variable, so a slot appearing would change the value). *)
Definition gtle (G G' : gtab) : Prop :=
  (forall g v, gget G g = Some v -> exists v', gget G' g = Some v' /\ tle v v') /\
  (forall g, gget G g = None -> gget G' g = None).

(** The thunk clause in the form of the specification. *)
Lemma tle_thunk_iff : forall og p e e' th th',
  tle (Tthunk (og, p, e) th) (Tthunk (og, p, e') th') <->
  tles e e' /\ (Thunk.force th = Tbot \/ tle (Thunk.force th) (Thunk.force th')).
Proof.
  intros og p e e' th th'. split.
  - intros H. inversion H; subst. auto.
  - intros [He [Hb|Hl]]; apply tle_thunk; auto. rewrite Hb. constructor.
Qed.

Lemma tle_thunk_intro : forall og p e e' th th', tles e e' ->
  (Thunk.force th = Tbot \/ tle (Thunk.force th) (Thunk.force th')) ->
  tle (Tthunk (og, p, e) th) (Tthunk (og, p, e') th').
Proof. intros. apply tle_thunk_iff. auto. Qed.

(** ** 2. Basic facts *)

Lemma tle_nonbot : forall v v', tle v v' -> v <> Tbot -> v' <> Tbot.
Proof. intros v v' H Hv; destruct H; congruence. Qed.

Lemma tle_is_bot : forall v v', tle v v' -> is_bot v = false -> is_bot v' = false.
Proof. intros v v' H Hv; destruct H; cbn in *; congruence. Qed.

Lemma tles_length : forall vs vs', tles vs vs' -> length vs = length vs'.
Proof. induction 1; cbn; congruence. Qed.

Lemma tle_force_val : forall v v', tle v v' -> tle (force_val v) (force_val v').
Proof. intros v v' H; destruct H; cbn [force_val]; try (constructor; assumption); auto. Qed.

Lemma tle_trans_mut :
  (forall a b, tle a b -> forall c, tle b c -> tle a c) /\
  (forall a b, tle_atom a b -> forall c, tle_atom b c -> tle_atom a c) /\
  (forall a b, tles a b -> forall c, tles b c -> tles a c).
Proof.
  apply tle_mutind.
  - intros; constructor.
  - intros t rho rho' _ IH c H; inversion H; subst; constructor; auto.
  - intros f f' args args' skip _ IHf _ IHa c H; inversion H; subst; constructor; auto.
  - intros mfix rho rho' i _ IH c H; inversion H; subst; constructor; auto.
  - intros og p e e' th th' _ IHe _ IHf c H. inversion H; subst. constructor; auto.
  - intros r np bt prho prho' fs fs' _ IHp _ IHf c H; inversion H; subst; constructor; auto.
  - intros na vA vA' vB vB' _ IHA _ IHB c H; inversion H; subst; constructor; auto.
  - intros a a' args args' _ IHa _ IHs c H; inversion H; subst; constructor; auto.
  - intros g c H; inversion H; subst; constructor.
  - intros r c H; inversion H; subst; constructor.
  - intros v v' _ IH c H; inversion H; subst; constructor; auto.
  - intros na d A b rho rho' _ IH c H; inversion H; subst; constructor; auto.
  - intros r r' fp fp' _ IHr _ IHf c H; inversion H; subst; constructor; auto.
  - intros p v v' _ IH c H; inversion H; subst; constructor; auto.
  - intros ci pars pr v v' brs rho rho' _ IHv _ IHr c H; inversion H; subst; constructor; auto.
  - intros v v' _ IH c H; inversion H; subst; constructor; auto.
  - intros c H; inversion H; subst; constructor.
  - intros v v' vs vs' _ IH Hb _ IHs c H; inversion H as [|? w ? ws Hw Hb' Hws]; subst.
    constructor; auto.
Qed.

Lemma tle_trans : forall a b c, tle a b -> tle b c -> tle a c.
Proof. intros a b c H1 H2. exact (proj1 tle_trans_mut a b H1 c H2). Qed.

Lemma tle_atom_trans : forall a b c, tle_atom a b -> tle_atom b c -> tle_atom a c.
Proof. intros a b c H1 H2. exact (proj1 (proj2 tle_trans_mut) a b H1 c H2). Qed.

Lemma tles_trans : forall a b c, tles a b -> tles b c -> tles a c.
Proof. intros a b c H1 H2. exact (proj2 (proj2 tle_trans_mut) a b H1 c H2). Qed.

Lemma gtle_trans : forall G1 G2 G3, gtle G1 G2 -> gtle G2 G3 -> gtle G1 G3.
Proof.
  intros G1 G2 G3 H12 H23. split.
  - intros g v Hv. destruct (proj1 H12 _ _ Hv) as (v2 & Hv2 & Hl2).
    destruct (proj1 H23 _ _ Hv2) as (v3 & Hv3 & Hl3). exists v3. split; [exact Hv3|]. eapply tle_trans; eassumption.
  - intros g Hg. exact (proj2 H23 g (proj2 H12 g Hg)).
Qed.

(** The readback's fresh variables are below themselves. *)
Lemma tle_aid : forall g, tle (Taccu (TAid g) nil) (Taccu (TAid g) nil).
Proof. intros g. repeat constructor. Qed.

(** ** 3. Lists *)

Lemma tles_app : forall a a' b b', tles a a' -> tles b b' -> tles (a ++ b) (a' ++ b').
Proof. induction 1; intros; cbn; auto. constructor; auto. Qed.

Lemma tles_rev : forall a a', tles a a' -> tles (List.rev a) (List.rev a').
Proof. induction 1; cbn; [constructor|]. apply tles_app; auto. repeat constructor; auto. Qed.

Lemma tles_rev_append : forall a a' b b', tles a a' -> tles b b' -> tles (List.rev_append a b) (List.rev_append a' b').
Proof. intros a a' b b' H; revert b b'; induction H; intros; cbn; auto. apply IHtles. constructor; auto. Qed.

Lemma tles_skipn : forall k a a', tles a a' -> tles (skipn k a) (skipn k a').
Proof. induction k; intros a a' H; [exact H|]. destruct H; cbn; [constructor|apply IHk; assumption]. Qed.

Lemma tles_firstn : forall k a a', tles a a' -> tles (firstn k a) (firstn k a').
Proof. induction k; intros a a' H; cbn; [constructor|]. destruct H; cbn; constructor; auto. Qed.

Lemma tles_nth : forall i a a', tles a a' ->
  match nth_error a i, nth_error a' i with
  | Some v, Some v' => tle v v' /\ (v = Tbot -> v' = Tbot)
  | None, None => True
  | _, _ => False
  end.
Proof.
  induction i; intros a a' H; destruct H; cbn; auto; try (split; assumption); apply IHi; assumption.
Qed.

Lemma tles_inth : forall i a a', tles a a' ->
  match inth i a, inth i a' with
  | Some v, Some v' => tle v v' /\ (v = Tbot -> v' = Tbot)
  | None, None => True
  | _, _ => False
  end.
Proof.
  induction i; intros a a' H; destruct H; cbn; auto; try (split; assumption); apply IHi; assumption.
Qed.

Lemma tles_treplace : forall r w w' a a', tle w w' -> (w = Tbot -> w' = Tbot) -> tles a a' ->
  tles (treplace r w a) (treplace r w' a').
Proof.
  induction r; intros w w' a a' Hw Hb H; destruct H; cbn; try constructor; auto.
Qed.

Lemma tles_tfix_env_from : forall mfix rho rho' k, tles rho rho' ->
  tles (tfix_env_from mfix rho k) (tfix_env_from mfix rho' k).
Proof.
  induction k; intros H; cbn; auto. constructor; [constructor; exact H|discriminate|auto].
Qed.

Lemma tles_tfix_comps_from : forall mfix rho rho' k, tles rho rho' ->
  tles (tfix_comps_from mfix rho k) (tfix_comps_from mfix rho' k).
Proof.
  induction k; intros H; cbn; [constructor|]. constructor; [constructor; exact H|discriminate|auto].
Qed.

Lemma tles_tblock_env : forall t k env env', tles env env' -> tles (tblock_env t k env) (tblock_env t k env').
Proof. intros. unfold tblock_env. destruct (tpars_closed t k); [constructor|assumption]. Qed.

(** ** 4. Readings agree on related non-bot values *)

Lemma tle_readings : forall sc sc', tle sc sc' -> sc <> Tbot ->
  tis_ctor sc = tis_ctor sc' /\ tctor_r sc = tctor_r sc' /\ tctor_n sc = tctor_n sc'.
Proof.
  intros sc sc' H Hnb; destruct H; cbn; try congruence; auto.
  - rewrite (tles_length _ _ H0). auto.
  - destruct H; cbn; auto. rewrite (tles_length _ _ H0). auto.
Qed.

Lemma tis_ctor_tles_nth : forall r all all', tles all all' ->
  match nth_error all r with Some a => tis_ctor a | None => false end =
  match nth_error all' r with Some a => tis_ctor a | None => false end.
Proof.
  intros r all all' H. pose proof (tles_nth r _ _ H) as Hn.
  destruct (nth_error all r) as [a|], (nth_error all' r) as [a'|]; try contradiction; auto.
  destruct Hn as [Ha Hb]. destruct a; try (apply (tle_readings _ _ Ha); discriminate).
  rewrite Hb; reflexivity.
Qed.

Section Readings.
Variable F : flags.
Variable mr : mreadings.

Lemma iota_br_tle : forall ci brs sc sc', tle sc sc' -> sc <> Tbot -> iota_br F mr ci brs sc = iota_br F mr ci brs sc'.
Proof.
  intros ci brs sc sc' H Hnb. destruct (tle_readings _ _ H Hnb) as (E1 & E2 & E3).
  rewrite !iota_br_eq, E1, E2, E3. reflexivity.
Qed.

Lemma proj_fires_tle : forall p sc sc', tle sc sc' -> sc <> Tbot -> proj_fires F mr p sc = proj_fires F mr p sc'.
Proof.
  intros p sc sc' H Hnb. destruct (tle_readings _ _ H Hnb) as (E1 & E2 & E3).
  unfold proj_fires. rewrite E1, E2. reflexivity.
Qed.

End Readings.

Section KMono.
Variables (F : flags) (mr : mreadings) (gr : grules) (hk : hooks).

Hypothesis HK_guard_mono : forall n n' G G' ci pars pr sc sc' brs env env' b,
  n <= n' -> gtle G G' -> tle sc sc' -> sc <> Tbot -> tles env env' ->
  hk_guard hk n G ci pars pr sc brs env = Some b -> hk_guard hk n' G' ci pars pr sc' brs env' = Some b.
Hypothesis HK_whnf_mono : forall n n' G G' v v' w,
  n <= n' -> gtle G G' -> tle v v' -> (v = Tbot -> v' = Tbot) ->
  hk_whnf hk n G v = Some w -> exists w', hk_whnf hk n' G' v' = Some w' /\ tle w w'.
Hypothesis HK_whnf_nonbot : forall n G v w, hk_whnf hk n G v = Some w -> w <> Tbot.

Lemma quot_pos_tle : forall a a', tle_atom a a' -> quot_pos gr a' = quot_pos gr a.
Proof. intros a a' H. destruct H; reflexivity. Qed.

Lemma quot_mk_arg_tle : forall w w', tle w w' -> w <> Tbot ->
  match quot_mk_arg gr w with
  | Some m3 => exists m3', quot_mk_arg gr w' = Some m3' /\ tle m3 m3' /\ (m3 = Tbot -> m3' = Tbot)
  | None => quot_mk_arg gr w' = None
  end.
Proof.
  intros w w' H Hnb. destruct H as [|? ? ? ?|? ? ? ? ? ? ?|? ? ? ? ?|? ? ? ? ? ? ? ?|? ? ? ? ? ? ? ? ?|? ? ? ? ? ? ?|a a' args args' Ha Hs];
    try reflexivity; [congruence|].
  destruct Ha; try reflexivity.
  destruct Hs as [|x1 x1' l l' _ _ Hs]; [reflexivity|]. destruct Hs as [|x2 x2' l l' _ _ Hs]; [reflexivity|].
  destruct Hs as [|x3 x3' l l' H3 B3 Hs]; [reflexivity|]. destruct Hs as [|x4 x4' l l' _ _ Hs]; [|reflexivity].
  cbn. destruct (gr_quot gr g) as [[| |]|]; try reflexivity. eauto.
Qed.

(** ** 5. Fuel [0] on the left: the bot-thunks *)

Lemma botthunk_le : forall n G p e e', tles e e' -> tle (botthunk p e) (mkthunk F mr gr hk n G p e').
Proof.
  intros n G p e e' He. unfold botthunk. destruct n; [rewrite mkthunk_0; unfold botthunk|rewrite mkthunk_S];
    apply tle_thunk_intro; auto; left; apply Thunk.force_pure.
Qed.

Lemma botthunks_le : forall ps n G e e', tles e e' -> tles (botthunks ps e) (mkthunks F mr gr hk n G ps e').
Proof.
  induction ps as [|p ps IH]; intros n G e e' He; destruct n;
    rewrite ?mkthunks_0, ?mkthunks_S_nil, ?mkthunks_S; cbn; try constructor.
  - rewrite <- (mkthunk_0 F mr gr hk G p e'). apply botthunk_le; auto.
  - discriminate.
  - rewrite <- (mkthunks_0 F mr gr hk G ps e'). apply IH; auto.
  - apply botthunk_le; auto.
  - discriminate.
  - apply IH; auto.
Qed.

Lemma botthunk_le2 : forall (G : gtab) p e e', tles e e' -> tle (botthunk p e) (botthunk p e').
Proof. intros G p e e' H. rewrite <- (mkthunk_0 F mr gr hk G p e'). apply botthunk_le; exact H. Qed.

Lemma bind_ctx_bot_le0 : forall (G : gtab) cx parv parv' rf rf', tles parv parv' -> tles rf rf' ->
  tles (bind_ctx_bot parv cx rf) (bind_ctx_bot parv' cx rf').
Proof.
  intros G; induction cx as [|[na [bd|]] cx IH]; intros parv parv' rf rf' Hp Hr; cbn [bind_ctx_bot]; [constructor| |].
  - constructor; [| |apply IH; auto].
    + apply (botthunk_le2 G). apply tles_app; [apply IH; auto|apply tles_rev; exact Hp].
    + intros Hx; discriminate Hx.
  - destruct Hr; constructor; auto.
Qed.

Lemma bind_ctx_bot_le : forall cx n G mask parv parv' rf rf', tles parv parv' -> tles rf rf' ->
  tles (bind_ctx_bot parv cx rf) (bind_ctx F mr gr hk n G mask parv' cx rf').
Proof.
  induction cx as [|[na [bd|]] cx IH]; intros n G mask parv parv' rf rf' Hp Hr;
    (destruct n as [|n]; [rewrite bind_ctx_0; apply (bind_ctx_bot_le0 G); auto|]).
  - rewrite bind_ctx_S_nil. constructor.
  - rewrite bind_ctx_S_let. cbn [bind_ctx_bot]. constructor; [| |apply IH; auto].
    + destruct (hd false mask); [apply botthunk_le|apply (botthunk_le2 G)];
        (apply tles_app; [|apply tles_rev; exact Hp]); apply IH; auto.
    + intros Hx; discriminate Hx.
  - destruct Hr; [rewrite bind_ctx_S_ass_nil; constructor|]. rewrite bind_ctx_S_ass. cbn [bind_ctx_bot].
    constructor; auto.
Qed.


(** ** 6. The evaluator is monotone (one induction on the left fuel) *)

Definition otles (o o' : option (list tvalue)) : Prop :=
  forall vs, o = Some vs -> exists vs', o' = Some vs' /\ tles vs vs'.


Definition M_eval n n' := forall G G' t env env' args args', gtle G G' -> tles env env' -> tles args args' ->
  tle (eval F mr gr hk n G t env args) (eval F mr gr hk n' G' t env' args').
Definition M_evargs n n' := forall G G' l env env', gtle G G' -> tles env env' ->
  otles (evargs F mr gr hk n G l env) (evargs F mr gr hk n' G' l env').
Definition M_evfields n n' := forall G G' t k env env' acc acc', gtle G G' -> tles env env' -> tles acc acc' ->
  otles (evfields F mr gr hk n G t k env acc) (evfields F mr gr hk n' G' t k env' acc').
Definition M_mkthunk n n' := forall G G' p e e', gtle G G' -> tles e e' ->
  tle (mkthunk F mr gr hk n G p e) (mkthunk F mr gr hk n' G' p e').
Definition M_mkthunks n n' := forall G G' ps e e', gtle G G' -> tles e e' ->
  tles (mkthunks F mr gr hk n G ps e) (mkthunks F mr gr hk n' G' ps e').
Definition M_bind_ctx n n' := forall G G' mask parv parv' cx rf rf', gtle G G' -> tles parv parv' -> tles rf rf' ->
  tles (bind_ctx F mr gr hk n G mask parv cx rf) (bind_ctx F mr gr hk n' G' mask parv' cx rf').
Definition M_apply n n' := forall G G' v v' args args', gtle G G' -> tle v v' -> tles args args' ->
  tle (apply F mr gr hk n G v args) (apply F mr gr hk n' G' v' args').
Definition M_grab n n' := forall G G' fn fn' t rho rho' all all' skip, gtle G G' -> tle fn fn' ->
  tles rho rho' -> tles all all' ->
  tle (grab F mr gr hk n G fn t rho all skip) (grab F mr gr hk n' G' fn' t rho' all' skip).
Definition M_bind_nest n n' := forall G G' fn fn' t env env' rest rest' all all' skip, gtle G G' -> tle fn fn' ->
  tles env env' -> tles rest rest' -> tles all all' ->
  tle (bind_nest F mr gr hk n G fn t env rest all skip) (bind_nest F mr gr hk n' G' fn' t env' rest' all' skip).
Definition M_enter_fix n n' := forall G G' fn fn' mfix rho rho' i all all' skip, gtle G G' -> tle fn fn' ->
  tles rho rho' -> tles all all' ->
  tle (enter_fix F mr gr hk n G fn mfix rho i all skip) (enter_fix F mr gr hk n' G' fn' mfix rho' i all' skip).
Definition M_grabrec n n' := forall G G' fn fn' d rho rho' all all', gtle G G' -> tle fn fn' ->
  tles rho rho' -> tles all all' ->
  tle (grabrec F mr gr hk n G fn d rho all) (grabrec F mr gr hk n' G' fn' d rho' all').

Definition M_all n n' :=
  M_eval n n' /\ M_evargs n n' /\ M_evfields n n' /\ M_mkthunk n n' /\ M_mkthunks n n' /\ M_bind_ctx n n' /\
  M_apply n n' /\ M_grab n n' /\ M_bind_nest n n' /\ M_enter_fix n n' /\ M_grabrec n n'.

Lemma M_zero : forall n', M_all 0 n'.
Proof.
  intros n'. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
  - intros until 3. rewrite eval_0. constructor.
  - intros G G' l env env' _ _ vs. destruct l; rewrite ?evargs_nil, ?evargs_0; [|discriminate]. intros [= <-]. exists nil. split; [|constructor].
    first [reflexivity|apply evargs_nil].
  - intros G G' t k env env' acc acc' _ _ Hacc vs. destruct k; rewrite ?evfields_O, ?evfields_0; [|discriminate]. intros [= <-]. exists acc'.
    split; [|exact Hacc]. first [reflexivity|apply evfields_O].
  - intros G G' p e e' _ He. rewrite (mkthunk_0 F mr gr hk G). apply botthunk_le; exact He.
  - intros G G' ps e e' _ He. rewrite (mkthunks_0 F mr gr hk G). apply botthunks_le; exact He.
  - intros G G' mask parv parv' cx rf rf' _ Hp Hr. rewrite (bind_ctx_0 F mr gr hk G). apply bind_ctx_bot_le; assumption.
  - intros G G' v v' args args' _ Hv Ha. destruct Ha; [rewrite !apply_nil; exact Hv|rewrite apply_0; constructor].
  - unfold M_grab, M_bind_nest, M_enter_fix, M_grabrec; intros. rewrite ?grab_0, ?bind_nest_0, ?enter_fix_0, ?grabrec_0. apply tle_bot.
  - unfold M_grab, M_bind_nest, M_enter_fix, M_grabrec; intros. rewrite ?grab_0, ?bind_nest_0, ?enter_fix_0, ?grabrec_0. apply tle_bot.
  - unfold M_grab, M_bind_nest, M_enter_fix, M_grabrec; intros. rewrite ?grab_0, ?bind_nest_0, ?enter_fix_0, ?grabrec_0. apply tle_bot.
  - unfold M_grab, M_bind_nest, M_enter_fix, M_grabrec; intros. rewrite ?grab_0, ?bind_nest_0, ?enter_fix_0, ?grabrec_0. apply tle_bot.
Qed.

Ltac botcase H :=
  match goal with
  | |- context [is_bot ?x] =>
      let E := fresh "Eb" in
      destruct (is_bot x) eqn:E; [constructor|];
      match goal with |- context [is_bot ?y] => rewrite (tle_is_bot _ _ H E) end
  end.

Lemma is_bot_false : forall v, is_bot v = false -> v <> Tbot.
Proof. intros v E ->. discriminate. Qed.

Lemma nb_imp : forall v v', is_bot v = false -> v = Tbot -> v' = Tbot.
Proof. intros v v' E ->. discriminate. Qed.

Lemma mkthunk_nonbot : forall n G p e, mkthunk F mr gr hk n G p e = Tbot -> False.
Proof. intros [|n] G p e; rewrite ?mkthunk_0, ?mkthunk_S; unfold botthunk; discriminate. Qed.

Lemma M_step : forall n m, n <= m -> M_all n m -> M_all (S n) (S m).
Proof.
  intros n m Hnm (IHe & IHa & IHf & IHt & IHts & IHb & IHap & IHg & IHbn & IHef & IHgr).
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
  (* eval *)
  - intros G G' t env env' args args' HG He Ha.
    destruct t as [i|g|na A B|na A b|na d A b|f a|r|ci pars pr c brs|p c|mfix i|p|p].
    + rewrite !eval_rel_S. pose proof (tles_inth i _ _ He) as Hi.
      destruct (inth i env), (inth i env'); try contradiction; [apply IHap; tauto|constructor].
    + rewrite !eval_atom_S. destruct (gget G g) as [v|] eqn:Eg.
      * destruct (proj1 HG _ _ Eg) as (v' & -> & Hv). apply IHap; auto.
      * rewrite (proj2 HG g Eg). destruct (f_delta F g); [constructor|]. apply IHap; auto. apply tle_aid.
    + rewrite !eval_prod_S.
      pose proof (IHe G G' A env env' nil nil HG He tles_nil) as HA. botcase HA.
      apply IHap; auto. constructor; auto. constructor; auto.
    + rewrite !eval_lam_S. apply IHap; auto. constructor; auto.
    + rewrite !eval_let_S. destruct (f_zeta F).
      * pose proof (IHe G G' d env env' nil nil HG He tles_nil) as HD. botcase HD.
        apply IHe; auto. constructor; [exact HD|apply nb_imp; assumption|exact He].
      * apply IHap; auto. repeat constructor; auto.
    + rewrite !eval_app_S. destruct (ctor_head f) as [r|].
      * destruct (Nat.eqb _ _).
        -- match goal with |- context [evfields F mr gr hk n G ?t ?k env ?acc] =>
             pose proof (IHf G G' t k env env' acc acc HG He tles_nil) as HF;
             destruct (evfields F mr gr hk n G t k env acc) as [fs|]; [|constructor] end.
           destruct (HF _ eq_refl) as (fs' & -> & Hfs). apply IHap; auto.
           constructor; auto. apply tles_tblock_env; auto.
        -- match goal with |- context [evargs F mr gr hk n G ?l env] =>
             pose proof (IHa G G' l env env' HG He) as HA;
             destruct (evargs F mr gr hk n G l env) as [vs|]; [|constructor] end.
           destruct (HA _ eq_refl) as (vs' & -> & Hvs). apply IHe; auto. apply tles_app; auto.
      * pose proof (IHe G G' a env env' nil nil HG He tles_nil) as HA. botcase HA.
        apply IHe; auto. constructor; [exact HA|apply nb_imp; assumption|exact Ha].
    + rewrite !eval_ctor_S. destruct (Nat.eqb _ _); apply IHap; auto; repeat constructor.
    + rewrite !eval_case_S.
      set (sc := force_val (eval F mr gr hk n G c env nil)). set (sc' := force_val (eval F mr gr hk m G' c env' nil)).
      assert (HS : tle sc sc') by (apply tle_force_val, IHe; auto; constructor).
      botcase HS. rewrite (iota_br_tle F mr ci brs sc sc' HS (is_bot_false _ Eb)).
      destruct (iota_br F mr ci brs sc') as [[ctx b]|].
      * assert (Hbr : forall fl fl', tles fl fl' ->
          tle (if has_let ctx then eval F mr gr hk n G b (bind_ctx F mr gr hk n G (used_mask ctx (fvs 0 b)) (mkthunks F mr gr hk n G pars env) ctx (List.rev fl) ++ env) args
               else eval F mr gr hk n G b (List.rev_append fl env) args)
              (if has_let ctx then eval F mr gr hk m G' b (bind_ctx F mr gr hk m G' (used_mask ctx (fvs 0 b)) (mkthunks F mr gr hk m G' pars env') ctx (List.rev fl') ++ env') args'
               else eval F mr gr hk m G' b (List.rev_append fl' env') args')).
        { intros fl fl' Hfl. destruct (has_let ctx); apply IHe; auto.
          - apply tles_app; auto. apply IHb; auto. apply tles_rev; auto.
          - apply tles_rev_append; auto. }
        apply Hbr. unfold case_fields.
        clearbody sc sc'. destruct HS; try discriminate; cbn; try constructor.
        -- destruct (Nat.leb _ _); [apply tles_skipn; auto|]. apply tles_app; auto.
        -- apply tles_skipn; auto.
      * (* T1, or the stuck switch *)
        destruct (sing_fires F gr ci brs) as [[[|k] b]|].
        -- apply IHe; auto.
        -- destruct (hk_guard hk n G ci pars pr sc brs env) as [bg|] eqn:Eg; [|constructor].
           rewrite (HK_guard_mono n m G G' ci pars pr sc sc' brs env env' bg Hnm HG HS (is_bot_false _ Eb) He Eg).
           destruct bg; [apply IHe; auto|]. apply IHap; auto. constructor; [constructor; auto|constructor].
        -- apply IHap; auto. constructor; [constructor; auto|constructor].
    + rewrite !eval_proj_S.
      set (sc := force_val (eval F mr gr hk n G c env nil)). set (sc' := force_val (eval F mr gr hk m G' c env' nil)).
      assert (HS : tle sc sc') by (apply tle_force_val, IHe; auto; constructor).
      botcase HS. rewrite (proj_fires_tle F mr p sc sc' HS (is_bot_false _ Eb)).
      destruct (proj_fires F mr p sc').
      * clearbody sc sc'. pose proof HS as HS0. revert HS0. destruct HS; intros HS0; try discriminate;
          try (apply IHap; auto; constructor; [constructor; exact HS0|constructor]).
        -- destruct (Nat.ltb _ _).
           ++ destruct (nth_error _ _) as [q|].
              ** apply IHap; auto; apply IHt; auto.
              ** apply IHap; auto; constructor; [constructor; exact HS0|constructor].
           ++ match goal with |- context [nth_error fs ?i] =>
                pose proof (tles_nth i _ _ H0) as Hn; destruct (nth_error fs i), (nth_error fs' i) end;
                try contradiction; apply IHap; auto; [tauto|].
              constructor; [constructor; exact HS0|constructor].
        -- match goal with |- context [nth_error args0 ?i] =>
             pose proof (tles_nth i _ _ H0) as Hn; destruct (nth_error args0 i), (nth_error args'0 i) end;
             try contradiction; apply IHap; auto; [tauto|].
           constructor; [constructor; exact HS0|constructor].
      * apply IHap; auto. constructor; [constructor; auto|constructor].
    + rewrite !eval_fix_S. apply IHap; auto. constructor; auto.
    + rewrite !eval_thunk_S. apply IHap; auto; apply IHt; auto.
    + rewrite !eval_force_S. apply IHap; auto; apply tle_force_val, IHe; auto; constructor.
  (* evargs *)
  - intros G G' l env env' HG He vs. destruct l as [|a l].
    + rewrite evargs_nil. intros [= <-]. exists nil. split; [apply evargs_nil|constructor].
    + rewrite !evargs_S. pose proof (IHe G G' a env env' nil nil HG He tles_nil) as HA.
      destruct (is_bot (eval F mr gr hk n G a env nil)) eqn:Eb; [discriminate|]. rewrite (tle_is_bot _ _ HA Eb).
      pose proof (IHa G G' l env env' HG He) as Hl. destruct (evargs F mr gr hk n G l env) as [vs0|]; [|discriminate].
      intros [= <-]. destruct (Hl vs0 eq_refl) as (vs0' & -> & Hvs). eexists; split; [reflexivity|].
      constructor; auto. apply nb_imp; auto.
  (* evfields *)
  - intros G G' t k env env' acc acc' HG He Hacc vs. destruct k.
    + rewrite !evfields_O. intros [= <-]. eauto.
    + rewrite !evfields_S. destruct t; try (intros Hx; discriminate Hx).
      pose proof (IHe G G' t2 env env' nil nil HG He tles_nil) as HA.
      destruct (is_bot (eval F mr gr hk n G t2 env nil)) eqn:Eb; [intros Hx; discriminate Hx|]. rewrite (tle_is_bot _ _ HA Eb).
      apply IHf; auto. constructor; auto. apply nb_imp; auto.
  (* mkthunk *)
  - intros G G' p e e' HG He. rewrite !mkthunk_S. apply tle_thunk; auto.
    rewrite !Thunk.force_delay. apply tle_force_val, IHe; auto. constructor.
  (* mkthunks *)
  - intros G G' ps e e' HG He. destruct ps; [rewrite !mkthunks_S_nil; constructor|]. rewrite !mkthunks_S. constructor.
    + apply IHt; auto.
    + intros Hx. exfalso. eapply mkthunk_nonbot; exact Hx.
    + apply IHts; auto.
  (* bind_ctx *)
  - intros G G' mask parv parv' cx rf rf' HG Hp Hr. destruct cx as [|[na [bd|]] cx].
    + rewrite !bind_ctx_S_nil. constructor.
    + rewrite !bind_ctx_S_let. constructor.
      * destruct (hd false mask); [apply IHt; auto|apply (botthunk_le2 G)];
          apply tles_app; [apply IHb; auto|apply tles_rev; auto| apply IHb; auto|apply tles_rev; auto].
      * destruct (hd false mask); [|discriminate]. intros Hx. exfalso. eapply mkthunk_nonbot; exact Hx.
      * apply IHb; auto.
    + destruct Hr; [rewrite !bind_ctx_S_ass_nil; constructor|]. rewrite !bind_ctx_S_ass. constructor; auto.
  (* apply *)
  - intros G G' v v' args args' HG Hv Ha. destruct Ha as [|a a' args args' Haa Hab Has]; [rewrite !apply_nil; exact Hv|].
    rewrite !apply_S.
    assert (Hall : tles (a :: args) (a' :: args')) by (constructor; auto).
    destruct Hv as [v'|t rho rho' Hr|f f' pargs pargs' skip Hf Hp|mfix rho rho' i Hr|og p e e' th th' He Hth
                   |r np bt prho prho' fs fs' Hp Hf|na vA vA' vB vB' HA HB|a0 a0' old old' Hat Ho].
    + constructor.
    + apply IHg; auto. constructor; auto.
    + destruct Hf as [f'|t rho rho' Hr|? ? ? ? ? ? ?|mfix rho rho' i Hr|? ? ? ? ? ? ? ?|? ? ? ? ? ? ? ? ?
                     |? ? ? ? ? ? ?|? ? ? ? ? ?].
      * constructor.
      * destruct skip; [apply IHe|apply IHg]; auto; try apply tles_app; auto. constructor; auto.
      * constructor.
      * apply IHef; auto; [constructor; auto|apply tles_app; auto].
      * constructor.
      * constructor.
      * constructor.
      * constructor.
    + apply IHef; auto. constructor; auto.
    + apply IHap; auto.
    + constructor; [constructor|]. apply tles_app; [apply IHts; auto|apply tles_app; auto].
    + constructor; [constructor; constructor; auto|auto].
    + (* accumulator: T2, or it grows *)
      rewrite (quot_pos_tle _ _ Hat).
      assert (HA : tles (old ++ a :: args) (old' ++ a' :: args')) by (apply tles_app; auto).
      assert (Hstuck : tle (Taccu a0 (old ++ a :: args)) (Taccu a0' (old' ++ a' :: args'))) by (constructor; auto).
      destruct (quot_pos gr a0) as [p|]; [|exact Hstuck].
      pose proof (tles_nth p _ _ HA) as Hp. pose proof (tles_nth 3 _ _ HA) as H3.
      destruct (nth_error (old ++ a :: args) p) as [node|], (nth_error (old' ++ a' :: args') p) as [node'|];
        try contradiction; [|exact Hstuck].
      destruct (nth_error (old ++ a :: args) 3) as [fn|], (nth_error (old' ++ a' :: args') 3) as [fn'|];
        try contradiction; [|exact Hstuck].
      destruct (hk_whnf hk n G node) as [w|] eqn:Ew; [|constructor].
      destruct Hp as [Hn Hnb].
      destruct (HK_whnf_mono n m G G' node node' w Hnm HG Hn Hnb Ew) as (w' & -> & Hw).
      pose proof (quot_mk_arg_tle w w' Hw (HK_whnf_nonbot _ _ _ _ Ew)) as Hq.
      destruct (quot_mk_arg gr w) as [m3|]; [|rewrite Hq; exact Hstuck].
      destruct Hq as (m3' & -> & Hm & Hmb). destruct H3 as [Hf Hfb].
      apply IHap; auto. constructor; auto. apply tles_skipn; auto.
  (* grab *)
  - intros G G' fn fn' t rho rho' all all' skip HG Hf Hr Ha. rewrite !grab_S.
    destruct t; try (apply IHe; auto).
    destruct (f_beta F); [apply IHbn; auto|constructor; [constructor; auto|auto]].
  (* bind_nest *)
  - intros G G' fn fn' t env env' rest rest' all all' skip HG Hf He Hr Ha. rewrite !bind_nest_S.
    destruct t; try (apply IHe; auto).
    destruct Hr; [constructor; auto|]. apply IHbn; auto. constructor; auto.
  (* enter_fix *)
  - intros G G' fn fn' mfix rho rho' i all all' skip HG Hf Hr Ha. rewrite !enter_fix_S.
    destruct (nth_error mfix i) as [dd|]; [|constructor]. destruct skip.
    + apply IHg; auto. apply tles_tfix_env_from; auto.
    + rewrite <- (tles_length _ _ Ha). destruct (f_fix F && fd_rel_ok _ && _).
      * pose proof (tles_nth (fd_rarg dd) _ _ Ha) as Hn.
        destruct (nth_error all _) as [w|], (nth_error all' _) as [w'|]; try contradiction; [|constructor].
        destruct Hn as [Hw Hb]. revert Hb; destruct Hw as [| | | |og p e e' th th' Hee Hth| | |]; intros Hb;
          try (apply IHgr; auto; apply tles_tfix_env_from; auto).
        -- rewrite (Hb eq_refl). apply IHgr; auto. apply tles_tfix_env_from; auto.
        -- botcase Hth. apply IHgr; auto; [apply tles_tfix_env_from; auto|].
           apply tles_treplace; auto. apply nb_imp; auto.
      * apply IHgr; auto. apply tles_tfix_env_from; auto.
  (* grabrec *)
  - intros G G' fn fn' d rho rho' all all' HG Hf Hr Ha. rewrite !grabrec_S.
    rewrite <- (tles_length _ _ Ha), (tis_ctor_tles_nth _ _ _ Ha).
    destruct (f_fix F && fd_rel_ok _ && _ && _).
    + destruct (f_beta F || _); [apply IHg; auto|]. constructor; [constructor; constructor; auto|auto].
    + destruct (Nat.leb _ _); [constructor; auto|].
      pose proof (tles_nth (fd_rarg d) _ _ Ha) as Hn.
      destruct (nth_error all _), (nth_error all' _); try contradiction; [|constructor].
      constructor; [|apply tles_skipn; auto]. constructor; [tauto|]. constructor; auto. apply tles_firstn; auto.
Qed.

Lemma M_all_le : forall n n', n <= n' -> M_all n n'.
Proof.
  induction n; intros n' Hle; [apply M_zero|]. destruct n' as [|m]; [lia|]. apply M_step; [lia|]. apply IHn. lia.
Qed.


(** ** 7. The statements *)


Theorem keval_mono : forall n n' G G' t env env' args args', n <= n' -> gtle G G' -> tles env env' -> tles args args' ->
  tle (eval F mr gr hk n G t env args) (eval F mr gr hk n' G' t env' args').
Proof. intros n n' G G' t env env' args args' Hn. apply (M_all_le n n' Hn). Qed.

Theorem kevargs_mono : forall n n' G G' l env env' vs, n <= n' -> gtle G G' -> tles env env' ->
  evargs F mr gr hk n G l env = Some vs -> exists vs', evargs F mr gr hk n' G' l env' = Some vs' /\ tles vs vs'.
Proof. intros n n' G G' l env env' vs Hn HG He. apply (M_all_le n n' Hn); assumption. Qed.

Theorem kevfields_mono : forall n n' G G' t k env env' acc acc' vs, n <= n' -> gtle G G' -> tles env env' ->
  tles acc acc' -> evfields F mr gr hk n G t k env acc = Some vs ->
  exists vs', evfields F mr gr hk n' G' t k env' acc' = Some vs' /\ tles vs vs'.
Proof. intros n n' G G' t k env env' acc acc' vs Hn HG He Ha. apply (M_all_le n n' Hn); assumption. Qed.

Theorem kmkthunk_mono : forall n n' G G' p e e', n <= n' -> gtle G G' -> tles e e' ->
  tle (mkthunk F mr gr hk n G p e) (mkthunk F mr gr hk n' G' p e').
Proof. intros n n' G G' p e e' Hn. apply (M_all_le n n' Hn). Qed.

Theorem kmkthunks_mono : forall n n' G G' ps e e', n <= n' -> gtle G G' -> tles e e' ->
  tles (mkthunks F mr gr hk n G ps e) (mkthunks F mr gr hk n' G' ps e').
Proof. intros n n' G G' ps e e' Hn. apply (M_all_le n n' Hn). Qed.

Theorem kbind_ctx_mono : forall n n' G G' mask parv parv' cx rf rf', n <= n' -> gtle G G' -> tles parv parv' ->
  tles rf rf' -> tles (bind_ctx F mr gr hk n G mask parv cx rf) (bind_ctx F mr gr hk n' G' mask parv' cx rf').
Proof. intros n n' G G' mask parv parv' cx rf rf' Hn. apply (M_all_le n n' Hn). Qed.

Theorem kapply_mono : forall n n' G G' v v' args args', n <= n' -> gtle G G' -> tle v v' -> tles args args' ->
  tle (apply F mr gr hk n G v args) (apply F mr gr hk n' G' v' args').
Proof. intros n n' G G' v v' args args' Hn. apply (M_all_le n n' Hn). Qed.

Theorem kgrab_mono : forall n n' G G' fn fn' t rho rho' all all' skip, n <= n' -> gtle G G' -> tle fn fn' ->
  tles rho rho' -> tles all all' ->
  tle (grab F mr gr hk n G fn t rho all skip) (grab F mr gr hk n' G' fn' t rho' all' skip).
Proof. intros n n' G G' fn fn' t rho rho' all all' skip Hn. apply (M_all_le n n' Hn). Qed.

Theorem kbind_nest_mono : forall n n' G G' fn fn' t env env' rest rest' all all' skip, n <= n' -> gtle G G' ->
  tle fn fn' -> tles env env' -> tles rest rest' -> tles all all' ->
  tle (bind_nest F mr gr hk n G fn t env rest all skip) (bind_nest F mr gr hk n' G' fn' t env' rest' all' skip).
Proof. intros n n' G G' fn fn' t env env' rest rest' all all' skip Hn. apply (M_all_le n n' Hn). Qed.

Theorem kenter_fix_mono : forall n n' G G' fn fn' mfix rho rho' i all all' skip, n <= n' -> gtle G G' ->
  tle fn fn' -> tles rho rho' -> tles all all' ->
  tle (enter_fix F mr gr hk n G fn mfix rho i all skip) (enter_fix F mr gr hk n' G' fn' mfix rho' i all' skip).
Proof. intros n n' G G' fn fn' mfix rho rho' i all all' skip Hn. apply (M_all_le n n' Hn). Qed.

Theorem kgrabrec_mono : forall n n' G G' fn fn' d rho rho' all all', n <= n' -> gtle G G' -> tle fn fn' ->
  tles rho rho' -> tles all all' ->
  tle (grabrec F mr gr hk n G fn d rho all) (grabrec F mr gr hk n' G' fn' d rho' all').
Proof. intros n n' G G' fn fn' d rho rho' all all' Hn. apply (M_all_le n n' Hn). Qed.

Theorem kforce_val_mono : forall v v', tle v v' -> tle (force_val v) (force_val v').
Proof. exact tle_force_val. Qed.

Theorem kwhnf_mono : forall n n' G G' t env env', n <= n' -> gtle G G' -> tles env env' ->
  tle (whnf F mr gr hk n G t env) (whnf F mr gr hk n' G' t env').
Proof.
  intros n n' G G' t env env' Hn HG He. unfold whnf. apply kforce_val_mono, keval_mono; auto. constructor.
Qed.

Lemma ktlink_slot_mono : forall gcode m m' G G' g, m <= m' -> gtle G G' ->
  tle (tlink_slot F mr gr hk gcode m G g) (tlink_slot F mr gr hk gcode m' G' g).
Proof.
  intros gcode m m' G G' g Hm HG. unfold tlink_slot. destruct (f_delta F g).
  - apply tle_thunk; [constructor|]. rewrite !Thunk.force_delay. apply kwhnf_mono; [lia|exact HG|constructor].
  - apply tle_aid.
Qed.

Lemma gtle_gset : forall G G' g v v', gtle G G' -> tle v v' -> gtle (gset G g v) (gset G' g v').
Proof.
  intros G G' g v v' HG Hv. split; intros g'; rewrite !ILLazyInv.gget_gset; destruct (Nat.eqb (gidx_to_nat g) (gidx_to_nat g')).
  - intros w [= <-]. eauto.
  - apply HG.
  - discriminate.
  - apply HG.
Qed.

Theorem ktlink_mono : forall gcode ng m m', m <= m' -> gtle (tlink F mr gr hk gcode ng m) (tlink F mr gr hk gcode ng m').
Proof.
  intros gcode ng m m' Hm. unfold tlink.
  assert (H : forall l G G', gtle G G' ->
    gtle (fold_left (fun G g => gset G g (tlink_slot F mr gr hk gcode m G g)) l G)
         (fold_left (fun G g => gset G g (tlink_slot F mr gr hk gcode m' G g)) l G')).
  { induction l as [|g l IH]; intros G G' HG; cbn [fold_left]; [exact HG|].
    apply IH. apply gtle_gset; [exact HG|]. apply ktlink_slot_mono; auto. }
  apply H. split; [intros g v Hv; rewrite ILLazyInv.gget_leaf in Hv; discriminate|intros g _; apply ILLazyInv.gget_leaf].
Qed.

End KMono.

(** ** 7b. Without kernel steps (packet M)

    At [gr_none]/[hk_none] the hooks' hypotheses are vacuous: the
    statements before ARCH-A, the engines' instance until ARCH-B. *)

Section MonoNone.
Variable F : flags.
Variable mr : mreadings.

Local Ltac none_tac :=
  intros;
  match goal with
  | H : hk_guard hk_none _ _ _ _ _ _ _ _ = _ |- _ => cbn in H; discriminate H
  | H : hk_whnf hk_none _ _ _ = _ |- _ => cbn in H; discriminate H
  end.

Theorem eval_mono : forall n n' G G' t env env' args args', n <= n' -> gtle G G' -> tles env env' -> tles args args' ->
  tle (eval F mr gr_none hk_none n G t env args) (eval F mr gr_none hk_none n' G' t env' args').
Proof.
  intros.
  apply (keval_mono F mr gr_none hk_none); auto; none_tac.
Qed.

Theorem apply_mono : forall n n' G G' v v' args args', n <= n' -> gtle G G' -> tle v v' -> tles args args' ->
  tle (apply F mr gr_none hk_none n G v args) (apply F mr gr_none hk_none n' G' v' args').
Proof.
  intros.
  apply (kapply_mono F mr gr_none hk_none); auto; none_tac.
Qed.

Theorem whnf_mono : forall n n' G G' t env env', n <= n' -> gtle G G' -> tles env env' ->
  tle (whnf F mr gr_none hk_none n G t env) (whnf F mr gr_none hk_none n' G' t env').
Proof.
  intros.
  apply (kwhnf_mono F mr gr_none hk_none); auto; none_tac.
Qed.

Theorem tlink_mono : forall gcode ng m m', m <= m' ->
  gtle (tlink F mr gr_none hk_none gcode ng m) (tlink F mr gr_none hk_none gcode ng m').
Proof.
  intros.
  apply (ktlink_mono F mr gr_none hk_none); auto; none_tac.
Qed.

End MonoNone.

(** ** 10. Decodings along the order *)

Lemma tdec_nonbot : forall v T, tdec v T -> v <> Tbot.
Proof. intros v T H; destruct H; discriminate. Qed.

Local Ltac lenrw x := match goal with Hl : tles x _, Hc : context [length x] |- _ => rewrite (tles_length _ _ Hl) in Hc end.

Lemma tle_tdec_mut :
  (forall v T, tdec v T -> forall v', tle v v' -> tdec v' T) /\
  (forall a T, tdec_atom a T -> forall a', tle_atom a a' -> tdec_atom a' T) /\
  (forall vs ts, tdecs vs ts -> forall vs', tles vs vs' -> tdecs vs' ts).
Proof.
  apply tdec_mutind.
  - intros t rho es Hd IH Hc Hl v' H. inversion H; subst. lenrw rho.
    constructor; auto.
  - intros f args skip tf ts _ IHf _ IHa v' H. inversion H; subst. constructor; auto.
  - intros mfix rho i es Hd IH Hc Hi v' H. inversion H; subst. lenrw rho.
    constructor; auto.
  - intros p e th es Hd IH Hc v' H. inversion H; subst. lenrw e.
    constructor; auto.
  - intros g p e th v' H. inversion H; subst. constructor.
  - intros r np bt prho fs es ts Hd IH Hc _ IHf v' H. inversion H; subst.
    lenrw prho. constructor; auto.
  - intros na vA vB tA na' A' B' _ IHA _ IHB v' H. inversion H; subst. econstructor; eauto.
  - intros a args ta ts _ IHa _ IHs v' H. inversion H; subst. constructor; auto.
  - intros g a' H. inversion H; subst. constructor.
  - intros r a' H. inversion H; subst. constructor.
  - intros v t _ IH a' H. inversion H; subst. constructor; auto.
  - intros na d A b rho es Hd IH Hc a' H. inversion H; subst. lenrw rho.
    constructor; auto.
  - intros r fp tr tfp _ IHr _ IHf a' H. inversion H; subst. constructor; auto.
  - intros p v t _ IH a' H. inversion H; subst. constructor; auto.
  - intros ci pars pr v brs rho tv es _ IHv Hd IH Hc a' H. inversion H; subst.
    lenrw rho. constructor; auto.
  - intros v t _ IH a' H. inversion H; subst. constructor; auto.
  - intros vs' H. inversion H; subst. constructor.
  - intros v vs t ts _ IH _ IHs vs' H. inversion H; subst. constructor; auto.
Qed.

Theorem tle_tdec : forall v v' T, tle v v' -> v <> Tbot -> tdec v T -> tdec v' T.
Proof. intros v v' T H _ D. exact (proj1 tle_tdec_mut v T D v' H). Qed.

Theorem tle_tdec_atom : forall a a' T, tle_atom a a' -> tdec_atom a T -> tdec_atom a' T.
Proof. intros a a' T H D. exact (proj1 (proj2 tle_tdec_mut) a T D a' H). Qed.

Theorem tles_tdecs : forall vs vs' ts, tles vs vs' -> tdecs vs ts -> tdecs vs' ts.
Proof. intros vs vs' ts H D. exact (proj2 (proj2 tle_tdec_mut) vs ts D vs' H). Qed.

(** ** 11. The plain componentwise lift is refuted

    With [Forall2 tle] for the environments and stacks, [eval_mono] is
    false: a fixpoint (fix on, a relevant recursive binder: FixRel) applied to a stack holding [Tbot] at its
    recursive argument accumulates (the argument is neither a thunk nor
    a constructor), and applied to a stack holding a thunk that forces to
    [Tbot] there fails. *)

Definition cex_flags : flags :=
  {| f_beta := true; f_zeta := true; f_iota := true; f_fix := true;
     f_delta := fun _ => false; f_proj := fun _ => false |}.
Definition cex_mr : mreadings :=
  {| mr_rd := {| cr_ind := fun _ => gidx_first; cr_c := fun _ => 0; pr_ind := fun _ => gidx_first; pr_npars := fun _ => 0;
                 pr_arg := fun _ => 0 |};
     mr_shape := fun _ => (0, 0) |}.
Definition cex_na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition cex_mfix : list (aname * il * nat * il) := [(cex_na, Iprod cex_na (Irel 0) (Irel 0), 0, Irel 0)].

Lemma cex_left : eval cex_flags cex_mr gr_none hk_none 4 PLeaf (Ifix cex_mfix 0) nil [Tbot] =
  Taccu (TAfix Tbot (Tpap (Tfix cex_mfix nil 0) nil true)) nil.
Proof. rewrite eval_def, run_def. reflexivity. Qed.

Lemma cex_right : eval cex_flags cex_mr gr_none hk_none 4 PLeaf (Ifix cex_mfix 0) nil [botthunk (Irel 0) nil] = Tbot.
Proof. rewrite eval_def, run_def. reflexivity. Qed.

Theorem eval_mono_loose_false : ~ (forall F mr n n' G G' t env env' args args', n <= n' -> gtle G G' ->
  Forall2 tle env env' -> Forall2 tle args args' ->
  tle (eval F mr gr_none hk_none n G t env args) (eval F mr gr_none hk_none n' G' t env' args')).
Proof.
  intros H. specialize (H cex_flags cex_mr 4 4 PLeaf PLeaf (Ifix cex_mfix 0) nil nil [Tbot] [botthunk (Irel 0) nil]).
  rewrite cex_left, cex_right in H.
  assert (HG : gtle PLeaf PLeaf) by (split; [intros g v Hv; rewrite ILLazyInv.gget_leaf in Hv; discriminate|intros g _; apply ILLazyInv.gget_leaf]).
  specialize (H (le_n 4) HG (Forall2_nil _) (Forall2_cons _ _ (tle_bot _) (Forall2_nil _))).
  inversion H.
Qed.
