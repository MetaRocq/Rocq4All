(** * ILLazyTerm.v — the tree evaluator halts on strongly normalising configurations (R7c)

    For large enough fuels the evaluator [ILLazyMachine.eval] returns a
    value on every configuration whose decoding is strongly normalising
    for [cred F] ([eval_halts], [halts_family]).

    - **Goodness** ([hh Gt k]): every *relevant* suspension of a value
      halts.  A local thunk forces to a good non-[Tbot] value; a global
      thunk is literally a slot of the table [Gt] (it forces once the
      table's fuel is large enough: the proof knows it at δ points only);
      a closure (fixpoint, block parameters, let or switch accumulator) is
      good at the free variables of its code ([fvs]) only: a let binder
      of a branch context the body does not use is bound to a thunk that
      is never forced and need not halt.
    - **Families**: inputs are indexed by the fuel [n] of the call and the
      fuel [M] of the table ([Gk k M = tlink … k M]), monotone for the
      abstract order [tle] (so that their decodings are fixed), good from
      some index on.  A continuation "evaluate a sub-configuration, then go
      on with its value" is a family again, re-indexed by the fuel.
    - **The statement** ([Pall T]): for every family of configurations of
      every function of the mutual block whose decoding is [T], there is
      [h] such that for all [n, M >= h] the result is not [Tbot] and good
      (for [eval], also its forced value).  By well-founded induction on
      [T] for [olt] ([ILLazyOrd]: reducts and immediate subterms), and at a
      fixed [T] by the order of the functions (bind_nest on a λ, grab on a
      λ, grabrec, enter_fix, apply, eval by induction on the code, then
      grab and bind_nest on other code).
    - **δ**: forcing slot [g] of [Gk k M] runs [gcode g] over the prefix
      table [Gk g M]; its decoding [glob g] is below the current one, so
      the induction hypothesis at [k := g] bounds the table fuel.

    - **G-mix** (§2.9, WP-U7f3m): the machine runs at [F], the values'
      thunks at [Ft] ([HFt_d], [HFt_k]: a machine step is a kernel step at [Ft]);
      the invariant, the reduction and the order are at [Ft].  Goodness
      is [hh2 G Gt k] over the machine table [Gk k M] and a thunk table
      [Gt M] (another run's global thunks, good by [Gt_slots]); the old
      [hh] is [hh2] with [Gt := PLeaf] ([hh2_leaf]).

    Section hypotheses: the evaluator's soundness ([keval_sound],
    [ktlink_ok]) and monotonicity over an abstract order ([tle_inv],
    [tle_intro], [tle_tdec], [keval_mono], [ktlink_mono]).

    - **Kernel steps** (ARCH-A; packet M merged the former [ILKTerm] copy):
      the decodings are strongly normalising for [kcred] ([cred] at the
      thunks' flags plus the kernel steps [O]); the order is
      [ILLazyTermBase.kolt] (a [kcred]-reduct or an immediate subterm: O ⊆
      ostep), the reduction [kired].  A hook call is a leaf of the
      induction; its totality is a section hypothesis stated on the ghost
      configuration — a good monotone family of inputs whose decoding is
      strongly normalising ([HT_guard], [HT_whnf]).  The induction carries
      the strong normalisation of the current decoding ([SNk], closed under
      the order: [SNk_olt]) so that the node of a T2 step and the switch of
      a T1 step satisfy the premise.  T1/T2 are strict steps of the order
      (the oracle [O] contains them: [KO_sing0], [KO_guard], [KO_quot]):
      the blocked branch of [case_ok] (T1), the accumulator branch of
      [apply_nt_ok] (T2), the atom row of [eval_ok] (a quotient eliminator
      applied goes through [Happly]), and [SNk] threaded through
      [Pall_step]. *)

From Stdlib Require Import List Arith Lia Relations PArith Wellfounded.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyOrd
  ILLazyTermBase ILLazyOk.
From IL2 Require ILStepCalc ILLazySound.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Local Arguments Thunk.force : simpl never.
Local Arguments Thunk.delay : simpl never.
Local Arguments Thunk.pure : simpl never.

Section KTerm.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (gcode glob : gidx -> il) (ng : nat).
(** The kernel-faithful machine's readings, hooks and the hooks' adequacy;
    [O]: the oracle head relation of the kernel steps (the abstract
    oracle, [ILLazyTermBase.kcred]). *)
Variables (gr : grules) (hk : hooks) (hok : hooks_ok) (O : il -> il -> Prop).

(** The setting: [TransTables.lazy_gcode_ok], [TransTables.lazy_glob_below]. *)
Hypothesis gcode_ok : forall g, f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true.
Hypothesis gbelow : glob_below F glob.

(** §2.9 (G-mix), as [ILLazyTerm]: every machine step at [F] is a step at
    [Ft]; the invariant, the reduction and the order are at [Ft], extended
    by the kernel steps [O] ([kcred]). *)
Hypothesis HFt_d : forall g, f_delta F g = true -> f_delta Ft g = true.

Local Abbreviation twf := (ILLazyInv.ktwf F dA Ft mr (kired (mr_rd mr) glob Ft O)).
Local Abbreviation R := (kired (mr_rd mr) glob Ft O).
Local Abbreviation CR := (kcred (mr_rd mr) glob Ft O).
Local Abbreviation olt := (kolt (mr_rd mr) glob Ft O).
Local Abbreviation ole := (kole (mr_rd mr) glob Ft O).
Local Abbreviation gtab_ok := (ILLazyInv.kgtab_ok F dA Ft mr (kired (mr_rd mr) glob Ft O)).

(** A machine step (non-block, [cred_nb F]: the machine unfolds no
    fixpoint without contracting it) is a kernel step (W3-HALT H1). *)
Hypothesis HFt_k : forall t u, cred_nb (mr_rd mr) glob F t u -> CR t u.

Lemma ired_mkIApps_arg : forall f l1 a a' l2, R a a' -> R (mkIApps f (l1 ++ a :: l2)) (mkIApps f (l1 ++ a' :: l2)).
Proof. intros f l1 a a' l2 H. rewrite !mkIApps_app. cbn [mkIApps]. apply kired_mkIApps_head, kired_app_r, H. Qed.

(** ** 1. Section hypotheses *)

(** (1) Soundness (ILLazySound). *)
Hypothesis keval_sound : forall n G t env args, gtab_ok G -> Forall twf env -> Forall twf args ->
  iclosed (length env) t = true -> ifix_ok t = true -> eval F mr gr hk n G t env args <> Tbot ->
  twf (eval F mr gr hk n G t env args) /\ forall es as_, tdecs env es -> tdecs args as_ ->
    exists u, tdec (eval F mr gr hk n G t env args) u /\ R (mkIApps (dsubst es 0 t) as_) u.

Hypothesis ktlink_ok : forall k M,
  (forall g, gidx_to_nat g < k -> f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat k) 0 (gcode g) = true) ->
  gtab_ok (tlink F mr gr hk gcode k M).

(** (2) Monotonicity (ILLazyMono) over an abstract order. *)
Variable tle : tvalue -> tvalue -> Prop.

(** Lists: pointwise, bot-strict (ILLazyMono's [tles]). *)
Definition tles : list tvalue -> list tvalue -> Prop := Forall2 (fun v v' => tle v v' /\ (v = Tbot -> v' = Tbot)).

(** One level of the order: the same constructor with the same code,
    indices and bits, the components related; a thunk keeps its slot and
    code, its environment grows, its forced value is [Tbot] or grows. *)
Definition tlea1 (a a' : tatom) : Prop :=
  match a with
  | TAid g => a' = TAid g
  | TActor r => a' = TActor r
  | TAclos v => exists v', a' = TAclos v' /\ tle v v'
  | TAlet na d A b rho => exists rho', a' = TAlet na d A b rho' /\ tles rho rho'
  | TAfix r fp => exists r' fp', a' = TAfix r' fp' /\ tle r r' /\ tle fp fp'
  | TAproj p v => exists v', a' = TAproj p v' /\ tle v v'
  | TAswitch ci pars pr v brs rho => exists v' rho', a' = TAswitch ci pars pr v' brs rho' /\ tle v v' /\ tles rho rho'
  | TAapp v => exists v', a' = TAapp v' /\ tle v v'
  end.

Definition tle1 (v v' : tvalue) : Prop :=
  match v with
  | Tclos t rho => exists rho', v' = Tclos t rho' /\ tles rho rho'
  | Tpap f args s => exists f' args', v' = Tpap f' args' s /\ tle f f' /\ tles args args'
  | Tfix mfix rho i => exists rho', v' = Tfix mfix rho' i /\ tles rho rho'
  | Tthunk gh th =>
      let '(og, p, e) := gh in
      exists e' th', v' = Tthunk (og, p, e') th' /\ tles e e' /\
        (Thunk.force th = Tbot \/ tle (Thunk.force th) (Thunk.force th'))
  | Tblock r np bt prho fs => exists prho' fs', v' = Tblock r np bt prho' fs' /\ tles prho prho' /\ tles fs fs'
  | Tprod na a b => exists a' b', v' = Tprod na a' b' /\ tle a a' /\ tle b b'
  | Taccu a args => exists a' args', v' = Taccu a' args' /\ tlea1 a a' /\ tles args args'
  | Tbot => True
  end.

Hypothesis tle_inv : forall v v', tle v v' -> v <> Tbot -> tle1 v v'.
Hypothesis tle_intro : forall v v', v <> Tbot -> tle1 v v' -> tle v v'.
Hypothesis tle_tdec : forall v v' T, tle v v' -> v <> Tbot -> tdec v T -> tdec v' T.

Definition gtle (G G' : gtab) : Prop :=
  (forall g v, gget G g = Some v -> exists v', gget G' g = Some v' /\ tle v v') /\
  (forall g, gget G g = None -> gget G' g = None).

Hypothesis keval_mono : forall n n' G G' t env env' args args', n <= n' -> gtle G G' -> tles env env' -> tles args args' ->
  tle (eval F mr gr hk n G t env args) (eval F mr gr hk n' G' t env' args').
Hypothesis ktlink_mono : forall k M M', M <= M' -> gtle (tlink F mr gr hk gcode k M) (tlink F mr gr hk gcode k M').

(** (3) The kernel steps: the oracle [O] contains them (strict steps of the
    order), and the hooks' specifications (ARCH-PLAN §1, §7 (i)).  T1
    without index: the branch, at any closed scrutinee. *)
Hypothesis KO_sing0 : forall es ci pars pr tv brs b,
  sing_fires F gr ci brs = Some (0, b) -> forallb (iclosed 0) es = true ->
  switch_closed (length es) ci pars pr brs = true -> iclosed 0 tv = true ->
  O (switch_term es ci pars pr tv brs) (dsubst es 0 b).
(** T1 with indices: the guard hook's [Some true]. *)
Hypothesis KO_guard : forall n G ci pars pr sc brs env k b,
  hk_guard hk n G ci pars pr sc brs env = Some true -> sing_fires F gr ci brs = Some (S k, b) ->
  gtab_ok G -> twf sc -> is_thunk sc = false -> Forall twf env -> switch_closed (length env) ci pars pr brs = true ->
  forall es tv, tdecs env es -> tdec sc tv -> O (switch_term es ci pars pr tv brs) (dsubst es 0 b).
(** T2's node: the whnf hook answers a well-formed reduct, never [Tbot],
    monotonically in the fuel and the inputs. *)
Hypothesis KS_whnf : forall n G v w, hk_whnf hk n G v = Some w -> gtab_ok G -> twf v ->
  twf w /\ forall T, tdec v T -> exists u, tdec w u /\ R T u.
Hypothesis HK_whnf_nonbot : forall n G v w, hk_whnf hk n G v = Some w -> w <> Tbot.
Hypothesis HK_whnf_mono : forall n n' G G' v v' w,
  n <= n' -> gtle G G' -> tle v v' -> (v = Tbot -> v' = Tbot) ->
  hk_whnf hk n G v = Some w -> exists w', hk_whnf hk n' G' v' = Some w' /\ tle w w'.
(** T2's head step. *)
Hypothesis KO_quot : forall q p mk ts M1 M2 M3 T3,
  quot_pos gr (TAid q) = Some p -> gr_quot gr mk = Some QRmk -> length ts = p -> nth_error ts 3 = Some T3 ->
  forallb (iclosed 0) ts = true -> iclosed 0 M1 = true -> iclosed 0 M2 = true -> iclosed 0 M3 = true ->
  O (mkIApps (Iatom q) (ts ++ [mkIApps (Iatom mk) [M1; M2; M3]])) (Iapp T3 M3).

(** The halting hypothesis: accessibility for the order (W3-HALT H1: the
    order, not strong normalisation for [CR], which the fixpoint blocks
    the machine never enters need not satisfy); closed under the order. *)
Definition SNk (t : il) : Prop := Acc olt t.

Lemma SNk_olt : forall t u, SNk t -> olt u t -> SNk u.
Proof. intros t u [Ht] H. exact (Ht u H). Qed.

Lemma SNk_isub : forall b, SNk b -> forall a, isub_rt a b -> SNk a.
Proof.
  intros b Hb a H. destruct (kisub_ole (mr_rd mr) glob Ft O a b H) as [->|Ho]; [exact Hb|exact (SNk_olt b a Hb Ho)].
Qed.

Lemma SNk_kostep : forall t u, SNk t -> kostep (mr_rd mr) glob Ft O u t -> SNk u.
Proof. intros t u Ht H. apply (SNk_olt t u Ht). apply t_step. exact H. Qed.

Lemma SNk_kired : forall t u, SNk t -> R t u -> SNk u.
Proof.
  intros t u Ht H. destruct (kired_olt _ _ _ _ t u H) as [<-|Ho]; [exact Ht|exact (SNk_olt t u Ht Ho)].
Qed.

(** ** 2. The order: basic facts *)

Lemma tle_nonbot : forall v v', tle v v' -> v <> Tbot -> v' <> Tbot.
Proof.
  intros v v' H Hv. pose proof (tle_inv v v' H Hv) as H1.
  destruct v as [|f args s|mfix rho i|[[og p] e] th| | | |]; cbn in H1;
    try (destruct H1 as (? & ? & -> & _); discriminate);
    try (destruct H1 as (? & -> & _); discriminate); congruence.
Qed.

Lemma tles_length : forall l l', tles l l' -> length l = length l'.
Proof. intros l l' H. exact (Forall2_length H). Qed.

Lemma tles_app : forall a a' b b', tles a a' -> tles b b' -> tles (a ++ b) (a' ++ b').
Proof. intros. apply Forall2_app; assumption. Qed.

Lemma tles_cons : forall v v' l l', tle v v' -> v <> Tbot -> tles l l' -> tles (v :: l) (v' :: l').
Proof. intros v v' l l' H Hv Hl. constructor; [split; [exact H|intros E; contradiction]|exact Hl]. Qed.

Lemma tles_rev : forall a a', tles a a' -> tles (List.rev a) (List.rev a').
Proof. induction 1; cbn; [constructor|]. apply tles_app; auto. repeat constructor; tauto. Qed.

Lemma tles_rev_append : forall a a' b b', tles a a' -> tles b b' -> tles (List.rev_append a b) (List.rev_append a' b').
Proof. intros. rewrite !rev_append_rev. apply tles_app; [apply tles_rev|]; assumption. Qed.

Lemma tles_skipn : forall k a a', tles a a' -> tles (skipn k a) (skipn k a').
Proof.
  induction k; intros a a' H; cbn; auto. destruct H as [|x x' a a' Hx H]; cbn; [constructor|]. apply IHk. exact H.
Qed.

Lemma tles_firstn : forall k a a', tles a a' -> tles (firstn k a) (firstn k a').
Proof.
  induction k; intros a a' H; cbn; [constructor|]. destruct H as [|x x' a a' Hx H]; cbn; constructor; [exact Hx|].
  apply IHk. exact H.
Qed.

Lemma tles_nth : forall i a a' v, tles a a' -> nth_error a i = Some v ->
  exists v', nth_error a' i = Some v' /\ tle v v' /\ (v = Tbot -> v' = Tbot).
Proof.
  induction i; intros a a' v H E; destruct H as [|x x' a a' Hx H]; cbn in E; try discriminate.
  - injection E as <-. exists x'. cbn. tauto.
  - cbn. eapply IHi; eassumption.
Qed.

Lemma tles_treplace : forall r w w' a a', tle w w' -> w <> Tbot -> tles a a' ->
  tles (treplace r w a) (treplace r w' a').
Proof.
  induction r; intros w w' a a' Hw Hb H; destruct H as [|x x' a a' Hx H]; cbn.
  - constructor.
  - constructor; [split; [exact Hw|intros; contradiction]|exact H].
  - constructor.
  - constructor; [exact Hx|apply IHr; assumption].
Qed.

Lemma tles_tfix_env_from : forall mfix rho rho' k, tles rho rho' ->
  tles (tfix_env_from mfix rho k) (tfix_env_from mfix rho' k).
Proof.
  intros mfix rho rho' k H; induction k; cbn; auto. apply tles_cons; [|discriminate|exact IHk].
  apply tle_intro; [discriminate|]. cbn. eexists; split; [reflexivity|exact H].
Qed.

Lemma tles_nonbot : forall l l', tles l l' -> Forall (fun v => v <> Tbot) l -> Forall (fun v => v <> Tbot) l'.
Proof.
  induction 1 as [|v v' l l' [H1 H2] _ IH]; intros Hn; constructor; inversion Hn; subst; auto.
  eapply tle_nonbot; eassumption.
Qed.

Lemma tdecs_tles : forall l l' es, tles l l' -> Forall (fun v => v <> Tbot) l -> tdecs l es -> tdecs l' es.
Proof.
  intros l l' es H; revert es; induction H as [|v v' l l' [H1 H2] _ IH]; intros es Hn Hd; inversion Hd; subst;
    constructor; inversion Hn; subst.
  - eapply tle_tdec; eassumption.
  - apply IH; assumption.
Qed.

Lemma Forall_twf_nonbot : forall l, Forall twf l -> Forall (fun v => v <> Tbot) l.
Proof. intros l H. eapply Forall_impl; [|exact H]. intros v Hv. apply (ktwf_neq_bot F dA Ft mr R), Hv. Qed.

(** Forcing is monotone. *)
Lemma force_val_mono : forall v v', tle v v' -> v <> Tbot ->
  force_val v = Tbot \/ tle (force_val v) (force_val v').
Proof.
  intros v v' H Hv. pose proof (tle_inv v v' H Hv) as H1.
  destruct v as [| | |[[og p] e] th| | | |]; cbn [force_val]; try (right; destruct H1 as (? & ? & -> & _); exact H);
    try (right; destruct H1 as (? & -> & _); exact H); [|congruence].
  destruct H1 as (e' & th' & -> & _ & H2). exact H2.
Qed.

Lemma is_thunk_tle : forall v v', tle v v' -> v <> Tbot -> is_thunk v' = is_thunk v.
Proof.
  intros v v' H Hv. pose proof (tle_inv v v' H Hv) as H1.
  destruct v as [| | |[[og p] e] th| | | |]; cbn in H1;
    try (destruct H1 as (? & ? & -> & _); reflexivity); try (destruct H1 as (? & -> & _); reflexivity); congruence.
Qed.

Lemma tctor_view_tle : forall v v', tle v v' -> v <> Tbot ->
  tis_ctor v' = tis_ctor v /\ tctor_r v' = tctor_r v /\ tctor_n v' = tctor_n v.
Proof.
  intros v v' H Hv. pose proof (tle_inv v v' H Hv) as H1.
  destruct v as [|f args s|mfix rho i|[[og p] e] th|r np bt prho fs|na a b|a args|]; cbn in H1.
  - destruct H1 as (? & -> & _). auto.
  - destruct H1 as (? & ? & -> & _). auto.
  - destruct H1 as (? & -> & _). auto.
  - destruct H1 as (? & ? & -> & _). auto.
  - destruct H1 as (prho' & fs' & -> & _ & Hf). cbn. rewrite (tles_length _ _ Hf). auto.
  - destruct H1 as (? & ? & -> & _). auto.
  - destruct H1 as (a' & args' & -> & Ha & Hs). destruct a; cbn in Ha;
      try (destruct Ha as (? & -> & _); cbn; auto); try (destruct Ha as (? & ? & -> & _); cbn; auto).
    + subst. auto.
    + subst. cbn. rewrite (tles_length _ _ Hs). auto.
  - congruence.
Qed.

Lemma iota_br_tle : forall ci brs v v', tle v v' -> v <> Tbot -> iota_br F mr ci brs v' = iota_br F mr ci brs v.
Proof.
  intros ci brs v v' H Hv. destruct (tctor_view_tle v v' H Hv) as (E1 & E2 & E3).
  rewrite !iota_br_eq, E1, E2, E3. reflexivity.
Qed.

Lemma proj_fires_tle : forall p v v', tle v v' -> v <> Tbot -> proj_fires F mr p v' = proj_fires F mr p v.
Proof.
  intros p v v' H Hv. destruct (tctor_view_tle v v' H Hv) as (E1 & E2 & E3).
  unfold proj_fires. rewrite E1, E2. reflexivity.
Qed.

(** The helpers that build thunks are monotone. *)
Lemma mkthunk_mono : forall n n' G G' p e e', n <= n' -> gtle G G' -> tles e e' ->
  tle (mkthunk F mr gr hk n G p e) (mkthunk F mr gr hk n' G' p e').
Proof.
  intros n n' G G' p e e' Hn HG He. apply tle_intro.
  { destruct (ILLazySound.mkthunk_shape F mr gr hk n G p e) as [th ->]. discriminate. }
  destruct n as [|n]; destruct n' as [|n']; try lia; rewrite ?umkthunk_0', ?umkthunk_S; unfold botthunk; cbn [tle1].
  - eexists _, _. split; [reflexivity|]. split; [exact He|]. left. apply Thunk.force_pure.
  - eexists _, _. split; [reflexivity|]. split; [exact He|]. left. apply Thunk.force_pure.
  - eexists _, _. split; [reflexivity|]. split; [exact He|]. rewrite !Thunk.force_delay.
    destruct (is_bot (eval F mr gr hk n G p e [])) eqn:Eb.
    + left. destruct (eval F mr gr hk n G p e []); try discriminate. reflexivity.
    + apply force_val_mono.
      * apply keval_mono; [lia|exact HG|exact He|constructor].
      * destruct (eval F mr gr hk n G p e []); discriminate.
Qed.

Lemma botthunk_le : forall n' G' p e e', tles e e' -> tle (botthunk p e) (mkthunk F mr gr hk n' G' p e').
Proof.
  intros n' G' p e e' He. apply tle_intro; [discriminate|]. destruct n'; rewrite ?umkthunk_0', ?umkthunk_S; unfold botthunk;
    cbn [tle1]; (eexists _, _; split; [reflexivity|]; split; [exact He|left; apply Thunk.force_pure]).
Qed.

Lemma botthunk_le' : forall p e e', tles e e' -> tle (botthunk p e) (botthunk p e').
Proof. intros p e e' He. pose proof (botthunk_le 0 PLeaf p e e' He) as H. rewrite umkthunk_0' in H. exact H. Qed.

Lemma botthunks_mono : forall ps e e', tles e e' -> tles (botthunks ps e) (botthunks ps e').
Proof.
  induction ps as [|p ps IH]; intros e e' He; cbn; [constructor|]. apply tles_cons; [|discriminate|auto].
  apply botthunk_le'. exact He.
Qed.

Lemma mkthunk_nonbot : forall n G p e, mkthunk F mr gr hk n G p e <> Tbot.
Proof. intros n G p e. destruct (ILLazySound.mkthunk_shape F mr gr hk n G p e) as [th ->]. discriminate. Qed.

Lemma mkthunks_mono : forall ps n n' G G' e e', n <= n' -> gtle G G' -> tles e e' ->
  tles (mkthunks F mr gr hk n G ps e) (mkthunks F mr gr hk n' G' ps e').
Proof.
  induction ps as [|p ps IH]; intros n n' G G' e e' Hn HG He.
  - destruct n, n'; rewrite ?umkthunks_0, ?umkthunks_S_nil; cbn; constructor.
  - destruct n as [|n], n' as [|n']; try lia; rewrite ?umkthunks_0, ?umkthunks_S_cons; cbn [botthunks];
      (apply tles_cons; [|try apply mkthunk_nonbot; discriminate|]).
    + apply botthunk_le'. exact He.
    + apply botthunks_mono. exact He.
    + apply botthunk_le. exact He.
    + rewrite <- (mkthunks_0 F mr gr hk G ps e). apply IH; auto; lia.
    + apply mkthunk_mono; auto; lia.
    + apply IH; auto; lia.
Qed.

Lemma bind_ctx_mono : forall cx n n' G G' mask parv parv' rf rf', n <= n' -> gtle G G' -> tles parv parv' -> tles rf rf' ->
  tles (bind_ctx F mr gr hk n G mask parv cx rf) (bind_ctx F mr gr hk n' G' mask parv' cx rf').
Proof.
  induction cx as [|[na [bd|]] cx IH]; intros n n' G G' mask parv parv' rf rf' Hn HG Hp Hr.
  - destruct n, n'; rewrite ?ubind_ctx_0, ?ubind_ctx_S_nil; cbn; constructor.
  - assert (Hrp : tles (List.rev parv) (List.rev parv')) by (apply tles_rev; exact Hp).
    assert (IH0 : forall m, tles (bind_ctx_bot parv cx rf) (bind_ctx F mr gr hk m G' (tl mask) parv' cx rf')).
    { intros m. rewrite <- (bind_ctx_0 F mr gr hk G (tl mask) parv cx rf). apply IH; auto; lia. }
    destruct n as [|n], n' as [|n']; try lia; rewrite ?ubind_ctx_0, ?ubind_ctx_S_let; cbn [bind_ctx_bot].
    + apply tles_cons; [|discriminate|(rewrite <- (bind_ctx_0 F mr gr hk G' (tl mask) parv' cx rf'); apply (IH0 0))].
      apply botthunk_le'. apply tles_app; [|exact Hrp]. (rewrite <- (bind_ctx_0 F mr gr hk G' (tl mask) parv' cx rf'); apply (IH0 0)).
    + apply tles_cons; [|discriminate|apply IH0].
      destruct (hd false mask); [apply botthunk_le|apply botthunk_le']; (apply tles_app; [apply IH0|exact Hrp]).
    + destruct (hd false mask); (apply tles_cons; [| |apply IH; auto; lia]).
      * apply mkthunk_mono; [lia|auto|]. apply tles_app; [|exact Hrp]. apply IH; auto; lia.
      * apply mkthunk_nonbot.
      * apply botthunk_le'. apply tles_app; [|exact Hrp]. apply IH; auto; lia.
      * discriminate.
  - destruct Hr as [|a a' rf rf' Ha Hr].
    + destruct n, n'; rewrite ?ubind_ctx_0, ?ubind_ctx_S_ass_nil; cbn; constructor.
    + destruct n as [|n], n' as [|n']; try lia; rewrite ?ubind_ctx_0, ?ubind_ctx_S_ass; cbn [bind_ctx_bot];
        constructor; [exact Ha| |exact Ha| |exact Ha|].
      * rewrite <- (bind_ctx_0 F mr gr hk G (tl mask) parv cx rf).
        rewrite <- (bind_ctx_0 F mr gr hk G' (tl mask) parv' cx rf'). apply IH; auto.
      * rewrite <- (bind_ctx_0 F mr gr hk G (tl mask) parv cx rf). apply IH; auto; lia.
      * apply IH; auto; lia.
Qed.

(** ** 3. Goodness *)

Definition envh (P : tvalue -> Prop) (l : list nat) (rho : list tvalue) : Prop :=
  forall i v, In i l -> nth_error rho i = Some v -> P v.

Inductive hh (Gt : gtab) (k : nat) : tvalue -> Prop :=
| hh_clos : forall t rho, acode k t ->
    (forall i v, In i (fvs 0 t) -> nth_error rho i = Some v -> hh Gt k v) -> hh Gt k (Tclos t rho)
| hh_pap : forall f args s, hh Gt k f -> (forall a, In a args -> hh Gt k a) -> hh Gt k (Tpap f args s)
| hh_fix : forall mfix rho i, acode k (Ifix mfix i) ->
    (forall j v, In j (fvs 0 (Ifix mfix i)) -> nth_error rho j = Some v -> hh Gt k v) -> hh Gt k (Tfix mfix rho i)
(** a local thunk: its suspension halts, on a good value *)
| hh_thunk : forall p e th, Thunk.force th <> Tbot -> hh Gt k (Thunk.force th) -> hh Gt k (Tthunk (None, p, e) th)
(** a global thunk: a slot of the table *)
| hh_gthunk : forall g p e th, gget Gt g = Some (Tthunk (Some g, p, e) th) -> hh Gt k (Tthunk (Some g, p, e) th)
| hh_blk : forall r np bt prho fs, Forall (acode k) (tblock_pars np bt) ->
    (forall i v, In i (flat_map (fvs 0) (tblock_pars np bt)) -> nth_error prho i = Some v -> hh Gt k v) ->
    (forall a, In a fs -> hh Gt k a) -> hh Gt k (Tblock r np bt prho fs)
| hh_prod : forall na a b, hh Gt k a -> hh Gt k b -> hh Gt k (Tprod na a b)
| hh_accu : forall a args, hh_atom Gt k a -> (forall x, In x args -> hh Gt k x) -> hh Gt k (Taccu a args)
with hh_atom (Gt : gtab) (k : nat) : tatom -> Prop :=
| hha_id : forall g, hh_atom Gt k (TAid g)
| hha_ctor : forall r, hh_atom Gt k (TActor r)
| hha_clos : forall v, hh Gt k v -> hh_atom Gt k (TAclos v)
| hha_let : forall na d A b rho, acode k (Ilet na d A b) ->
    (forall i v, In i (fvs 0 (Ilet na d A b)) -> nth_error rho i = Some v -> hh Gt k v) ->
    hh_atom Gt k (TAlet na d A b rho)
| hha_fix : forall r fp, hh Gt k r -> hh Gt k fp -> hh_atom Gt k (TAfix r fp)
| hha_proj : forall p v, hh Gt k v -> hh_atom Gt k (TAproj p v)
| hha_switch : forall ci pars pr v brs rho, hh Gt k v -> acode k (Icase ci pars pr (Ictor gidx_first) brs) ->
    (forall i w, In i (fvs 0 (Icase ci pars pr (Ictor gidx_first) brs)) -> nth_error rho i = Some w -> hh Gt k w) ->
    hh_atom Gt k (TAswitch ci pars pr v brs rho)
| hha_app : forall v, hh Gt k v -> hh_atom Gt k (TAapp v).

Scheme hh_ind2 := Induction for hh Sort Prop with hh_atom_ind2 := Induction for hh_atom Sort Prop.
Combined Scheme hh_mutind from hh_ind2, hh_atom_ind2.

(** §2.9 (G-mix): goodness over two tables.  [G] is the machine's table
    (its global thunks are forced by this machine, the proof knows them at
    its δ points); [Gt] is the thunk table, whose slots were filled by
    another (δ-on) run of the evaluator and are good by hypothesis
    ([Gt_slots]).  The clauses of [hh], the global-thunk clause split in
    two; [hh2_gthunk_t]'s bound [g < k] is what [hh2_gthunk] has
    implicitly ([tlink … k M] has slots below [k] only). *)
Inductive hh2 (G Gt : gtab) (k : nat) : tvalue -> Prop :=
| hh2_clos : forall t rho, acode k t ->
    (forall i v, In i (fvs 0 t) -> nth_error rho i = Some v -> hh2 G Gt k v) -> hh2 G Gt k (Tclos t rho)
| hh2_pap : forall f args s, hh2 G Gt k f -> (forall a, In a args -> hh2 G Gt k a) -> hh2 G Gt k (Tpap f args s)
| hh2_fix : forall mfix rho i, acode k (Ifix mfix i) ->
    (forall j v, In j (fvs 0 (Ifix mfix i)) -> nth_error rho j = Some v -> hh2 G Gt k v) -> hh2 G Gt k (Tfix mfix rho i)
| hh2_thunk : forall p e th, Thunk.force th <> Tbot -> hh2 G Gt k (Thunk.force th) -> hh2 G Gt k (Tthunk (None, p, e) th)
| hh2_gthunk : forall g p e th, gget G g = Some (Tthunk (Some g, p, e) th) -> hh2 G Gt k (Tthunk (Some g, p, e) th)
| hh2_blk : forall r np bt prho fs, Forall (acode k) (tblock_pars np bt) ->
    (forall i v, In i (flat_map (fvs 0) (tblock_pars np bt)) -> nth_error prho i = Some v -> hh2 G Gt k v) ->
    (forall a, In a fs -> hh2 G Gt k a) -> hh2 G Gt k (Tblock r np bt prho fs)
| hh2_prod : forall na a b, hh2 G Gt k a -> hh2 G Gt k b -> hh2 G Gt k (Tprod na a b)
| hh2_accu : forall a args, hh2_atom G Gt k a -> (forall x, In x args -> hh2 G Gt k x) -> hh2 G Gt k (Taccu a args)
(** a global thunk of the thunk table *)
| hh2_gthunk_t : forall g p e th, gidx_to_nat g < k ->
    gget Gt g = Some (Tthunk (Some g, p, e) th) -> hh2 G Gt k (Tthunk (Some g, p, e) th)
with hh2_atom (G Gt : gtab) (k : nat) : tatom -> Prop :=
| hha2_id : forall g, hh2_atom G Gt k (TAid g)
| hha2_ctor : forall r, hh2_atom G Gt k (TActor r)
| hha2_clos : forall v, hh2 G Gt k v -> hh2_atom G Gt k (TAclos v)
| hha2_let : forall na d A b rho, acode k (Ilet na d A b) ->
    (forall i v, In i (fvs 0 (Ilet na d A b)) -> nth_error rho i = Some v -> hh2 G Gt k v) ->
    hh2_atom G Gt k (TAlet na d A b rho)
| hha2_fix : forall r fp, hh2 G Gt k r -> hh2 G Gt k fp -> hh2_atom G Gt k (TAfix r fp)
| hha2_proj : forall p v, hh2 G Gt k v -> hh2_atom G Gt k (TAproj p v)
| hha2_switch : forall ci pars pr v brs rho, hh2 G Gt k v -> acode k (Icase ci pars pr (Ictor gidx_first) brs) ->
    (forall i w, In i (fvs 0 (Icase ci pars pr (Ictor gidx_first) brs)) -> nth_error rho i = Some w -> hh2 G Gt k w) ->
    hh2_atom G Gt k (TAswitch ci pars pr v brs rho)
| hha2_app : forall v, hh2 G Gt k v -> hh2_atom G Gt k (TAapp v).

Scheme hh2_ind2 := Induction for hh2 Sort Prop with hh2_atom_ind2 := Induction for hh2_atom Sort Prop.
Combined Scheme hh2_mutind from hh2_ind2, hh2_atom_ind2.

(** [hh] is [hh2] with an empty thunk table, and [hh2] at any thunk table. *)
Lemma hh_hh2_all : forall G Gt k,
  (forall v, hh G k v -> hh2 G Gt k v) /\ (forall a, hh_atom G k a -> hh2_atom G Gt k a).
Proof.
  intros G Gt k.
  apply (hh_mutind G k (fun v _ => hh2 G Gt k v) (fun a _ => hh2_atom G Gt k a)); intros;
    first [ apply hh2_gthunk; assumption | constructor; eauto ].
Qed.

Lemma hh_hh2 : forall G Gt k v, hh G k v -> hh2 G Gt k v.
Proof. intros G Gt k. apply (hh_hh2_all G Gt k). Qed.

Lemma hh2_leaf_all : forall G k,
  (forall v, hh2 G PLeaf k v -> hh G k v) /\ (forall a, hh2_atom G PLeaf k a -> hh_atom G k a).
Proof.
  intros G k.
  apply (hh2_mutind G PLeaf k (fun v _ => hh G k v) (fun a _ => hh_atom G k a)); intros;
    first [ rewrite gget_leaf in *; discriminate | apply hh_gthunk; assumption | constructor; eauto ].
Qed.

Lemma hh2_leaf : forall G k v, hh G k v <-> hh2 G PLeaf k v.
Proof. intros G k v. split; [apply hh_hh2|apply (hh2_leaf_all G k)]. Qed.

(** The tables. *)
Definition Gk (k M : nat) : gtab := tlink F mr gr hk gcode k M.

(** §2.9 (G-mix): the thunk table at table fuel [M] (the lazy engine: the
    δ-on table's shadow).  Its slots force to good non-[Tbot] values by
    hypothesis: the run that fills them is not this machine's. *)
Variable Gt : nat -> gtab.
Hypothesis Gt_slots : exists h0, forall M, h0 <= M -> forall g og p e th, gget (Gt M) g = Some (Tthunk (og, p, e) th) ->
  Thunk.force th <> Tbot /\ forall k, gidx_to_nat g < k -> hh2 (tlink F mr gr hk gcode k M) (Gt M) k (Thunk.force th).

Definition HH (k M : nat) : tvalue -> Prop := hh2 (Gk k M) (Gt M) k.

Lemma gtab_ok_Gk : forall k M, gtab_ok (Gk k M).
Proof.
  intros k M. apply ktlink_ok. intros g Hg Hd. destruct (gcode_ok g Hd) as [Hs Hsc]. split; [exact Hs|].
  unfold iscoped in *. apply andb_prop in Hsc as [Hsc _]. rewrite Hsc. cbn.
  apply forallb_forall. intros g' Hg'. rewrite gidx_ltb_of_nat. apply Nat.ltb_lt. rewrite <- atoms_of_strip, Hs in Hg'.
  specialize (gbelow g Hd). rewrite Forall_forall in gbelow. specialize (gbelow g' Hg'). lia.
Qed.

Lemma gtle_Gk : forall k M M', M <= M' -> gtle (Gk k M) (Gk k M').
Proof. intros. apply ktlink_mono. assumption. Qed.

(** A global slot forces to its code's value over the prefix table. *)
Lemma gthunk_force : forall k M g og p e th, gget (Gk k M) g = Some (Tthunk (og, p, e) th) ->
  og = Some g /\ f_delta F g = true /\ Thunk.force th = whnf F mr gr hk (pred M) (Gk (gidx_to_nat g) M) (gcode g) [].
Proof.
  intros k M g og p e th H. unfold Gk in H. rewrite gget_tlink in H. destruct (Nat.ltb (gidx_to_nat g) k); [|discriminate].
  unfold tlink_slot in H. destruct (f_delta F g) eqn:Ed; [|discriminate]. injection H as <- <- <- <-.
  split; [reflexivity|]. split; [reflexivity|]. rewrite Thunk.force_delay. reflexivity.
Qed.

Lemma hh2_slot : forall k M g v, gget (Gk k M) g = Some v -> HH k M v.
Proof.
  intros k M g v H. assert (H' := H). unfold Gk in H'. rewrite gget_tlink in H'. destruct (Nat.ltb (gidx_to_nat g) k); [|discriminate].
  unfold tlink_slot in H'. destruct (f_delta F g); injection H' as <-.
  - apply hh2_gthunk. exact H.
  - apply hh2_accu; [constructor|intros x []].
Qed.

(** A value good over a prefix table is good over the whole table (the
    thunk table is not indexed by [k]). *)
Lemma hh2_prefix_gen : forall g k M (Ht : gtab), g <= k ->
  (forall v, hh2 (Gk g M) Ht g v -> hh2 (Gk k M) Ht k v) /\
  (forall a, hh2_atom (Gk g M) Ht g a -> hh2_atom (Gk k M) Ht k a).
Proof.
  intros g k M Ht Hgk.
  apply (hh2_mutind (Gk g M) Ht g (fun v _ => hh2 (Gk k M) Ht k v) (fun a _ => hh2_atom (Gk k M) Ht k a)); intros.
  - constructor; [eapply acode_mono; eauto|]. eauto.
  - constructor; eauto.
  - constructor; [eapply acode_mono; eauto|]. eauto.
  - constructor; eauto.
  - apply hh2_gthunk. pose proof (gget_tlink_some F mr gr hk gcode _ _ _ _ e0) as Hlt.
    unfold Gk in *. rewrite <- (gget_tlink_prefix F mr gr hk gcode g k M g0 Hlt Hgk). exact e0.
  - constructor; eauto. eapply Forall_impl; [|eassumption]. intros; eapply acode_mono; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - apply hh2_gthunk_t; [lia|exact e0].
  - constructor.
  - constructor.
  - constructor; eauto.
  - constructor; [eapply acode_mono; eauto|]. eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto. eapply acode_mono; eauto.
  - constructor; eauto.
Qed.

Lemma hh2_prefix : forall g k M, g <= k ->
  (forall v, HH g M v -> HH k M v) /\ (forall a, hh2_atom (Gk g M) (Gt M) g a -> hh2_atom (Gk k M) (Gt M) k a).
Proof. intros g k M H. exact (hh2_prefix_gen g k M (Gt M) H). Qed.

Lemma HH_prefix : forall g k M v, g <= k -> HH g M v -> HH k M v.
Proof. intros g k M v H. apply (proj1 (hh2_prefix g k M H)). Qed.

(** ** 4. Families *)

(** Inputs indexed by the fuel [n] of the call and the fuel [M] of the
    table, from some index [M0] on. *)
Definition lfam := nat -> nat -> list tvalue.
Definition vfam := nat -> nat -> tvalue.

Definition lmono (L : lfam) (M0 : nat) : Prop :=
  forall n M n' M', M0 <= n -> M0 <= M -> n <= n' -> M <= M' -> tles (L n M) (L n' M').
Definition vmono (V : vfam) (M0 : nat) : Prop :=
  forall n M n' M', M0 <= n -> M0 <= M -> n <= n' -> M <= M' -> tle (V n M) (V n' M').
Definition lok (k : nat) (L : lfam) (M0 : nat) : Prop :=
  forall n M, M0 <= n -> M0 <= M -> Forall twf (L n M) /\ Forall (HH k M) (L n M).
Definition eok (k : nat) (l : list nat) (L : lfam) (M0 : nat) : Prop :=
  forall n M, M0 <= n -> M0 <= M -> Forall twf (L n M) /\ envh (HH k M) l (L n M).
Definition vok (k : nat) (V : vfam) (M0 : nat) : Prop :=
  forall n M, M0 <= n -> M0 <= M -> twf (V n M) /\ HH k M (V n M).
Definition gok (k : nat) (V : vfam) (M0 : nat) : Prop :=
  forall n M, M0 <= n -> M0 <= M -> HH k M (V n M).
Definition glok (k : nat) (L : lfam) (M0 : nat) : Prop :=
  forall n M, M0 <= n -> M0 <= M -> Forall (HH k M) (L n M).

(** WP-U7f2: each conclusion also carries the adequacy [Pf n M] of the
    run (the fuelled [ILLazyOk.ok_*] of the call: no sub-call, suspended
    ones included, reaches fuel [0]), from the same index on. *)
Definition halts (k : nat) (Rf : vfam) (Pf : nat -> nat -> Prop) : Prop :=
  exists h, forall n M, h <= n -> h <= M -> Rf n M <> Tbot /\ HH k M (Rf n M) /\ Pf n M.
Definition fhalts (k : nat) (Rf : vfam) (Pf : nat -> nat -> Prop) : Prop :=
  exists h, forall n M, h <= n -> h <= M -> Rf n M <> Tbot /\ HH k M (Rf n M) /\
    force_val (Rf n M) <> Tbot /\ HH k M (force_val (Rf n M)) /\ Pf n M.

Lemma lmono_up : forall L M0 M1, M0 <= M1 -> lmono L M0 -> lmono L M1.
Proof. intros L M0 M1 H1 H n M n' M' ? ? ? ?. apply H; lia. Qed.
Lemma vmono_up : forall V M0 M1, M0 <= M1 -> vmono V M0 -> vmono V M1.
Proof. intros V M0 M1 H1 H n M n' M' ? ? ? ?. apply H; lia. Qed.
Lemma lok_up : forall k L M0 M1, M0 <= M1 -> lok k L M0 -> lok k L M1.
Proof. intros k L M0 M1 H1 H n M ? ?. apply H; lia. Qed.
Lemma eok_up : forall k l L M0 M1, M0 <= M1 -> eok k l L M0 -> eok k l L M1.
Proof. intros k l L M0 M1 H1 H n M ? ?. apply H; lia. Qed.
Lemma vok_up : forall k V M0 M1, M0 <= M1 -> vok k V M0 -> vok k V M1.
Proof. intros k V M0 M1 H1 H n M ? ?. apply H; lia. Qed.
Lemma gok_up : forall k V M0 M1, M0 <= M1 -> gok k V M0 -> gok k V M1.
Proof. intros k V M0 M1 H1 H n M ? ?. apply H; lia. Qed.
Lemma glok_up : forall k L M0 M1, M0 <= M1 -> glok k L M0 -> glok k L M1.
Proof. intros k L M0 M1 H1 H n M ? ?. apply H; lia. Qed.

(** Shifting the fuel index. *)
Lemma lmono_S : forall L M0, lmono L M0 -> lmono (fun n M => L (S n) M) M0.
Proof. intros L M0 H n M n' M' ? ? ? ?. apply H; lia. Qed.
Lemma vmono_S : forall V M0, vmono V M0 -> vmono (fun n M => V (S n) M) M0.
Proof. intros V M0 H n M n' M' ? ? ? ?. apply H; lia. Qed.
Lemma lok_S : forall k L M0, lok k L M0 -> lok k (fun n M => L (S n) M) M0.
Proof. intros k L M0 H n M ? ?. apply H; lia. Qed.
Lemma eok_S : forall k l L M0, eok k l L M0 -> eok k l (fun n M => L (S n) M) M0.
Proof. intros k l L M0 H n M ? ?. apply H; lia. Qed.
Lemma vok_S : forall k V M0, vok k V M0 -> vok k (fun n M => V (S n) M) M0.
Proof. intros k V M0 H n M ? ?. apply H; lia. Qed.
Lemma gok_S : forall k V M0, gok k V M0 -> gok k (fun n M => V (S n) M) M0.
Proof. intros k V M0 H n M ? ?. apply H; lia. Qed.
Lemma glok_S : forall k L M0, glok k L M0 -> glok k (fun n M => L (S n) M) M0.
Proof. intros k L M0 H n M ? ?. apply H; lia. Qed.

Lemma lok_glok : forall k L M0, lok k L M0 -> glok k L M0.
Proof. intros k L M0 H n M ? ?. apply H; lia. Qed.
Lemma vok_gok : forall k V M0, vok k V M0 -> gok k V M0.
Proof. intros k V M0 H n M ? ?. apply H; lia. Qed.

Lemma lmono_nil : forall M0, lmono (fun _ _ => []) M0.
Proof. intros M0 n M n' M' _ _ _ _. constructor. Qed.
Lemma lok_nil : forall k M0, lok k (fun _ _ => []) M0.
Proof. intros k M0 n M _ _. split; constructor. Qed.
Lemma eok_nil : forall k l M0, eok k l (fun _ _ => []) M0.
Proof. intros k l M0 n M _ _. split; [constructor|]. intros i v _ E. destruct i; discriminate. Qed.

(** Decodings are fixed along a family. *)
Lemma tdecs_fam : forall (L : lfam) M0 es n M, lmono L M0 -> (forall n M, M0 <= n -> M0 <= M -> Forall twf (L n M)) ->
  tdecs (L M0 M0) es -> M0 <= n -> M0 <= M -> tdecs (L n M) es.
Proof.
  intros L M0 es n M Hm Hw Hd H1 H2. apply (tdecs_tles (L M0 M0)); [apply Hm; lia| |exact Hd].
  apply Forall_twf_nonbot. apply Hw; lia.
Qed.

Lemma tdec_fam : forall (V : vfam) M0 u n M, vmono V M0 -> (forall n M, M0 <= n -> M0 <= M -> twf (V n M)) ->
  tdec (V M0 M0) u -> M0 <= n -> M0 <= M -> tdec (V n M) u.
Proof.
  intros V M0 u n M Hm Hw Hd H1 H2. apply (tle_tdec (V M0 M0)); [apply Hm; lia| |exact Hd].
  apply (ktwf_neq_bot F dA Ft mr R). apply Hw; lia.
Qed.

Lemma lok_twf : forall k L M0, lok k L M0 -> forall n M, M0 <= n -> M0 <= M -> Forall twf (L n M).
Proof. intros k L M0 H n M ? ?. apply H; lia. Qed.
Lemma eok_twf : forall k l L M0, eok k l L M0 -> forall n M, M0 <= n -> M0 <= M -> Forall twf (L n M).
Proof. intros k l L M0 H n M ? ?. apply H; lia. Qed.
Lemma vok_twf : forall k V M0, vok k V M0 -> forall n M, M0 <= n -> M0 <= M -> twf (V n M).
Proof. intros k V M0 H n M ? ?. apply H; lia. Qed.

Lemma length_fam : forall (L : lfam) M0 n M, lmono L M0 -> M0 <= n -> M0 <= M -> length (L n M) = length (L M0 M0).
Proof. intros L M0 n M Hm H1 H2. symmetry. apply tles_length. apply Hm; lia. Qed.


(** (4) The hooks answer on good families of inputs whose decoding is
    strongly normalising for the kernel steps (the ghost configuration,
    ARCH-PLAN §7 (i)); the guard's answer and its adequacy are fixed from
    some index on, the weak head is good. *)
Hypothesis HT_guard : forall k ci pars pr brs nidx b (SC : vfam) (E : lfam) M0 tv es,
  sing_fires F gr ci brs = Some (S nidx, b) ->
  vmono SC M0 -> vok k SC M0 -> (forall n M, M0 <= n -> M0 <= M -> is_thunk (SC n M) = false) ->
  lmono E M0 -> eok k (fvs 0 (Icase ci pars pr (Ictor gidx_first) brs)) E M0 ->
  tdec (SC M0 M0) tv -> tdecs (E M0 M0) es -> switch_closed (length es) ci pars pr brs = true ->
  SNk (switch_term es ci pars pr tv brs) ->
  exists h bg, forall n M, h <= n -> h <= M ->
    hk_guard hk n (Gk k M) ci pars pr (SC n M) brs (E n M) = Some bg /\
    hok_guard hok n (Gk k M) ci pars pr (SC n M) brs (E n M).
Hypothesis HT_whnf : forall k (NODE : vfam) M0 u,
  vmono NODE M0 -> vok k NODE M0 -> tdec (NODE M0 M0) u -> SNk u ->
  exists h, forall n M, h <= n -> h <= M ->
    (exists w, hk_whnf hk n (Gk k M) (NODE n M) = Some w /\ HH k M w) /\ hok_whnf hok n (Gk k M) (NODE n M).

(** ** 5. The statement *)

Local Abbreviation OKe k t E A := (fun n M => ok_eval F mr gr hk hok n (Gk k M) t (E n M) (A n M)).

Definition Heval1 (k : nat) (T : il) (t : il) : Prop :=
  forall (E A : lfam) M0 es as_,
    lmono E M0 -> lmono A M0 -> eok k (fvs 0 t) E M0 -> lok k A M0 ->
    tdecs (E M0 M0) es -> tdecs (A M0 M0) as_ -> T = mkIApps (dsubst es 0 t) as_ ->
    iclosed (length es) t = true -> ifix_ok t = true -> acode k t ->
    fhalts k (fun n M => eval F mr gr hk n (Gk k M) t (E n M) (A n M)) (OKe k t E A).

Definition Heval (k : nat) (T : il) : Prop := forall t, Heval1 k T t.

Definition Happly (k : nat) (T : il) : Prop :=
  forall (V : vfam) (A : lfam) M0 u as_,
    vmono V M0 -> lmono A M0 -> vok k V M0 -> lok k A M0 ->
    tdec (V M0 M0) u -> tdecs (A M0 M0) as_ -> T = mkIApps u as_ ->
    halts k (fun n M => apply F mr gr hk n (Gk k M) (V n M) (A n M)) (fun n M => ok_apply F mr gr hk hok n (Gk k M) (V n M) (A n M)).

Definition Hgrab_on (Q : il -> Prop) (k : nat) (T : il) : Prop :=
  forall t (FN : vfam) (Rh A : lfam) skip M0 es as_, Q t ->
    lmono Rh M0 -> lmono A M0 -> eok k (fvs 0 t) Rh M0 -> lok k A M0 -> gok k FN M0 ->
    tdecs (Rh M0 M0) es -> tdecs (A M0 M0) as_ -> T = mkIApps (dsubst es 0 t) as_ ->
    iclosed (length es) t = true -> ifix_ok t = true -> acode k t ->
    halts k (fun n M => grab F mr gr hk n (Gk k M) (FN n M) t (Rh n M) (A n M) skip)
      (fun n M => ok_grab F mr gr hk hok n (Gk k M) (FN n M) t (Rh n M) (A n M) skip).

Definition Hbind_on (Q : il -> Prop) (k : nat) (T : il) : Prop :=
  forall t (FN : vfam) (Env Rest All : lfam) skip M0 es as_, Q t -> f_beta F = true ->
    lmono Env M0 -> lmono Rest M0 -> eok k (fvs 0 t) Env M0 -> lok k Rest M0 -> gok k FN M0 -> glok k All M0 ->
    tdecs (Env M0 M0) es -> tdecs (Rest M0 M0) as_ -> T = mkIApps (dsubst es 0 t) as_ ->
    iclosed (length es) t = true -> ifix_ok t = true -> acode k t ->
    halts k (fun n M => bind_nest F mr gr hk n (Gk k M) (FN n M) t (Env n M) (Rest n M) (All n M) skip)
      (fun n M => ok_bind_nest F mr gr hk hok n (Gk k M) (FN n M) t (Env n M) (Rest n M) (All n M) skip).

Definition Henter (k : nat) (T : il) : Prop :=
  forall mfix i (FN : vfam) (Rh A : lfam) skip M0 es as_,
    lmono Rh M0 -> lmono A M0 -> eok k (fvs 0 (Ifix mfix i)) Rh M0 -> lok k A M0 -> gok k FN M0 ->
    tdecs (Rh M0 M0) es -> tdecs (A M0 M0) as_ -> T = mkIApps (dsubst es 0 (Ifix mfix i)) as_ ->
    iclosed (length es) (Ifix mfix i) = true -> ifix_ok (Ifix mfix i) = true -> acode k (Ifix mfix i) ->
    (skip = true -> f_fix F = true /\ exists d a, nth_error mfix i = Some d /\ fd_rel_ok d = true /\
       nth_error (A M0 M0) (fd_rarg d) = Some a /\ tis_ctor a = true) ->
    halts k (fun n M => enter_fix F mr gr hk n (Gk k M) (FN n M) mfix (Rh n M) i (A n M) skip)
      (fun n M => ok_enter_fix F mr gr hk hok n (Gk k M) (FN n M) mfix (Rh n M) i (A n M) skip).

Definition Hgrabrec (k : nat) (T : il) : Prop :=
  forall mfix i d (FN : vfam) (Rh A : lfam) M0 es as_, nth_error mfix i = Some d ->
    lmono Rh M0 -> lmono A M0 -> eok k (fvs 0 (Ifix mfix i)) Rh M0 -> lok k A M0 -> gok k FN M0 ->
    tdecs (Rh M0 M0) es -> tdecs (A M0 M0) as_ -> T = mkIApps (dsubst es 0 (Ifix mfix i)) as_ ->
    iclosed (length es) (Ifix mfix i) = true -> ifix_ok (Ifix mfix i) = true -> acode k (Ifix mfix i) ->
    halts k (fun n M => grabrec F mr gr hk n (Gk k M) (FN n M) d (tfix_env_from mfix (Rh n M) (length mfix)) (A n M))
      (fun n M => ok_grabrec F mr gr hk hok n (Gk k M) (FN n M) d (tfix_env_from mfix (Rh n M) (length mfix)) (A n M)).

Definition Hgrab := Hgrab_on (fun _ => True).
Definition Hbind := Hbind_on (fun _ => True).

Definition Pall (T : il) : Prop :=
  forall k, Heval k T /\ Happly k T /\ Hgrab k T /\ Hbind k T /\ Henter k T /\ Hgrabrec k T.

(** The induction hypothesis: every configuration below [T]. *)
Definition Below (T : il) : Prop := forall T', olt T' T -> Pall T'.

(** ** 6. δ: the slots, and forcing *)

Lemma slot_ok : forall T g, Below T -> f_delta F g = true -> olt (glob g) T ->
  exists h, forall n M k, h <= n -> h <= M -> gidx_to_nat g <= k ->
    whnf F mr gr hk n (Gk (gidx_to_nat g) M) (gcode g) [] <> Tbot /\
    HH k M (whnf F mr gr hk n (Gk (gidx_to_nat g) M) (gcode g) []) /\
    twf (whnf F mr gr hk n (Gk (gidx_to_nat g) M) (gcode g) []) /\
    ok_eval F mr gr hk hok n (Gk (gidx_to_nat g) M) (gcode g) [] [].
Proof.
  intros T g HB Hd Ho. destruct (gcode_ok g Hd) as [Hs Hsc].
  unfold iscoped in Hsc. apply andb_prop in Hsc as [Hsc Hat]. apply andb_prop in Hsc as [Hcl Hfx].
  pose proof (proj1 (HB _ Ho (gidx_to_nat g))) as HE.
  destruct (HE (gcode g) (fun _ _ => []) (fun _ _ => []) 0 [] []) as [h Hh].
  - apply lmono_nil.
  - apply lmono_nil.
  - apply eok_nil.
  - apply lok_nil.
  - constructor.
  - constructor.
  - cbn [mkIApps]. unfold dsubst. rewrite isubst_nil. symmetry. exact Hs.
  - exact Hcl.
  - exact Hfx.
  - unfold acode. rewrite <- atoms_of_strip, Hs. apply gbelow. exact Hd.
  - exists h. intros n M k Hn HM Hk. destruct (Hh n M Hn HM) as (Hne & _ & Hfne & Hfhh & Hok). unfold whnf.
    split; [exact Hfne|]. split; [apply (HH_prefix (gidx_to_nat g) k M); auto|]. split; [|exact Hok].
    destruct (keval_sound n (Gk (gidx_to_nat g) M) (gcode g) [] []) as [Hw _]; auto using gtab_ok_Gk.
    apply (ILLazySound.force_val_ok F dA Ft mr R (kired_refl _ _ _ _)); assumption.
Qed.

Lemma force_val_nonthunk : forall v, is_thunk v = false -> force_val v = v.
Proof. intros [] H; try reflexivity; discriminate. Qed.

(** Forcing a good family whose decoding is at or below [T]. *)
Lemma force_fam : forall T k (V : vfam) h u, Below T -> vmono V h -> vok k V h -> tdec (V h h) u -> ole u T ->
  exists h', h <= h' /\ forall n M, h' <= n -> h' <= M -> force_val (V n M) <> Tbot /\ HH k M (force_val (V n M)).
Proof.
  intros T k V h u HB Hm Hok Hd Hu.
  assert (Hle : forall n M, h <= n -> h <= M -> tle (V h h) (V n M)) by (intros; apply Hm; lia).
  assert (Hnb : V h h <> Tbot) by (apply (ktwf_neq_bot F dA Ft mr R); apply Hok; lia).
  assert (Hok' : forall n M, h <= n -> h <= M -> V n M <> Tbot /\ HH k M (V n M)).
  { intros n M H1 H2. destruct (Hok n M H1 H2) as [Hw Hh]. split; [apply (ktwf_neq_bot F dA Ft mr R), Hw|exact Hh]. }
  destruct (is_thunk (V h h)) eqn:Et.
  2:{ exists h. split; [lia|]. intros n M H1 H2. rewrite force_val_nonthunk; [apply Hok'; auto|].
      rewrite (is_thunk_tle (V h h)); auto. }
  remember (V h h) as v0 eqn:E0. destruct v0 as [| | |[[og p] e] th| | | |]; try discriminate. clear Et.
  destruct og as [g|].
  - (* a global thunk: a slot of the machine table or of the thunk table *)
    destruct Gt_slots as [h0 Hh0t].
    assert (Hslot : exists hg, forall M, hg <= M -> gidx_to_nat g <= k -> f_delta F g = true ->
              whnf F mr gr hk (pred M) (Gk (gidx_to_nat g) M) (gcode g) [] <> Tbot /\
              HH k M (whnf F mr gr hk (pred M) (Gk (gidx_to_nat g) M) (gcode g) [])).
    { destruct (f_delta F g) eqn:Edel; [|exists 0; intros; discriminate].
      inversion Hd; subst u.
      assert (Ho : olt (glob g) T) by (eapply kolt_ole; [apply kolt_red; apply kc_cred, delta_step, HFt_d; exact Edel|exact Hu]).
      destruct (slot_ok T g HB Edel Ho) as [hg Hg]. exists (S hg). intros M HM Hk _.
      destruct (Hg (pred M) M k ltac:(lia) ltac:(lia) Hk) as (Hne & Hhh & _). auto. }
    destruct Hslot as [hg Hg].
    exists (Nat.max h (Nat.max hg h0)). split; [lia|]. intros n M H1 H2.
    pose proof (tle_inv _ _ (Hle n M ltac:(lia) ltac:(lia)) Hnb) as H3. try rewrite <- E0 in H3. cbn [tle1] in H3.
    destruct H3 as (e' & th' & E3 & _ & _). rewrite E3. cbn [force_val].
    destruct (Hok' n M ltac:(lia) ltac:(lia)) as [_ Hh]. rewrite E3 in Hh.
    inversion Hh as [| | | |? ? ? ? Eg| | | |? ? ? ? Hgk Eg]; subst.
    + pose proof (gget_tlink_some F mr gr hk gcode _ _ _ _ Eg) as Hgk.
      destruct (gthunk_force _ _ _ _ _ _ _ Eg) as (_ & Hdel & ->).
      destruct (Hg M ltac:(lia) ltac:(lia) Hdel) as (Hne & Hhh). auto.
    + destruct (Hh0t M ltac:(lia) _ _ _ _ _ Eg) as (Hne & Hhh). split; [exact Hne|]. apply Hhh. exact Hgk.
  - (* a local thunk: its goodness *)
    exists h. split; [lia|]. intros n M H1 H2.
    pose proof (tle_inv _ _ (Hle n M H1 H2) Hnb) as H3. try rewrite <- E0 in H3. cbn [tle1] in H3.
    destruct H3 as (e' & th' & E3 & _ & _). destruct (Hok' n M H1 H2) as [_ Hh]. rewrite E3 in Hh |- *.
    cbn [force_val]. inversion Hh; subst. auto.
Qed.

(** The forced family. *)
Lemma force_vfam : forall k (V : vfam) h u h', vmono V h -> vok k V h -> tdec (V h h) u -> h <= h' ->
  (forall n M, h' <= n -> h' <= M -> force_val (V n M) <> Tbot /\ HH k M (force_val (V n M))) ->
  exists u', R u u' /\ vmono (fun n M => force_val (V n M)) h' /\ vok k (fun n M => force_val (V n M)) h' /\
    tdec (force_val (V h' h')) u' /\ (forall n M, h' <= n -> h' <= M -> is_thunk (force_val (V n M)) = false).
Proof.
  intros k V h u h' Hm Hok Hd Hh' Hf.
  assert (Hw : forall n M, h' <= n -> h' <= M -> twf (V n M)) by (intros; apply Hok; lia).
  assert (Hfo : forall n M, h' <= n -> h' <= M -> twf (force_val (V n M)) /\ is_thunk (force_val (V n M)) = false /\
            forall T, tdec (V n M) T -> exists u, tdec (force_val (V n M)) u /\ R T u).
  { intros n M H1 H2. apply (ILLazySound.force_val_ok F dA Ft mr R (kired_refl _ _ _ _)); [apply Hw; auto|apply Hf; auto]. }
  destruct (Hfo h' h' (le_n _) (le_n _)) as (_ & _ & Hdd).
  destruct (Hdd u) as (u' & Hu' & Hr); [apply (tdec_fam V h); [exact Hm|intros; apply Hok; lia|exact Hd|lia|lia]|].
  exists u'. split; [exact Hr|]. split; [|split; [|split]].
  - intros n M n' M' H1 H2 H3 H4. destruct (force_val_mono (V n M) (V n' M')) as [E|E].
    + apply Hm; lia.
    + apply (ktwf_neq_bot F dA Ft mr R), Hw; lia.
    + exfalso. apply (proj1 (Hf n M H1 H2)). exact E.
    + exact E.
  - intros n M H1 H2. split; [apply Hfo; auto|apply Hf; auto].
  - exact Hu'.
  - intros n M H1 H2. apply Hfo; auto.
Qed.

(** A sub-evaluation without arguments. *)
Lemma sub_eval : forall k Ta a (E : lfam) M0 es, Heval1 k Ta a ->
  lmono E M0 -> eok k (fvs 0 a) E M0 -> tdecs (E M0 M0) es -> Ta = dsubst es 0 a ->
  iclosed (length es) a = true -> ifix_ok a = true -> acode k a ->
  exists h u, M0 <= h /\ R Ta u /\
    vmono (fun n M => eval F mr gr hk n (Gk k M) a (E n M) []) h /\
    vok k (fun n M => eval F mr gr hk n (Gk k M) a (E n M) []) h /\
    tdec (eval F mr gr hk h (Gk k h) a (E h h) []) u /\
    (forall n M, h <= n -> h <= M -> force_val (eval F mr gr hk n (Gk k M) a (E n M) []) <> Tbot /\
       HH k M (force_val (eval F mr gr hk n (Gk k M) a (E n M) []))) /\
    (forall n M, h <= n -> h <= M -> ok_eval F mr gr hk hok n (Gk k M) a (E n M) []).
Proof.
  intros k Ta a E M0 es HE Hm Hok Hd ET Hcl Hfx Hac.
  destruct (HE E (fun _ _ => []) M0 es [] Hm (lmono_nil M0) Hok (lok_nil k M0) Hd (tds_nil) ltac:(rewrite ET; reflexivity)
              Hcl Hfx Hac) as [h1 Hh1].
  set (h := Nat.max M0 h1).
  assert (Hlen : forall n M, M0 <= n -> M0 <= M -> length (E n M) = length es).
  { intros n M H1 H2. rewrite (length_fam E M0 n M Hm H1 H2). apply tdecs_length. exact Hd. }
  assert (Hw : forall n M, h <= n -> h <= M -> twf (eval F mr gr hk n (Gk k M) a (E n M) [])).
  { intros n M H1 H2. apply keval_sound; auto using gtab_ok_Gk.
    - eapply eok_twf; [eassumption|lia|lia].
    - rewrite Hlen by lia. exact Hcl.
    - apply Hh1; lia. }
  destruct (keval_sound h (Gk k h) a (E h h) []) as [_ Hs]; auto using gtab_ok_Gk.
  { eapply eok_twf; [eassumption|lia|lia]. }
  { rewrite Hlen by lia. exact Hcl. }
  { apply Hh1; lia. }
  destruct (Hs es []) as (u & Hu & Hr); [apply (tdecs_fam E M0); [exact Hm|exact (eok_twf _ _ _ _ Hok)|exact Hd|lia|lia]|constructor|].
  exists h, u. split; [lia|]. split; [rewrite ET; exact Hr|]. split; [|split; [|split; [|split]]].
  - intros n M n' M' H1 H2 H3 H4. apply keval_mono; [lia|apply gtle_Gk; lia|apply Hm; lia|constructor].
  - intros n M H1 H2. split; [apply Hw; auto|apply Hh1; lia].
  - exact Hu.
  - intros n M H1 H2. destruct (Hh1 n M ltac:(lia) ltac:(lia)) as (_ & _ & ? & ? & _). auto.
  - intros n M H1 H2. apply Hh1; lia.
Qed.

(** The forced part of [eval]'s statement from the unforced one. *)
Lemma eval_fhalts : forall T k t (E A : lfam) M0 es as_, Below T ->
    lmono E M0 -> lmono A M0 -> eok k (fvs 0 t) E M0 -> lok k A M0 ->
    tdecs (E M0 M0) es -> tdecs (A M0 M0) as_ -> T = mkIApps (dsubst es 0 t) as_ ->
    iclosed (length es) t = true -> ifix_ok t = true ->
    halts k (fun n M => eval F mr gr hk n (Gk k M) t (E n M) (A n M)) (OKe k t E A) ->
    fhalts k (fun n M => eval F mr gr hk n (Gk k M) t (E n M) (A n M)) (OKe k t E A).
Proof.
  intros T k t E A M0 es as_ HB HmE HmA HoE HoA HdE HdA ET Hcl Hfx [h1 Hh1].
  set (h := Nat.max M0 h1).
  set (V := fun n M => eval F mr gr hk n (Gk k M) t (E n M) (A n M)).
  assert (Hlen : forall n M, M0 <= n -> M0 <= M -> length (E n M) = length es).
  { intros n M H1 H2. rewrite (length_fam E M0 n M HmE H1 H2). apply tdecs_length. exact HdE. }
  assert (Hw : forall n M, h <= n -> h <= M -> twf (V n M)).
  { intros n M H1 H2. apply keval_sound; auto using gtab_ok_Gk.
    - eapply eok_twf; [eassumption|lia|lia].
    - eapply lok_twf; [eassumption|lia|lia].
    - rewrite Hlen by lia. exact Hcl.
    - apply Hh1; lia. }
  destruct (keval_sound h (Gk k h) t (E h h) (A h h)) as [_ Hs]; auto using gtab_ok_Gk.
  { eapply eok_twf; [eassumption|lia|lia]. }
  { eapply lok_twf; [eassumption|lia|lia]. }
  { rewrite Hlen by lia. exact Hcl. }
  { apply Hh1; lia. }
  destruct (Hs es as_) as (u & Hu & Hr).
  { apply (tdecs_fam E M0); [exact HmE|exact (eok_twf _ _ _ _ HoE)|exact HdE|lia|lia]. }
  { apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia]. }
  destruct (force_fam T k V h u) as (h' & Hh' & Hf); auto.
  - intros n M n' M' H1 H2 H3 H4. apply keval_mono; [lia|apply gtle_Gk; lia|apply HmE; lia|apply HmA; lia].
  - intros n M H1 H2. split; [apply Hw; auto|apply Hh1; lia].
  - rewrite ET. apply (kired_ole (mr_rd mr) glob Ft O). exact Hr.
  - exists h'. intros n M H1 H2. destruct (Hh1 n M ltac:(lia) ltac:(lia)) as (Ha & Hb & Hok).
    destruct (Hf n M H1 H2) as [Hc Hd]. auto.
Qed.

(** ** 7. Families of lists: heads and tails *)

Lemma firstn_In' {X} : forall n (l : list X) x, In x (firstn n l) -> In x l.
Proof. intros n l x H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H. Qed.

Lemma skipn_In' {X} : forall n (l : list X) x, In x (skipn n l) -> In x l.
Proof. intros n l x H. rewrite <- (firstn_skipn n l). apply in_or_app. right. exact H. Qed.


Lemma fam_len : forall (L : lfam) M0 ts n M, lmono L M0 -> tdecs (L M0 M0) ts -> M0 <= n -> M0 <= M ->
  length (L n M) = length ts.
Proof. intros L M0 ts n M Hm Hd H1 H2. rewrite (length_fam L M0 n M Hm H1 H2). apply tdecs_length. exact Hd. Qed.

Lemma fam_nil : forall (L : lfam) M0 n M, lmono L M0 -> tdecs (L M0 M0) [] -> M0 <= n -> M0 <= M -> L n M = [].
Proof. intros L M0 n M Hm Hd H1 H2. apply length_zero_iff_nil. rewrite (fam_len L M0 [] n M); auto. Qed.

Lemma fam_cons : forall (L : lfam) M0 t ts n M, lmono L M0 -> tdecs (L M0 M0) (t :: ts) -> M0 <= n -> M0 <= M ->
  L n M = hd Tbot (L n M) :: tl (L n M).
Proof.
  intros L M0 t ts n M Hm Hd H1 H2. pose proof (fam_len L M0 (t :: ts) n M Hm Hd H1 H2) as E.
  destruct (L n M); [discriminate|reflexivity].
Qed.

Lemma tles_hd_tl : forall l l', tles l l' -> tle (hd Tbot l) (hd Tbot l') /\ tles (tl l) (tl l') \/ l = [].
Proof. intros l l' H. destruct H as [|v v' l l' [Hv _] H]; [right; reflexivity|left; cbn; auto]. Qed.

Lemma lmono_tl : forall L M0, lmono L M0 -> lmono (fun n M => tl (L n M)) M0.
Proof.
  intros L M0 Hm n M n' M' H1 H2 H3 H4. pose proof (Hm n M n' M' H1 H2 H3 H4) as H.
  destruct H; cbn; [constructor|exact H0].
Qed.

Lemma lok_tl : forall k L M0, lok k L M0 -> lok k (fun n M => tl (L n M)) M0.
Proof.
  intros k L M0 H n M H1 H2. destruct (H n M H1 H2) as [Hw Hh].
  destruct (L n M); cbn; [split; constructor|]. inversion Hw; inversion Hh; subst. auto.
Qed.

Lemma lok_hd : forall k (L : lfam) M0 t ts, lmono L M0 -> lok k L M0 -> tdecs (L M0 M0) (t :: ts) ->
  forall n M, M0 <= n -> M0 <= M -> twf (hd Tbot (L n M)) /\ HH k M (hd Tbot (L n M)).
Proof.
  intros k L M0 t ts Hm H Hd n M H1 H2.
  destruct (H n M H1 H2) as [Hw Hh]. pose proof (fam_cons L M0 t ts n M Hm Hd H1 H2) as E.
  revert Hw Hh E. generalize (L n M). intros l Hw Hh E. rewrite E in Hw, Hh.
  inversion Hw; inversion Hh; subst. cbn. auto.
Qed.

Lemma tdecs_hd_tl : forall (L : lfam) M0 t ts, tdecs (L M0 M0) (t :: ts) ->
  tdec (hd Tbot (L M0 M0)) t /\ tdecs (tl (L M0 M0)) ts.
Proof. intros L M0 t ts H. destruct (L M0 M0); inversion H; subst. cbn. auto. Qed.

Lemma lmono_cons : forall (V : vfam) (L : lfam) M0, vmono V M0 -> lmono L M0 ->
  (forall n M, M0 <= n -> M0 <= M -> V n M <> Tbot) -> lmono (fun n M => V n M :: L n M) M0.
Proof.
  intros V L M0 HV HL Hb n M n' M' H1 H2 H3 H4. apply tles_cons; [apply HV; auto|apply Hb; auto|apply HL; auto].
Qed.

Lemma vmono_hd : forall (L : lfam) M0 t ts, lmono L M0 -> tdecs (L M0 M0) (t :: ts) ->
  vmono (fun n M => hd Tbot (L n M)) M0.
Proof.
  intros L M0 t ts Hm Hd n M n' M' H1 H2 H3 H4. pose proof (Hm n M n' M' H1 H2 H3 H4) as H.
  rewrite (fam_cons L M0 t ts n M Hm Hd H1 H2) in H. inversion H; subst. cbn. apply H7.
Qed.

(** ** 8. At a fixed decoding: bind_nest and grab on a λ *)

Lemma Pall_bind : forall T k, Pall T -> Hbind k T.
Proof. intros T k H. apply (H k). Qed.
Lemma Pall_grab : forall T k, Pall T -> Hgrab k T.
Proof. intros T k H. apply (H k). Qed.
Lemma Pall_eval : forall T k, Pall T -> Heval k T.
Proof. intros T k H. apply (H k). Qed.
Lemma Pall_apply : forall T k, Pall T -> Happly k T.
Proof. intros T k H. apply (H k). Qed.
Lemma Pall_enter : forall T k, Pall T -> Henter k T.
Proof. intros T k H. apply (H k). Qed.
Lemma Pall_grabrec : forall T k, Pall T -> Hgrabrec k T.
Proof. intros T k H. apply (H k). Qed.

Lemma bind_lam_ok : forall T k, Below T -> Hbind_on (fun t => is_lam t = true) k T.
Proof.
  intros T k HB t FN Env Rest All skip M0 es as_ Hlam Hb HmE HmR HoE HoR HoF HoA HdE HdR ET Hcl Hfx Hac.
  destruct t as [| | |na A b| | | | | | | |]; try discriminate. clear Hlam.
  destruct as_ as [|ta as'].
  - (* no argument left: the pap *)
    exists (S M0). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
    rewrite (fam_nil Rest M0 (S m) M) by (auto; lia). rewrite ubind_nest_S, uokbind_nest_S. cbv beta iota.
    split; [discriminate|]. split; [|exact I]. apply hh2_pap; [apply HoF; lia|]. apply Forall_forall. apply HoA; lia.
  - (* β *)
    destruct (tdecs_hd_tl Rest M0 ta as' HdR) as [Hta Has].
    assert (Hes : forallb (iclosed 0) es = true) by exact (tdecs_closed _ _ HdE).
    assert (Hred : CR T (mkIApps (dsubst (ta :: es) 0 b) as')).
    { rewrite ET. apply HFt_k, beta_step; auto. eapply tdec_closed; eauto. }
    assert (HP := HB _ (kolt_red _ _ _ _ _ _ Hred)).
    destruct (Pall_bind _ k HP b (fun n M => FN (S n) M) (fun n M => hd Tbot (Rest (S n) M) :: Env (S n) M)
                (fun n M => tl (Rest (S n) M)) (fun n M => All (S n) M) skip M0 (ta :: es) as') as [h' Hh'].
    + exact I.
    + exact Hb.
    + apply lmono_cons.
      * apply (vmono_S (fun n M => hd Tbot (Rest n M))). eapply vmono_hd; eauto.
      * apply lmono_S. exact HmE.
      * intros n M H1 H2. apply (ktwf_neq_bot F dA Ft mr R). apply (lok_hd k Rest M0 ta as'); auto; lia.
    + apply (lmono_S (fun n M => tl (Rest n M))), lmono_tl. exact HmR.
    + intros n M H1 H2. destruct (lok_hd k Rest M0 ta as' HmR HoR HdR (S n) M ltac:(lia) H2) as [Hw Hh].
      destruct (HoE (S n) M ltac:(lia) H2) as [HwE HhE]. split; [constructor; auto|].
      intros [|i] v Hi Hv; cbn in Hv.
      * injection Hv as <-. exact Hh.
      * apply (HhE i v); [|exact Hv]. cbn [fvs]. apply in_or_app. right. apply fvs_under1. exact Hi.
    + apply (lok_S k (fun n M => tl (Rest n M))), lok_tl. exact HoR.
    + apply gok_S. exact HoF.
    + apply glok_S. exact HoA.
    + constructor.
      * apply (tdec_fam (fun n M => hd Tbot (Rest n M)) M0); [eapply vmono_hd; eauto| |exact Hta|lia|lia].
        intros n M H1 H2. apply (lok_hd k Rest M0 ta as'); auto.
      * apply (tdecs_fam Env M0); [exact HmE|exact (eok_twf _ _ _ _ HoE)|exact HdE|lia|lia].
    + apply (tdecs_hd_tl (fun n M => Rest (S n) M) M0 ta as').
      apply (tdecs_fam Rest M0); [exact HmR|exact (lok_twf _ _ _ HoR)|exact HdR|lia|lia].
    + reflexivity.
    + cbn [length]. cbn [iclosed] in Hcl. apply andb_prop in Hcl as [_ Hcl]. exact Hcl.
    + cbn [ifix_ok] in Hfx. apply andb_prop in Hfx as [_ Hfx]. exact Hfx.
    + unfold acode in Hac |- *. cbn [atoms_of] in Hac. apply Forall_app in Hac. apply Hac.
    + exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite (fam_cons Rest M0 ta as' (S m) M) by (auto; lia). rewrite ubind_nest_S, uokbind_nest_S. cbv beta iota.
      apply (Hh' m M); lia.
Qed.

Lemma grab_lam_ok : forall T k, Below T -> Hgrab_on (fun t => is_lam t = true) k T.
Proof.
  intros T k HB t FN Rh A skip M0 es as_ Hlam HmR HmA HoR HoA HoF HdR HdA ET Hcl Hfx Hac.
  destruct t as [| | |na B b| | | | | | | |]; try discriminate.
  destruct (f_beta F) eqn:Eb.
  - destruct (bind_lam_ok T k HB (Ilam na B b) (fun n M => FN (S n) M) (fun n M => Rh (S n) M) (fun n M => A (S n) M)
                (fun n M => A (S n) M) skip M0 es as_) as [h' Hh']; auto.
    + apply (lmono_S Rh). exact HmR.
    + apply (lmono_S A). exact HmA.
    + apply (eok_S k _ Rh). exact HoR.
    + apply (lok_S k A). exact HoA.
    + apply (gok_S k FN). exact HoF.
    + apply lok_glok. apply (lok_S k A). exact HoA.
    + apply (tdecs_fam Rh M0); [exact HmR|exact (eok_twf _ _ _ _ HoR)|exact HdR|lia|lia].
    + apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia].
    + exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite ugrab_S, uokgrab_S, Eb. apply (Hh' m M); lia.
  - exists (S M0). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite ugrab_S, uokgrab_S, Eb.
    split; [discriminate|]. split; [|exact I]. apply hh2_accu.
    + apply hha2_clos. apply HoF; lia.
    + apply Forall_forall. apply HoA; lia.
Qed.

(** ** 9. Fixpoints *)

Lemma nth_tfix_env_from : forall mfix rho k j, nth_error (tfix_env_from mfix rho k) j =
  if Nat.ltb j k then Some (Tfix mfix rho (k - 1 - j)) else nth_error rho (j - k).
Proof.
  intros mfix rho k; induction k as [|k IH]; intros j; cbn [tfix_env_from].
  - rewrite Nat.sub_0_r. reflexivity.
  - destruct j as [|j]; cbn [nth_error].
    + cbn. f_equal. f_equal. lia.
    + rewrite IH. destruct (Nat.ltb_spec j k), (Nat.ltb_spec (S j) (S k)); try lia; [f_equal; f_equal; lia|reflexivity].
Qed.

Lemma fix_body_facts : forall n k mfix i d, iclosed n (Ifix mfix i) = true -> ifix_ok (Ifix mfix i) = true ->
  acode k (Ifix mfix i) -> In d mfix ->
  iclosed (length mfix + n) (fd_body d) = true /\ ifix_ok (fd_body d) = true /\ acode k (fd_body d) /\
  (forall j, In j (fvs 0 (fd_body d)) -> length mfix <= j -> In (j - length mfix) (fvs 0 (Ifix mfix i))).
Proof.
  intros n k mfix i d Hc Hf Ha Hd. cbn [iclosed ifix_ok fvs] in *. unfold acode in Ha. cbn [atoms_of] in Ha.
  rewrite forallb_forall in Hc. apply andb_prop in Hf as [_ Hf]. rewrite forallb_forall in Hf.
  specialize (Hc d Hd). specialize (Hf d Hd). destruct d as [[[na ty] ra] b]. cbn in *.
  apply andb_prop in Hc as [_ Hc]. apply andb_prop in Hf as [_ Hf].
  split; [exact Hc|]. split; [exact Hf|]. split.
  - pose proof (Forall_flat_map_in _ _ _ _ Ha Hd) as H. cbn in H. apply Forall_app in H. apply H.
  - intros j Hj Hl. apply in_flat_map. exists (na, ty, ra, b). split; [exact Hd|]. cbn. apply in_or_app. right.
    rewrite Nat.add_0_r. apply fvs_under. replace (j - length mfix + length mfix) with j by lia. exact Hj.
Qed.

Lemma envh_fixenv : forall G Ht k mfix rho i d, acode k (Ifix mfix i) -> In d mfix ->
  (forall j v, In j (fvs 0 (Ifix mfix i)) -> nth_error rho j = Some v -> hh2 G Ht k v) ->
  forall j v, In j (fvs 0 (fd_body d)) -> nth_error (tfix_env_from mfix rho (length mfix)) j = Some v -> hh2 G Ht k v.
Proof.
  intros G Ht k mfix rho i d Ha Hd He j v Hj Hv. rewrite nth_tfix_env_from in Hv.
  destruct (Nat.ltb_spec j (length mfix)).
  - injection Hv as <-. apply hh2_fix; [exact Ha|exact He].
  - apply (He (j - length mfix)); [|exact Hv]. apply in_flat_map. exists d. split; [exact Hd|].
    apply in_or_app. right. rewrite Nat.add_0_r. apply fvs_under. replace (j - length mfix + length mfix) with j by lia.
    exact Hj.
Qed.

Lemma fixenv_fam : forall k mfix i d (Rh : lfam) M0 es, In d mfix ->
  lmono Rh M0 -> eok k (fvs 0 (Ifix mfix i)) Rh M0 -> tdecs (Rh M0 M0) es ->
  iclosed (length es) (Ifix mfix i) = true -> ifix_ok (Ifix mfix i) = true -> acode k (Ifix mfix i) ->
  lmono (fun n M => tfix_env_from mfix (Rh n M) (length mfix)) M0 /\
  eok k (fvs 0 (fd_body d)) (fun n M => tfix_env_from mfix (Rh n M) (length mfix)) M0 /\
  tdecs (tfix_env_from mfix (Rh M0 M0) (length mfix)) (ifix_subst (ILStepCalc.fix_dec es mfix) ++ es).
Proof.
  intros k mfix i d Rh M0 es Hd Hm Ho HdR Hcl Hfx Hac.
  assert (Hlen : forall n M, M0 <= n -> M0 <= M -> length (Rh n M) = length es) by (intros; eapply fam_len; eauto).
  split; [|split].
  - intros n M n' M' H1 H2 H3 H4. apply tles_tfix_env_from. apply Hm; auto.
  - intros n M H1 H2. destruct (Ho n M H1 H2) as [Hw Hh]. split.
    + eapply (ktwf_tfix_env_from F dA Ft mr R mfix (Rh n M) i); [|lia]. constructor; [exact Hw| |exact Hfx].
      rewrite Hlen by auto. exact Hcl.
    + intros j v Hj Hv. eapply envh_fixenv; eauto.
  - apply tdecs_fix_env with i; [exact HdR|]. rewrite (tdecs_length _ _ HdR). exact Hcl.
Qed.

(** The fixpoint step: the recursive argument is a constructor. *)
Lemma fix_step_ok : forall T k mfix i d (FN : vfam) (Rh A : lfam) M0 es as_ a0, Below T ->
    nth_error mfix i = Some d -> f_fix F = true -> fd_rel_ok d = true -> nth_error (A M0 M0) (fd_rarg d) = Some a0 -> tis_ctor a0 = true ->
    lmono Rh M0 -> lmono A M0 -> eok k (fvs 0 (Ifix mfix i)) Rh M0 -> lok k A M0 -> gok k FN M0 ->
    tdecs (Rh M0 M0) es -> tdecs (A M0 M0) as_ -> T = mkIApps (dsubst es 0 (Ifix mfix i)) as_ ->
    iclosed (length es) (Ifix mfix i) = true -> ifix_ok (Ifix mfix i) = true -> acode k (Ifix mfix i) ->
    halts k (fun n M => grab F mr gr hk n (Gk k M) (FN n M) (fd_body d) (tfix_env_from mfix (Rh n M) (length mfix)) (A n M) true)
      (fun n M => ok_grab F mr gr hk hok n (Gk k M) (FN n M) (fd_body d) (tfix_env_from mfix (Rh n M) (length mfix)) (A n M) true).
Proof.
  intros T k mfix i d FN Rh A M0 es as_ a0 HB Hd Hf Hrl Ha0 Hc0 HmR HmA HoR HoA HoF HdR HdA ET Hcl Hfx Hac.
  pose proof (nth_error_In _ _ Hd) as HdI.
  destruct (fix_body_facts _ k mfix i d Hcl Hfx Hac HdI) as (Hcb & Hfb & Hab & _).
  destruct (fixenv_fam k mfix i d Rh M0 es HdI HmR HoR HdR Hcl Hfx Hac) as (HmF & HoF' & HdF).
  destruct (tdecs_nth _ _ _ _ HdA Ha0) as (ta & Hta & Hdta).
  assert (Hred : CR T (mkIApps (dsubst (ifix_subst (ILStepCalc.fix_dec es mfix) ++ es) 0 (fd_body d)) as_)).
  { rewrite ET. apply HFt_k. eapply ILStepCalc.fix_red_nb; eauto.
    - exact (tdecs_closed _ _ HdR).
    - eapply tis_ctor_dec'; eauto.
    - exact (tdecs_closed _ _ HdA). }
  apply (Pall_grab _ k (HB _ (kolt_red _ _ _ _ _ _ Hred)) (fd_body d) FN (fun n M => tfix_env_from mfix (Rh n M) (length mfix))
           A true M0 (ifix_subst (ILStepCalc.fix_dec es mfix) ++ es) as_ I); auto.
  rewrite length_app, length_ifix_subst, ILStepCalc.length_fix_dec. exact Hcb.
Qed.

Lemma nth_fam : forall k (A : lfam) M0 r a0, lmono A M0 -> lok k A M0 -> nth_error (A M0 M0) r = Some a0 ->
  forall n M, M0 <= n -> M0 <= M -> exists a, nth_error (A n M) r = Some a /\ tle a0 a /\ a0 <> Tbot.
Proof.
  intros k A M0 r a0 Hm Ho Ha n M H1 H2.
  assert (Hl : tles (A M0 M0) (A n M)) by (apply Hm; lia).
  destruct (tles_nth r (A M0 M0) (A n M) a0 Hl Ha) as (a & Ea & Hle & _).
  exists a. split; [exact Ea|]. split; [exact Hle|]. apply (ktwf_neq_bot F dA Ft mr R).
  destruct (Ho M0 M0 (le_n _) (le_n _)) as [Hw _]. eapply Forall_nth_error; eauto.
Qed.

Lemma ctor_test_fam : forall k (A : lfam) M0 r, lmono A M0 -> lok k A M0 -> forall n M, M0 <= n -> M0 <= M ->
  match nth_error (A n M) r with Some a => tis_ctor a | None => false end =
  match nth_error (A M0 M0) r with Some a => tis_ctor a | None => false end.
Proof.
  intros k A M0 r Hm Ho n M H1 H2. destruct (nth_error (A M0 M0) r) as [a0|] eqn:E.
  - destruct (nth_fam k A M0 r a0 Hm Ho E n M H1 H2) as (a & -> & Hle & Hnb). apply (tctor_view_tle a0 a Hle Hnb).
  - apply nth_error_None in E. rewrite <- (length_fam A M0 n M Hm H1 H2) in E.
    rewrite (proj2 (nth_error_None _ _) E). reflexivity.
Qed.

Lemma grabrec_ok : forall T k, Below T -> Hgrabrec k T.
Proof.
  intros T k HB mfix i d FN Rh A M0 es as_ Hd HmR HmA HoR HoA HoF HdR HdA ET Hcl Hfx Hac.
  pose proof (nth_error_In _ _ Hd) as HdI.
  destruct (fix_body_facts _ k mfix i d Hcl Hfx Hac HdI) as (Hcb & Hfb & Hab & _).
  assert (Hlen : forall n M, M0 <= n -> M0 <= M -> length (A n M) = length as_) by (intros; eapply fam_len; eauto).
  assert (Htest : forall n M, M0 <= n -> M0 <= M ->
    (f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length (A n M)) &&
     match nth_error (A n M) (fd_rarg d) with Some a => tis_ctor a | None => false end) =
    (f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length as_) &&
     match nth_error (A M0 M0) (fd_rarg d) with Some a => tis_ctor a | None => false end)).
  { intros n M H1 H2. rewrite Hlen, (ctor_test_fam k A M0 (fd_rarg d) HmA HoA n M H1 H2) by auto. reflexivity. }
  assert (Hfenv : forall n M, M0 <= n -> M0 <= M -> forall j v, In j (fvs 0 (fd_body d)) ->
            nth_error (tfix_env_from mfix (Rh n M) (length mfix)) j = Some v -> HH k M v).
  { intros n M H1 H2. apply envh_fixenv with i; auto. apply HoR; auto. }
  destruct (f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length as_) &&
            match nth_error (A M0 M0) (fd_rarg d) with Some a => tis_ctor a | None => false end) eqn:Et.
  - (* the recursive argument is a constructor *)
    assert (HT : forall n M, M0 <= n -> M0 <= M ->
      (f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length (A n M)) &&
       match nth_error (A n M) (fd_rarg d) with Some a => tis_ctor a | None => false end) = true)
      by exact Htest.
    pose proof Et as Et'. apply andb_prop in Et' as [Et' Ec]. apply andb_prop in Et' as [Et' _].
    apply andb_prop in Et' as [Ef Erl].
    destruct (nth_error (A M0 M0) (fd_rarg d)) as [a0|] eqn:Ea0; [|discriminate].
    destruct (f_beta F || Nat.eqb (tnest_arity (fd_body d)) 0) eqn:Eb.
    + destruct (nth_fam k A M0 (fd_rarg d) a0 HmA HoA Ea0 (S M0) M0 ltac:(lia) ltac:(lia)) as (a1 & Ea1 & Hle1 & Hnb1).
      destruct (fix_step_ok T k mfix i d (fun n M => FN (S n) M) (fun n M => Rh (S n) M) (fun n M => A (S n) M) M0 es as_ a1)
        as [h' Hh']; auto.
      * rewrite (proj1 (tctor_view_tle a0 a1 Hle1 Hnb1)). exact Ec.
      * apply (lmono_S Rh). exact HmR.
      * apply (lmono_S A). exact HmA.
      * apply (eok_S k _ Rh). exact HoR.
      * apply (lok_S k A). exact HoA.
      * apply (gok_S k FN). exact HoF.
      * apply (tdecs_fam Rh M0); [exact HmR|exact (eok_twf _ _ _ _ HoR)|exact HdR|lia|lia].
      * apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia].
      * exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
        rewrite ugrabrec_S, uokgrabrec_S, (HT (S m) M) by lia. rewrite Eb. apply (Hh' m M); lia.
    + exists (S M0). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite ugrabrec_S, uokgrabrec_S, (HT (S m) M) by lia. rewrite Eb. split; [discriminate|]. split; [|exact I].
      apply hh2_accu.
      * apply hha2_clos. apply hh2_clos; [exact Hab|]. apply Hfenv; lia.
      * apply Forall_forall. apply HoA; lia.
  - (* it is not *)
    exists (S M0). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
    rewrite ugrabrec_S, uokgrabrec_S, (Htest (S m) M) by lia.
    destruct (HoA (S m) M ltac:(lia) ltac:(lia)) as [_ HhA]. rewrite Forall_forall in HhA.
    destruct (Nat.leb_spec (length (A (S m) M)) (fd_rarg d)).
    + split; [discriminate|]. split; [|exact I]. apply hh2_pap; [apply HoF; lia|exact HhA].
    + destruct (nth_error (A (S m) M) (fd_rarg d)) as [ra|] eqn:Era; [|apply nth_error_None in Era; lia].
      split; [discriminate|]. split; [|exact I]. apply hh2_accu.
      * apply hha2_fix; [apply HhA; eapply nth_error_In; eauto|].
        apply hh2_pap; [apply HoF; lia|]. intros x Hx. apply HhA. eapply firstn_In'; eauto.
      * intros x Hx. apply HhA. eapply skipn_In'; eauto.
Qed.

Lemma nth_split' : forall {X} (l : list X) r x, nth_error l r = Some x -> l = firstn r l ++ x :: skipn (S r) l.
Proof.
  intros X l; induction l as [|y l IH]; intros [|r] x E; cbn in *; try discriminate.
  - injection E as ->. reflexivity.
  - f_equal. apply IH. exact E.
Qed.

Lemma treplace_split' : forall {X} (l : list X) r x, r < length l -> treplace r x l = firstn r l ++ x :: skipn (S r) l.
Proof.
  intros X l; induction l as [|y l IH]; intros [|r] x H; cbn in *; try lia; [reflexivity|]. f_equal. apply IH. lia.
Qed.

Lemma Forall_treplace : forall {X} (P : X -> Prop) l r x, Forall P l -> P x -> Forall P (treplace r x l).
Proof.
  intros X P l; induction l as [|y l IH]; intros [|r] x H Hx; cbn; auto; inversion H; subst; constructor; auto.
Qed.

Lemma nth_vfam : forall k (A : lfam) M0 r a0 ta, lmono A M0 -> lok k A M0 -> nth_error (A M0 M0) r = Some a0 ->
  tdec a0 ta ->
  vmono (fun n M => match nth_error (A n M) r with Some v => v | None => Tbot end) M0 /\
  vok k (fun n M => match nth_error (A n M) r with Some v => v | None => Tbot end) M0 /\
  tdec (match nth_error (A M0 M0) r with Some v => v | None => Tbot end) ta.
Proof.
  intros k A M0 r a0 ta Hm Ho Ha Hd. split; [|split].
  - intros n M n' M' H1 H2 H3 H4. destruct (nth_fam k A M0 r a0 Hm Ho Ha n M H1 H2) as (a & Ea & _ & _).
    assert (Hl : tles (A n M) (A n' M')) by (apply Hm; auto).
    destruct (tles_nth r _ _ a Hl Ea) as (a' & Ea' & Hle & _). rewrite Ea, Ea'. exact Hle.
  - intros n M H1 H2. destruct (nth_fam k A M0 r a0 Hm Ho Ha n M H1 H2) as (a & Ea & _ & _). rewrite Ea.
    destruct (Ho n M H1 H2) as [Hw Hh]. split; eapply Forall_nth_error; eauto.
  - rewrite Ha. exact Hd.
Qed.

Lemma enter_ok : forall T k, Below T -> Hgrabrec k T -> Henter k T.
Proof.
  intros T k HB HGR mfix i FN Rh A skip M0 es as_ HmR HmA HoR HoA HoF HdR HdA ET Hcl Hfx Hac Hskip.
  destruct (nth_error mfix i) as [d|] eqn:Hd.
  2:{ exfalso. cbn [ifix_ok] in Hfx. apply andb_prop in Hfx as [Hi _]. apply andb_prop in Hi as [Hi _]. apply Nat.ltb_lt in Hi.
      apply nth_error_None in Hd. lia. }
  assert (Hlen : forall n M, M0 <= n -> M0 <= M -> length (A n M) = length as_) by (intros; eapply fam_len; eauto).
  assert (HmR' := lmono_S Rh M0 HmR). assert (HmA' := lmono_S A M0 HmA).
  assert (HoR' := eok_S k _ Rh M0 HoR). assert (HoA' := lok_S k A M0 HoA). assert (HoF' := gok_S k FN M0 HoF).
  assert (HdR' : tdecs (Rh (S M0) M0) es)
    by (apply (tdecs_fam Rh M0); [exact HmR|exact (eok_twf _ _ _ _ HoR)|exact HdR|lia|lia]).
  assert (HdA' : tdecs (A (S M0) M0) as_)
    by (apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia]).
  destruct skip.
  - (* a skip pap: the fixpoint step *)
    destruct (Hskip eq_refl) as (Hf & d' & a0 & Hd' & Hrl & Ha0 & Hc0). rewrite ?Hd in Hd'. injection Hd' as <-.
    destruct (nth_fam k A M0 (fd_rarg d) a0 HmA HoA Ha0 (S M0) M0 ltac:(lia) ltac:(lia)) as (a1 & Ea1 & Hle1 & Hnb1).
    destruct (fix_step_ok T k mfix i d (fun n M => FN (S n) M) (fun n M => Rh (S n) M) (fun n M => A (S n) M) M0 es as_ a1)
      as [h' Hh']; auto.
    { rewrite (proj1 (tctor_view_tle a0 a1 Hle1 Hnb1)). exact Hc0. }
    exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
    rewrite uenter_fix_S, ?uokenter_fix_S, Hd. apply (Hh' m M); lia.
  - destruct (f_fix F && fd_rel_ok d && Nat.ltb (fd_rarg d) (length as_)) eqn:Et.
    + apply andb_prop in Et as [Et Er]. apply andb_prop in Et as [Ef Erl]. apply Nat.ltb_lt in Er.
      destruct (nth_error (A M0 M0) (fd_rarg d)) as [a0|] eqn:Ea0.
      2:{ exfalso. apply nth_error_None in Ea0. rewrite (tdecs_length _ _ HdA) in Ea0. lia. }
      destruct (tdecs_nth _ _ _ _ HdA Ea0) as (ta & Hta & Hdta).
      assert (Hnb0 : a0 <> Tbot).
      { apply (ktwf_neq_bot F dA Ft mr R). destruct (HoA M0 M0 (le_n _) (le_n _)) as [Hw _]. eapply Forall_nth_error; eauto. }
      destruct (is_thunk a0) eqn:Eth.
      * (* a thunk: forced, then grabrec on the forced value *)
        destruct (nth_vfam k A M0 (fd_rarg d) a0 ta HmA HoA Ea0 Hdta) as (HmV & HoV & HdV).
        set (V := fun n M => match nth_error (A n M) (fd_rarg d) with Some v => v | None => Tbot end) in *.
        destruct (force_fam T k V M0 ta HB HmV HoV HdV) as (h1 & Hh1 & Hf1).
        { right. rewrite ET. apply kolt_mkIApps_arg. eapply nth_error_In; eauto. }
        destruct (force_vfam k V M0 ta h1 HmV HoV HdV Hh1 Hf1) as (u' & Hr' & HmW & HoW & HdW & HtW).
        set (as2 := firstn (fd_rarg d) as_ ++ u' :: skipn (S (fd_rarg d)) as_).
        assert (HR : R T (mkIApps (dsubst es 0 (Ifix mfix i)) as2)).
        { rewrite ET. rewrite (nth_split' as_ (fd_rarg d) ta Hta) at 1. apply ired_mkIApps_arg. exact Hr'. }
        assert (HG : Hgrabrec k (mkIApps (dsubst es 0 (Ifix mfix i)) as2)).
        { destruct (kired_ole _ _ _ _ _ _ HR) as [E|Ho]; [rewrite E; exact HGR|exact (Pall_grabrec _ k (HB _ Ho))]. }
        set (A2 := fun n M => treplace (fd_rarg d) (force_val (V (S n) M)) (A (S n) M)).
        destruct (HG mfix i d (fun n M => FN (S n) M) (fun n M => Rh (S n) M) A2 h1 es as2 Hd) as [h' Hh'].
        -- apply (lmono_up _ M0); [lia|exact HmR'].
        -- intros n M n' M' H1 H2 H3 H4. unfold A2. apply tles_treplace.
           ++ apply HmW; lia.
           ++ apply Hf1; lia.
           ++ apply HmA; lia.
        -- apply (eok_up k _ _ M0); [lia|exact HoR'].
        -- intros n M H1 H2. unfold A2. destruct (HoA (S n) M ltac:(lia) ltac:(lia)) as [Hw Hh].
           destruct (HoW (S n) M ltac:(lia) ltac:(lia)) as [Hw' Hh']. split; apply Forall_treplace; auto.
        -- apply (gok_up k _ M0); [lia|exact HoF'].
        -- apply (tdecs_fam Rh M0); [exact HmR|exact (eok_twf _ _ _ _ HoR)|exact HdR|lia|lia].
        -- unfold A2, as2. rewrite treplace_split' by (rewrite Hlen by lia; lia).
           assert (HdAh : tdecs (A (S h1) h1) as_)
             by (apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia]).
           apply tdecs_app; [apply tdecs_split; exact HdAh|]. constructor; [|apply tdecs_split; exact HdAh].
           apply (tdec_fam (fun n M => force_val (V n M)) h1); [exact HmW|intros; apply HoW; auto|exact HdW|lia|lia].
        -- reflexivity.
        -- exact Hcl.
        -- exact Hfx.
        -- exact Hac.
        -- exists (S (Nat.max h1 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
           rewrite uenter_fix_S, ?uokenter_fix_S, Hd. cbv iota. rewrite Hlen by lia. rewrite Ef, Erl. apply Nat.ltb_lt in Er. rewrite Er.
           cbv iota beta.
           destruct (nth_fam k A M0 (fd_rarg d) a0 HmA HoA Ea0 (S m) M ltac:(lia) ltac:(lia)) as (a & Ea & Hle & _).
           assert (EV : V (S m) M = a) by (unfold V; rewrite Ea; reflexivity).
           pose proof (Hf1 (S m) M ltac:(lia) ltac:(lia)) as [Hfb _]. rewrite EV in Hfb.
           pose proof (Hh' m M ltac:(lia) ltac:(lia)) as HH'. cbv beta in HH'. unfold A2 in HH'. rewrite EV in HH'.
           rewrite Ea. rewrite <- (is_thunk_tle a0 a Hle Hnb0) in Eth.
           destruct a as [| | |gh th| | | |]; try discriminate. cbn [force_val] in Hfb, HH'.
           destruct (Thunk.force th) eqn:Efth; [| | | | | | |contradiction]; cbn [is_bot]; exact HH'.
      * (* not a thunk *)
        destruct (HGR mfix i d (fun n M => FN (S n) M) (fun n M => Rh (S n) M) (fun n M => A (S n) M) M0 es as_ Hd)
          as [h' Hh']; auto.
        exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
        rewrite uenter_fix_S, ?uokenter_fix_S, Hd. cbv iota. rewrite Hlen by lia. rewrite Ef, Erl. apply Nat.ltb_lt in Er. rewrite Er.
        cbv iota beta.
        destruct (nth_fam k A M0 (fd_rarg d) a0 HmA HoA Ea0 (S m) M ltac:(lia) ltac:(lia)) as (a & Ea & Hle & _).
        pose proof (Hh' m M ltac:(lia) ltac:(lia)) as HH'. cbv beta in HH'.
        rewrite Ea. rewrite <- (is_thunk_tle a0 a Hle Hnb0) in Eth.
        destruct a; try discriminate; exact HH'.
    + destruct (HGR mfix i d (fun n M => FN (S n) M) (fun n M => Rh (S n) M) (fun n M => A (S n) M) M0 es as_ Hd)
        as [h' Hh']; auto.
      exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite uenter_fix_S, ?uokenter_fix_S, Hd. cbv iota. rewrite Hlen by lia. rewrite Et. apply (Hh' m M); lia.
Qed.

(** ** 10. Thunks of payloads below [T] *)

Lemma mkthunk_ok : forall k p (E : lfam) M0 es, Heval1 k (dsubst es 0 p) p ->
  lmono E M0 -> eok k (fvs 0 p) E M0 -> tdecs (E M0 M0) es ->
  iclosed (length es) p = true -> ifix_ok p = true -> acode k p ->
  exists h, forall n M, h <= n -> h <= M -> HH k M (mkthunk F mr gr hk n (Gk k M) p (E n M)) /\
    ok_mkthunk F mr gr hk hok n (Gk k M) p (E n M).
Proof.
  intros k p E M0 es HE Hm Ho Hd Hcl Hfx Hac.
  destruct (sub_eval k (dsubst es 0 p) p (fun n M => E (S n) M) M0 es HE) as (h1 & u & Hh1 & _ & _ & _ & _ & Hf & Hok); auto.
  - apply (lmono_S E). exact Hm.
  - apply (eok_S k _ E). exact Ho.
  - apply (tdecs_fam E M0); [exact Hm|exact (eok_twf _ _ _ _ Ho)|exact Hd|lia|lia].
  - exists (S h1). intros n M H1 H2. destruct n as [|m]; [lia|]. rewrite umkthunk_S, ?uokmkthunk_S.
    split; [|apply Hok; lia].
    destruct (Hf m M ltac:(lia) ltac:(lia)) as [Hne Hh]. apply hh2_thunk; rewrite Thunk.force_delay; assumption.
Qed.

Lemma mkthunks_ok : forall k ps (E : lfam) M0 es,
  Forall (fun p => Heval1 k (dsubst es 0 p) p /\ iclosed (length es) p = true /\ ifix_ok p = true /\ acode k p) ps ->
  lmono E M0 -> eok k (flat_map (fvs 0) ps) E M0 -> tdecs (E M0 M0) es ->
  exists h, forall n M, h <= n -> h <= M -> Forall (HH k M) (mkthunks F mr gr hk n (Gk k M) ps (E n M)) /\
    ok_mkthunks F mr gr hk hok n (Gk k M) ps (E n M).
Proof.
  intros k ps; induction ps as [|p ps IH]; intros E M0 es Hps Hm Ho Hd.
  - exists 1. intros n M H1 _. destruct n as [|n]; [lia|]. rewrite umkthunks_S_nil, uokmkthunks_S_nil. split; constructor.
  - inversion Hps as [|? ? (HE & Hcl & Hfx & Hac) Hps']; subst.
    assert (Ho1 : eok k (fvs 0 p) (fun n M => E (S n) M) M0).
    { intros n M H1 H2. destruct (Ho (S n) M ltac:(lia) H2) as [Hw Hh]. split; [exact Hw|].
      intros i v Hi Hv. apply (Hh i v); [cbn; apply in_or_app; left; exact Hi|exact Hv]. }
    assert (Ho2 : eok k (flat_map (fvs 0) ps) (fun n M => E (S n) M) M0).
    { intros n M H1 H2. destruct (Ho (S n) M ltac:(lia) H2) as [Hw Hh]. split; [exact Hw|].
      intros i v Hi Hv. apply (Hh i v); [cbn; apply in_or_app; right; exact Hi|exact Hv]. }
    assert (Hd' : tdecs (E (S M0) M0) es)
      by (apply (tdecs_fam E M0); [exact Hm|exact (eok_twf _ _ _ _ Ho)|exact Hd|lia|lia]).
    destruct (mkthunk_ok k p (fun n M => E (S n) M) M0 es HE (lmono_S E M0 Hm) Ho1 Hd' Hcl Hfx Hac) as [h1 Hh1].
    destruct (IH (fun n M => E (S n) M) M0 es Hps' (lmono_S E M0 Hm) Ho2 Hd') as [h2 Hh2].
    exists (S (Nat.max h1 h2)). intros n M H1 H2. destruct n as [|m]; [lia|]. rewrite umkthunks_S_cons, ?uokmkthunks_S_cons.
    destruct (Hh1 m M ltac:(lia) ltac:(lia)), (Hh2 m M ltac:(lia) ltac:(lia)). split; [constructor|split]; assumption.
Qed.

(** ** 11. Shapes along a family *)

Section Shapes.
Variables (V : vfam) (M0 : nat).
Hypothesis HmV : vmono V M0.
Hypothesis Hnb : forall n M, M0 <= n -> M0 <= M -> V n M <> Tbot.

Lemma shape_step : forall n M n' M', M0 <= n -> M0 <= M -> n <= n' -> M <= M' -> tle1 (V n M) (V n' M').
Proof. intros. apply tle_inv; [apply HmV; auto|apply Hnb; auto]. Qed.

Definition p_env (v : tvalue) : list tvalue :=
  match v with Tclos _ rho | Tfix _ rho _ => rho | _ => [] end.

Lemma proj_clos : forall t rho0, V M0 M0 = Tclos t rho0 ->
  (forall n M, M0 <= n -> M0 <= M -> V n M = Tclos t (p_env (V n M))) /\ lmono (fun n M => p_env (V n M)) M0.
Proof.
  intros t rho0 E0.
  assert (EV : forall n M, M0 <= n -> M0 <= M -> V n M = Tclos t (p_env (V n M))).
  { intros n M H1 H2. pose proof (shape_step M0 M0 n M (le_n _) (le_n _) H1 H2) as H. rewrite E0 in H.
    destruct H as (rho & -> & _). reflexivity. }
  split; [exact EV|]. intros n M n' M' H1 H2 H3 H4. pose proof (shape_step n M n' M' H1 H2 H3 H4) as H.
  rewrite (EV n M) in H by auto. destruct H as (rho & E & Hl). rewrite E. exact Hl.
Qed.

Lemma proj_fix : forall mfix rho0 i, V M0 M0 = Tfix mfix rho0 i ->
  (forall n M, M0 <= n -> M0 <= M -> V n M = Tfix mfix (p_env (V n M)) i) /\ lmono (fun n M => p_env (V n M)) M0.
Proof.
  intros mfix rho0 i E0.
  assert (EV : forall n M, M0 <= n -> M0 <= M -> V n M = Tfix mfix (p_env (V n M)) i).
  { intros n M H1 H2. pose proof (shape_step M0 M0 n M (le_n _) (le_n _) H1 H2) as H. rewrite E0 in H.
    destruct H as (rho & -> & _). reflexivity. }
  split; [exact EV|]. intros n M n' M' H1 H2 H3 H4. pose proof (shape_step n M n' M' H1 H2 H3 H4) as H.
  rewrite (EV n M) in H by auto. destruct H as (rho & E & Hl). rewrite E. exact Hl.
Qed.

Definition p_fn (v : tvalue) : tvalue := match v with Tpap f _ _ => f | _ => Tbot end.
Definition p_args (v : tvalue) : list tvalue :=
  match v with Tpap _ a _ => a | Tblock _ _ _ _ a => a | Taccu _ a => a | _ => [] end.

Lemma proj_pap : forall f0 a0 skip, V M0 M0 = Tpap f0 a0 skip ->
  (forall n M, M0 <= n -> M0 <= M -> V n M = Tpap (p_fn (V n M)) (p_args (V n M)) skip) /\
  vmono (fun n M => p_fn (V n M)) M0 /\ lmono (fun n M => p_args (V n M)) M0.
Proof.
  intros f0 a0 skip E0.
  assert (EV : forall n M, M0 <= n -> M0 <= M -> V n M = Tpap (p_fn (V n M)) (p_args (V n M)) skip).
  { intros n M H1 H2. pose proof (shape_step M0 M0 n M (le_n _) (le_n _) H1 H2) as H. rewrite E0 in H.
    destruct H as (f & a & -> & _). reflexivity. }
  split; [exact EV|]. split; intros n M n' M' H1 H2 H3 H4; pose proof (shape_step n M n' M' H1 H2 H3 H4) as H;
    rewrite (EV n M) in H by auto; destruct H as (f & a & E & Hf & Ha); rewrite E; assumption.
Qed.

Definition p_prho (v : tvalue) : list tvalue := match v with Tblock _ _ _ prho _ => prho | _ => [] end.

Lemma proj_blk : forall r np bt prho0 fs0, V M0 M0 = Tblock r np bt prho0 fs0 ->
  (forall n M, M0 <= n -> M0 <= M -> V n M = Tblock r np bt (p_prho (V n M)) (p_args (V n M))) /\
  lmono (fun n M => p_prho (V n M)) M0 /\ lmono (fun n M => p_args (V n M)) M0.
Proof.
  intros r np bt prho0 fs0 E0.
  assert (EV : forall n M, M0 <= n -> M0 <= M -> V n M = Tblock r np bt (p_prho (V n M)) (p_args (V n M))).
  { intros n M H1 H2. pose proof (shape_step M0 M0 n M (le_n _) (le_n _) H1 H2) as H. rewrite E0 in H.
    destruct H as (p & a & -> & _). reflexivity. }
  split; [exact EV|]. split; intros n M n' M' H1 H2 H3 H4; pose proof (shape_step n M n' M' H1 H2 H3 H4) as H;
    rewrite (EV n M) in H by auto; destruct H as (p & a & E & Hp & Ha); rewrite E; assumption.
Qed.

Definition p_atom (v : tvalue) : tatom := match v with Taccu a _ => a | _ => TAid gidx_first end.

Lemma proj_accu : forall a0 args0, V M0 M0 = Taccu a0 args0 ->
  (forall n M, M0 <= n -> M0 <= M -> V n M = Taccu (p_atom (V n M)) (p_args (V n M))).
Proof.
  intros a0 args0 E0 n M H1 H2. pose proof (shape_step M0 M0 n M (le_n _) (le_n _) H1 H2) as H. rewrite E0 in H.
  destruct H as (a & args & -> & _). reflexivity.
Qed.

End Shapes.

(** ** 12. apply *)

Definition Happly_nt (k : nat) (T : il) : Prop :=
  forall (V : vfam) (A : lfam) M0 u as_, is_thunk (V M0 M0) = false ->
    vmono V M0 -> lmono A M0 -> vok k V M0 -> lok k A M0 ->
    tdec (V M0 M0) u -> tdecs (A M0 M0) as_ -> T = mkIApps u as_ ->
    halts k (fun n M => apply F mr gr hk n (Gk k M) (V n M) (A n M)) (fun n M => ok_apply F mr gr hk hok n (Gk k M) (V n M) (A n M)).

(** *** T2: the quotient step of [apply] *)

Lemma nth_tdecs : forall vs ts i t, tdecs vs ts -> nth_error ts i = Some t -> exists v, nth_error vs i = Some v /\ tdec v t.
Proof.
  intros vs ts i t H; revert i; induction H as [|v vs t0 ts Hv Hs IH]; intros i E; destruct i; cbn in E; try discriminate.
  - injection E as <-. exists v. split; [reflexivity|exact Hv].
  - cbn. apply IH. exact E.
Qed.

Lemma quot_pos_shape : forall (V : vfam) M0, vmono V M0 -> (forall n M, M0 <= n -> M0 <= M -> V n M <> Tbot) ->
  forall at0 old0, V M0 M0 = Taccu at0 old0 -> forall n M, M0 <= n -> M0 <= M ->
  quot_pos gr (p_atom (V n M)) = quot_pos gr at0 /\ (forall q, at0 = TAid q -> p_atom (V n M) = TAid q).
Proof.
  intros V M0 HmV Hnb at0 old0 E0 n M H1 H2.
  pose proof (shape_step V M0 HmV Hnb M0 M0 n M (le_n _) (le_n _) H1 H2) as H. rewrite E0 in H.
  destruct H as (a & args & -> & Ha & _). cbn [p_atom].
  destruct at0; cbn in Ha;
    first [ subst; split; [reflexivity|intros q' Eq; exact Eq]
          | destruct Ha as (? & -> & _); split; [reflexivity|discriminate]
          | destruct Ha as (? & ? & -> & _); split; [reflexivity|discriminate] ].
Qed.

Lemma quot_mk_arg_tle' : forall w w', tle w w' -> w <> Tbot ->
  match quot_mk_arg gr w with
  | Some m3 => exists m3', quot_mk_arg gr w' = Some m3' /\ tle m3 m3' /\ (m3 = Tbot -> m3' = Tbot)
  | None => quot_mk_arg gr w' = None
  end.
Proof.
  intros w w' H Hnb. pose proof (tle_inv w w' H Hnb) as H1.
  destruct w as [t rho|f args s|mfix rho i|[[og p] e] th|r np bt prho fs|na a b|x args|]; cbn in H1;
    try (destruct H1 as (? & -> & _); reflexivity);
    try (destruct H1 as (? & ? & -> & _); reflexivity);
    [|congruence].
  destruct H1 as (x' & args' & -> & Hx & Hs). cbn [quot_mk_arg].
  destruct x; cbn in Hx; try (destruct Hx as (? & -> & _); reflexivity);
    try (destruct Hx as (? & ? & -> & _); reflexivity); try (subst; reflexivity).
  subst x'. destruct Hs as [|y1 y1' l l' _ Hs]; [reflexivity|]. destruct Hs as [|y2 y2' l l' _ Hs]; [reflexivity|].
  destruct Hs as [|y3 y3' l l' [H3 B3] Hs]; [reflexivity|]. destruct Hs as [|y4 y4' l l' _ Hs]; [|reflexivity].
  destruct (gr_quot gr g) as [[| |]|]; try reflexivity. exists y3'. auto.
Qed.

Lemma apply_quot_ok : forall k (V : vfam) (A : lfam) M0 q ts0 TA p,
  (forall T', olt T' (mkIApps (Iatom q) (ts0 ++ TA)) -> Pall T') ->
  SNk (mkIApps (Iatom q) (ts0 ++ TA)) ->
  quot_pos gr (TAid q) = Some p ->
  vmono V M0 -> vok k V M0 -> lmono A M0 -> lok k A M0 -> TA <> [] ->
  (forall n M, M0 <= n -> M0 <= M -> V n M = Taccu (TAid q) (p_args (V n M))) ->
  tdecs (p_args (V M0 M0)) ts0 -> tdecs (A M0 M0) TA ->
  halts k (fun n M => apply F mr gr hk n (Gk k M) (V n M) (A n M))
    (fun n M => ok_apply F mr gr hk hok n (Gk k M) (V n M) (A n M)).
Proof.
  intros k V A M0 q ts0 TA p HB HSN Eqp HmV HoV HmA HoA HTA EV Hd0 HdA.
  destruct (ILLazySound.quot_pos_some _ _ _ Eqp) as (q' & Eq' & Hp3). injection Eq' as <-.
  set (TS := ts0 ++ TA).
  (* the accumulator's arguments along the family *)
  assert (HmP : lmono (fun n M => p_args (V n M)) M0).
  { intros n M n' M' H1 H2 H3 H4. pose proof (HmV n M n' M' H1 H2 H3 H4) as H.
    rewrite (EV n M H1 H2) in H. rewrite (EV n' M' ltac:(lia) ltac:(lia)) in H |- *.
    apply tle_inv in H; [|discriminate]. destruct H as (a' & args' & E & _ & Hs). injection E as _ E'. rewrite E'. exact Hs. }
  assert (HoP : lok k (fun n M => p_args (V n M)) M0).
  { intros n M H1 H2. destruct (HoV n M H1 H2) as [Hw Hh]. rewrite (EV n M H1 H2) in Hw, Hh.
    inversion Hw as [| | | | | |? ? _ Hws]; subst. inversion Hh as [| | | | | | |? ? _ Hhs|]; subst.
    split; [exact Hws|apply Forall_forall; exact Hhs]. }
  set (ALL := fun n M => p_args (V (S n) M) ++ A (S n) M).
  assert (HmALL : lmono ALL M0).
  { intros n M n' M' H1 H2 H3 H4. apply tles_app; [apply HmP|apply HmA]; lia. }
  assert (HoALL : lok k ALL M0).
  { intros n M H1 H2. destruct (HoP (S n) M ltac:(lia) H2) as [Hw1 Hh1]. destruct (HoA (S n) M ltac:(lia) H2) as [Hw2 Hh2].
    split; apply Forall_app; split; assumption. }
  assert (HdALL : tdecs (ALL M0 M0) TS).
  { apply tdecs_app.
    - apply (tdecs_fam (fun n M => p_args (V n M)) M0); [exact HmP|exact (lok_twf _ _ _ HoP)|exact Hd0|lia|lia].
    - apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia]. }
  assert (HlALL : forall n M, M0 <= n -> M0 <= M -> length (ALL n M) = length TS)
    by (intros; apply (fam_len ALL M0 TS n M HmALL HdALL); auto).
  (* the unfolding of [apply] at [S m] *)
  assert (HA : forall m M, M0 <= m -> M0 <= M -> A (S m) M = hd Tbot (A (S m) M) :: tl (A (S m) M)).
  { intros m M H1 H2. destruct TA as [|ta as']; [contradiction|]. eapply fam_cons; eauto; lia. }
  assert (Hunf : forall m M, M0 <= m -> M0 <= M ->
    apply F mr gr hk (S m) (Gk k M) (V (S m) M) (A (S m) M) =
      match nth_error (ALL m M) p, nth_error (ALL m M) 3 with
      | Some node, Some fn =>
          match hk_whnf hk m (Gk k M) node with
          | Some w =>
              match quot_mk_arg gr w with
              | Some m3 => apply F mr gr hk m (Gk k M) fn (m3 :: skipn (S p) (ALL m M))
              | None => Taccu (TAid q) (ALL m M)
              end
          | None => Tbot
          end
      | _, _ => Taccu (TAid q) (ALL m M)
      end /\
    ok_apply F mr gr hk hok (S m) (Gk k M) (V (S m) M) (A (S m) M) =
      match nth_error (ALL m M) p, nth_error (ALL m M) 3 with
      | Some node, Some fn =>
          hok_whnf hok m (Gk k M) node /\
          match hk_whnf hk m (Gk k M) node with
          | Some w =>
              match quot_mk_arg gr w with
              | Some m3 => ok_apply F mr gr hk hok m (Gk k M) fn (m3 :: skipn (S p) (ALL m M))
              | None => True
              end
          | None => True
          end
      | _, _ => True
      end).
  { intros m M H1 H2. rewrite (HA m M H1 H2). rewrite uapply_S, uokapply_S. rewrite (EV (S m) M) by lia.
    rewrite Eqp. rewrite <- (HA m M H1 H2). split; reflexivity. }
  assert (Hstuck : forall m M, M0 <= m -> M0 <= M -> HH k M (Taccu (TAid q) (ALL m M))).
  { intros m M H1 H2. apply hh2_accu; [constructor|]. apply Forall_forall. apply HoALL; lia. }
  destruct (nth_error TS p) as [Tn|] eqn:En.
  2:{ (* too few arguments: the accumulator *)
      exists (S M0). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      destruct (Hunf m M ltac:(lia) ltac:(lia)) as [E1 E2]. rewrite E1, E2.
      assert (Hn : nth_error (ALL m M) p = None) by (apply nth_error_None; rewrite HlALL by lia; apply nth_error_None; exact En).
      rewrite Hn. split; [discriminate|]. split; [apply Hstuck; lia|exact I]. }
  destruct (nth_error TS 3) as [T3|] eqn:E3.
  2:{ exfalso. apply nth_error_None in E3. assert (p < length TS) by (apply nth_error_Some; congruence). lia. }
  destruct (nth_tdecs _ _ _ _ HdALL En) as (n0 & En0 & Hdn0).
  destruct (nth_tdecs _ _ _ _ HdALL E3) as (f0 & Ef0 & Hdf0).
  destruct (nth_vfam k ALL M0 p n0 Tn HmALL HoALL En0 Hdn0) as (HmN & HoN & HdN).
  destruct (nth_vfam k ALL M0 3 f0 T3 HmALL HoALL Ef0 Hdf0) as (HmF & HoF & HdF).
  set (NODE := fun n M => match nth_error (ALL n M) p with Some v => v | None => Tbot end) in *.
  set (FN := fun n M => match nth_error (ALL n M) 3 with Some v => v | None => Tbot end) in *.
  assert (EN : forall n M, M0 <= n -> M0 <= M -> nth_error (ALL n M) p = Some (NODE n M)).
  { intros n M H1 H2. destruct (nth_fam k ALL M0 p n0 HmALL HoALL En0 n M H1 H2) as (a & Ea & _). unfold NODE. rewrite Ea. reflexivity. }
  assert (EF : forall n M, M0 <= n -> M0 <= M -> nth_error (ALL n M) 3 = Some (FN n M)).
  { intros n M H1 H2. destruct (nth_fam k ALL M0 3 f0 HmALL HoALL Ef0 n M H1 H2) as (a & Ea & _). unfold FN. rewrite Ea. reflexivity. }
  assert (HTn : olt Tn (mkIApps (Iatom q) TS)) by (apply kolt_mkIApps_arg; eapply nth_error_In; exact En).
  (* the node's weak head *)
  destruct (HT_whnf k NODE M0 Tn HmN HoN HdN (SNk_olt _ _ HSN HTn)) as [h1 Hh1].
  set (h2 := Nat.max M0 h1).
  set (W := fun n M => match hk_whnf hk n (Gk k M) (NODE n M) with Some w => w | None => Tbot end).
  assert (EW : forall n M, h2 <= n -> h2 <= M -> hk_whnf hk n (Gk k M) (NODE n M) = Some (W n M) /\ HH k M (W n M)).
  { intros n M H1 H2. destruct (Hh1 n M ltac:(lia) ltac:(lia)) as ((w & Ew & Hw) & _). unfold W. rewrite Ew. auto. }
  assert (HnbN : forall n M, M0 <= n -> M0 <= M -> NODE n M <> Tbot) by (intros; apply (ktwf_neq_bot F dA Ft mr R); apply HoN; auto).
  assert (HmW : vmono W h2).
  { intros n M n' M' H1 H2 H3 H4. destruct (EW n M H1 H2) as [Ew _].
    destruct (HK_whnf_mono n n' (Gk k M) (Gk k M') (NODE n M) (NODE n' M') (W n M) H3 (gtle_Gk k M M' H4)
                (HmN n M n' M' ltac:(lia) ltac:(lia) H3 H4) (fun E => False_ind _ (HnbN n M ltac:(lia) ltac:(lia) E)) Ew)
      as (w' & Ew' & Hle).
    destruct (EW n' M' ltac:(lia) ltac:(lia)) as [Ew'' _]. rewrite Ew'' in Ew'. injection Ew' as <-. exact Hle. }
  assert (HwW : forall n M, h2 <= n -> h2 <= M -> twf (W n M) /\ forall T, tdec (NODE n M) T -> exists u, tdec (W n M) u /\ R T u).
  { intros n M H1 H2. destruct (EW n M H1 H2) as [Ew _]. apply (KS_whnf n (Gk k M) (NODE n M) (W n M) Ew (gtab_ok_Gk k M)).
    apply HoN; lia. }
  assert (HoW : vok k W h2) by (intros n M H1 H2; split; [apply HwW; auto|apply EW; auto]).
  assert (HnbW : forall n M, h2 <= n -> h2 <= M -> W n M <> Tbot) by (intros; apply (ktwf_neq_bot F dA Ft mr R); apply HoW; auto).
  assert (HdN2 : tdec (NODE h2 h2) Tn) by (apply (tdec_fam NODE M0); [exact HmN|intros; apply HoN; auto|exact HdN|lia|lia]).
  destruct (proj2 (HwW h2 h2 (le_n _) (le_n _)) Tn HdN2) as (uW & HuW & HRW).
  (* the [Quot.mk] test, fixed along the family *)
  assert (HQ : forall n M, h2 <= n -> h2 <= M ->
            match quot_mk_arg gr (W h2 h2) with
            | Some m3 => exists m3', quot_mk_arg gr (W n M) = Some m3' /\ tle m3 m3' /\ (m3 = Tbot -> m3' = Tbot)
            | None => quot_mk_arg gr (W n M) = None
            end).
  { intros n M H1 H2. apply quot_mk_arg_tle'; [apply HmW; lia|apply HnbW; lia]. }
  destruct (quot_mk_arg gr (W h2 h2)) as [m30|] eqn:Em.
  2:{ (* not a [Quot.mk] spine: the accumulator, the node not replaced *)
      exists (S h2). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      destruct (Hunf m M ltac:(lia) ltac:(lia)) as [E1 E2]. rewrite E1, E2, (EN m M), (EF m M) by lia.
      destruct (EW m M ltac:(lia) ltac:(lia)) as [Ew _]. rewrite Ew, (HQ m M) by lia.
      split; [discriminate|]. split; [apply Hstuck; lia|]. split; [|exact I]. apply (Hh1 m M); lia. }
  destruct (ILLazySound.quot_mk_arg_some _ _ _ Em) as (mk & m1 & m2 & EW0 & Hmk).
  (* the third argument of the spine, along the family *)
  set (M3 := fun n M => match quot_mk_arg gr (W n M) with Some v => v | None => Tbot end).
  assert (EM3 : forall n M, h2 <= n -> h2 <= M -> quot_mk_arg gr (W n M) = Some (M3 n M)).
  { intros n M H1 H2. destruct (HQ n M H1 H2) as (m3' & E & _). unfold M3. rewrite E. reflexivity. }
  assert (HwM3 : forall n M, h2 <= n -> h2 <= M -> twf (M3 n M) /\ HH k M (M3 n M)).
  { intros n M H1 H2. pose proof (EM3 n M H1 H2) as E. destruct (ILLazySound.quot_mk_arg_some _ _ _ E) as (mk' & m1' & m2' & EWn & _).
    destruct (HoW n M H1 H2) as [Hw Hh]. rewrite EWn in Hw, Hh.
    inversion Hw as [| | | | | |? ? _ Hws]; subst. inversion Hh as [| | | | | | |? ? _ Hhs|]; subst.
    split; [inversion Hws as [|? ? _ Hws1]; subst; inversion Hws1 as [|? ? _ Hws2]; subst; inversion Hws2; assumption|].
    apply Hhs. right; right; left; reflexivity. }
  assert (HmM3 : vmono M3 h2).
  { intros n M n' M' H1 H2 H3 H4. pose proof (quot_mk_arg_tle' (W n M) (W n' M') (HmW n M n' M' H1 H2 H3 H4) (HnbW n M H1 H2)) as H.
    rewrite (EM3 n M H1 H2) in H. destruct H as (m3' & E & Hle & _). rewrite (EM3 n' M' ltac:(lia) ltac:(lia)) in E.
    injection E as E. unfold M3 at 2. rewrite (EM3 n' M' ltac:(lia) ltac:(lia)). rewrite E. exact Hle. }
  (* the decodings *)
  assert (HdW2 : tdec (W h2 h2) uW) by exact HuW.
  rewrite EW0 in HdW2. inversion HdW2 as [| | | | | | |? ? tw tws Htw Htws]; subst. inversion Htw; subst.
  inversion Htws as [|? ? M1d ? HM1 Htws']; subst. inversion Htws' as [|? ? M2d ? HM2 Htws'']; subst.
  inversion Htws'' as [|? ? M3d ? HM3 Hnil]; subst. inversion Hnil; subst.
  assert (HdM3 : tdec (M3 h2 h2) M3d) by (unfold M3; rewrite Em; exact HM3).
  (* the configuration after the step *)
  set (T' := mkIApps T3 (M3d :: skipn (S p) TS)).
  assert (HcTS : forallb (iclosed 0) TS = true) by exact (tdecs_closed _ _ HdALL).
  assert (HlTS : p < length TS) by (apply nth_error_Some; congruence).
  assert (HT' : olt T' (mkIApps (Iatom q) TS)).
  { eapply kolt_ired_cred.
    - rewrite (nth_split' TS p Tn En) at 1. apply ired_mkIApps_arg. exact HRW.
    - unfold T'. replace (firstn p TS ++ mkIApps (Iatom mk) [M1d; M2d; M3d] :: skipn (S p) TS)
        with ((firstn p TS ++ [mkIApps (Iatom mk) [M1d; M2d; M3d]]) ++ skipn (S p) TS) by (rewrite <- app_assoc; reflexivity).
      rewrite mkIApps_app. change (mkIApps T3 (M3d :: skipn (S p) TS)) with (mkIApps (Iapp T3 M3d) (skipn (S p) TS)).
      apply kcred_mkIApps_head. apply kc_oracle. apply (KO_quot q p mk _ M1d M2d M3d T3 Eqp Hmk).
      + rewrite length_firstn. lia.
      + rewrite nth_error_firstn. destruct (Nat.ltb_spec 3 p); [exact E3|lia].
      + apply forallb_firstn. exact HcTS.
      + exact (tdec_closed _ _ HM1).
      + exact (tdec_closed _ _ HM2).
      + exact (tdec_closed _ _ HM3). }
  (* the function applied, below *)
  set (ARGS := fun n M => M3 n M :: skipn (S p) (ALL n M)).
  assert (HmARGS : lmono ARGS h2).
  { intros n M n' M' H1 H2 H3 H4. apply tles_cons; [apply HmM3; auto|apply (ktwf_neq_bot F dA Ft mr R); apply HwM3; auto|].
    apply tles_skipn. apply HmALL; lia. }
  assert (HoARGS : lok k ARGS h2).
  { intros n M H1 H2. destruct (HwM3 n M H1 H2) as [Hw Hh]. destruct (HoALL n M ltac:(lia) ltac:(lia)) as [Hws Hhs].
    split; constructor; auto; apply Forall_skipn'; assumption. }
  assert (HdARGS : tdecs (ARGS h2 h2) (M3d :: skipn (S p) TS)).
  { constructor; [exact HdM3|]. apply (proj2 (tdecs_split (S p) _ _ (tdecs_fam ALL M0 TS h2 h2 HmALL (lok_twf _ _ _ HoALL) HdALL ltac:(lia) ltac:(lia)))). }
  destruct (Pall_apply _ k (HB _ HT') FN ARGS h2 T3 (M3d :: skipn (S p) TS)) as [h3 Hh3].
  - apply (vmono_up _ M0); [lia|exact HmF].
  - exact HmARGS.
  - apply (vok_up _ _ M0); [lia|exact HoF].
  - exact HoARGS.
  - apply (tdec_fam FN M0); [exact HmF|intros; apply HoF; auto|exact HdF|lia|lia].
  - exact HdARGS.
  - reflexivity.
  - exists (S (Nat.max h2 h3)). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
    destruct (Hunf m M ltac:(lia) ltac:(lia)) as [E1 E2]. rewrite E1, E2, (EN m M), (EF m M) by lia.
    destruct (EW m M ltac:(lia) ltac:(lia)) as [Ew _]. rewrite Ew, (EM3 m M) by lia.
    destruct (Hh3 m M ltac:(lia) ltac:(lia)) as (Hne & Hhh & Hok). cbv beta in Hne, Hhh, Hok.
    split; [exact Hne|]. split; [exact Hhh|]. split; [apply (Hh1 m M); lia|exact Hok].
Qed.

Lemma apply_nt_ok : forall T k, Below T -> SNk T -> Hgrab_on (fun t => is_lam t = true) k T -> Henter k T -> Happly_nt k T.
Proof.
  intros T k HB HSN HGL HEN V A M0 u as_ Hnt HmV HmA HoV HoA HdV HdA ET.
  assert (Hnb : forall n M, M0 <= n -> M0 <= M -> V n M <> Tbot) by (intros; apply (ktwf_neq_bot F dA Ft mr R); apply HoV; auto).
  destruct as_ as [|ta as'].
  { exists (S M0). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite (fam_nil A M0 (S m) M) by (auto; lia).
    rewrite uapply_nil, uokapply_nil. split; [apply Hnb; lia|split; [apply HoV; lia|exact I]]. }
  assert (HA : forall m M, M0 <= m -> M0 <= M -> A (S m) M = hd Tbot (A (S m) M) :: tl (A (S m) M))
    by (intros; eapply fam_cons; eauto; lia).
  assert (Hu : olt u T) by (rewrite ET; apply kolt_mkIApps_head; discriminate). subst T.
  assert (HmA' := lmono_S A M0 HmA). assert (HoA' := lok_S k A M0 HoA).
  assert (HdA' : tdecs (A (S M0) M0) (ta :: as'))
    by (apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia]).
  destruct (HoV M0 M0 (le_n _) (le_n _)) as [Hw0 Hh0].
  destruct (V M0 M0) as [t rho0|f0 pargs0 skip|mfix rho0 i|gh th|r np bt prho0 fs0|na a0 b0|at0 old0|] eqn:E0;
    try discriminate.
  - (* a closure: grab *)
    destruct (proj_clos V M0 HmV Hnb t rho0 E0) as [EV HmR].
    inversion HdV as [? ? es Hes Hcl Hlam| | | | | | |]; subst.
    inversion Hw0 as [? ? Hwr _ Hfx _| | | | | |]; subst. inversion Hh0 as [? ? Hac _| | | | | | | |]; subst.
    destruct (HGL t (fun n M => V (S n) M) (fun n M => p_env (V (S n) M)) (fun n M => A (S n) M) false M0 es (ta :: as'))
      as [h' Hh'].
    + exact Hlam.
    + apply (lmono_S (fun n M => p_env (V n M))). exact HmR.
    + exact HmA'.
    + intros n M H1 H2. destruct (HoV (S n) M ltac:(lia) H2) as [Hw Hh]. rewrite (EV (S n) M) in Hw, Hh by lia.
      inversion Hw; inversion Hh; subst. split; auto.
    + exact HoA'.
    + apply vok_gok. apply (vok_S k V). exact HoV.
    + apply (tdecs_fam (fun n M => p_env (V n M)) M0); [exact HmR| |cbv beta; rewrite E0; exact Hes|lia|lia].
      intros n M H1 H2. destruct (HoV n M H1 H2) as [Hw _]. rewrite (EV n M) in Hw by auto. inversion Hw; auto.
    + exact HdA'.
    + reflexivity.
    + rewrite <- (tdecs_length _ _ Hes). exact Hcl.
    + exact Hfx.
    + exact Hac.
    + exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      pose proof (Hh' m M ltac:(lia) ltac:(lia)) as HH'. cbv beta in HH'.
      rewrite (HA m M) in HH' |- * by lia. rewrite uapply_S, ?uokapply_S. rewrite (EV (S m) M) in HH' |- * by lia. exact HH'.
  - (* a partial application *)
    destruct (proj_pap V M0 HmV Hnb f0 pargs0 skip E0) as (EV & HmF & HmP).
    inversion HdV as [|? ? ? tf tps Hdf Hdps| | | | | |]; subst u.
    inversion Hw0 as [|? ? ? Hwf Hwps Hpok| | | | |]; subst. inversion Hh0 as [|? ? ? Hhf Hhps| | | | | | |]; subst.
    assert (HnbF : forall n M, M0 <= n -> M0 <= M -> p_fn (V n M) <> Tbot).
    { intros n M H1 H2. destruct (HoV n M H1 H2) as [Hw _]. rewrite (EV n M) in Hw by auto. inversion Hw; subst.
      apply (ktwf_neq_bot F dA Ft mr R). assumption. }
    assert (HoF : forall n M, M0 <= n -> M0 <= M -> twf (p_fn (V n M)) /\ HH k M (p_fn (V n M)) /\
              Forall twf (p_args (V n M)) /\ Forall (HH k M) (p_args (V n M))).
    { intros n M H1 H2. destruct (HoV n M H1 H2) as [Hw Hh]. rewrite (EV n M) in Hw, Hh by auto.
      inversion Hw; inversion Hh; subst. split; [assumption|]. split; [assumption|]. split; [assumption|].
      apply Forall_forall. assumption. }
    assert (E1 : p_fn (V M0 M0) = f0 /\ p_args (V M0 M0) = pargs0) by (rewrite E0; auto). destruct E1 as [E1 E2].
    assert (HmPA : lmono (fun n M => p_args (V (S n) M) ++ A (S n) M) M0).
    { intros n M n' M' H1 H2 H3 H4. apply tles_app; [apply HmP; lia|apply HmA; lia]. }
    assert (HoPA : lok k (fun n M => p_args (V (S n) M) ++ A (S n) M) M0).
    { intros n M H1 H2. destruct (HoF (S n) M ltac:(lia) H2) as (_ & _ & Hw & Hh). destruct (HoA' n M H1 H2) as [Hw' Hh'].
      split; apply Forall_app; auto. }
    assert (HdPA : tdecs (p_args (V (S M0) M0) ++ A (S M0) M0) (tps ++ ta :: as')).
    { apply tdecs_app; [|exact HdA']. apply (tdecs_fam (fun n M => p_args (V n M)) M0); [exact HmP| |rewrite E2; exact Hdps|lia|lia].
      intros n M H1 H2. apply HoF; auto. }
    assert (ET' : mkIApps (mkIApps tf tps) (ta :: as') = mkIApps tf (tps ++ ta :: as')) by (rewrite mkIApps_app; reflexivity).
    assert (Hdf' : tdec (p_fn (V M0 M0)) tf) by (rewrite E1; exact Hdf).
    destruct f0 as [t rho0| |mfix rho0 i| | | | |]; cbn [pap_ok] in Hpok; try contradiction.
    + (* over a closure: grab *)
      destruct Hpok as (-> & _ & _).
      destruct (proj_clos (fun n M => p_fn (V n M)) M0 HmF HnbF t rho0 E1) as [EF HmR].
      inversion Hdf as [? ? es Hes Hcl Hlam| | | | | | |]; subst.
      inversion Hwf as [? ? Hwr _ Hfx _| | | | | |]; subst. inversion Hhf as [? ? Hac _| | | | | | | |]; subst.
      destruct (HGL t (fun n M => p_fn (V (S n) M)) (fun n M => p_env (p_fn (V (S n) M)))
                  (fun n M => p_args (V (S n) M) ++ A (S n) M) false M0 es (tps ++ ta :: as')) as [h' Hh'].
      * exact Hlam.
      * apply (lmono_S (fun n M => p_env (p_fn (V n M)))). exact HmR.
      * exact HmPA.
      * intros n M H1 H2. destruct (HoF (S n) M ltac:(lia) H2) as (Hw & Hh & _). rewrite (EF (S n) M) in Hw, Hh by lia.
        inversion Hw; inversion Hh; subst. split; auto.
      * exact HoPA.
      * intros n M H1 H2. apply HoF; lia.
      * apply (tdecs_fam (fun n M => p_env (p_fn (V n M))) M0); [exact HmR| |cbv beta; rewrite E1; exact Hes|lia|lia].
        intros n M H1 H2. destruct (HoF n M H1 H2) as (Hw & _). rewrite (EF n M) in Hw by auto. inversion Hw; auto.
      * exact HdPA.
      * exact ET'.
      * rewrite <- (tdecs_length _ _ Hes). exact Hcl.
      * exact Hfx.
      * exact Hac.
      * exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
        pose proof (Hh' m M ltac:(lia) ltac:(lia)) as HH'. cbv beta in HH'.
        rewrite (HA m M) by lia. rewrite uapply_S, ?uokapply_S. rewrite (EV (S m) M) by lia. rewrite (EF (S m) M) in HH' |- * by lia.
        rewrite <- (HA m M) by lia. exact HH'.
    + (* over a fixpoint: enter_fix *)
      destruct Hpok as (d & Hd & Hpok).
      destruct (proj_fix (fun n M => p_fn (V n M)) M0 HmF HnbF mfix rho0 i E1) as [EF HmR].
      inversion Hdf as [| |? ? ? es Hes Hcl Hi| | | | |]; subst.
      inversion Hwf as [| |? ? ? Hwr _ Hfx| | | |]; subst. inversion Hhf as [| |? ? ? Hac _| | | | | |]; subst.
      destruct (HEN mfix i (fun n M => p_fn (V (S n) M)) (fun n M => p_env (p_fn (V (S n) M)))
                  (fun n M => p_args (V (S n) M) ++ A (S n) M) skip M0 es (tps ++ ta :: as')) as [h' Hh'].
      * apply (lmono_S (fun n M => p_env (p_fn (V n M)))). exact HmR.
      * exact HmPA.
      * intros n M H1 H2. destruct (HoF (S n) M ltac:(lia) H2) as (Hw & Hh & _). rewrite (EF (S n) M) in Hw, Hh by lia.
        inversion Hw; inversion Hh; subst. split; auto.
      * exact HoPA.
      * intros n M H1 H2. apply HoF; lia.
      * apply (tdecs_fam (fun n M => p_env (p_fn (V n M))) M0); [exact HmR| |cbv beta; rewrite E1; exact Hes|lia|lia].
        intros n M H1 H2. destruct (HoF n M H1 H2) as (Hw & _). rewrite (EF n M) in Hw by auto. inversion Hw; auto.
      * exact HdPA.
      * exact ET'.
      * rewrite <- (tdecs_length _ _ Hes). exact Hcl.
      * exact Hfx.
      * exact Hac.
      * intros ->. destruct Hpok as (Hf & Hrl & _ & (a & Ha & Hca) & _). split; [exact Hf|]. exists d.
        assert (Ha' : nth_error (p_args (V M0 M0)) (fd_rarg d) = Some a) by (rewrite ?E2; exact Ha).
        assert (Hwa : twf a).
        { destruct (HoF M0 M0 (le_n _) (le_n _)) as (_ & _ & Hw & _). eapply Forall_nth_error; eauto. }
        destruct (tles_nth (fd_rarg d) (p_args (V M0 M0)) (p_args (V (S M0) M0)) a) as (a' & Ea' & Hle & _);
          [apply HmP; lia|exact Ha'|].
        exists a'. split; [exact Hd|]. split; [exact Hrl|]. split; [rewrite nth_error_app1; [exact Ea'|apply nth_error_Some; congruence]|].
        rewrite (proj1 (tctor_view_tle a a' Hle (ktwf_neq_bot _ _ _ _ _ _ Hwa))). exact Hca.
      * exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
        pose proof (Hh' m M ltac:(lia) ltac:(lia)) as HH'. cbv beta in HH'.
        rewrite (HA m M) by lia. rewrite uapply_S, ?uokapply_S. rewrite (EV (S m) M) by lia. rewrite (EF (S m) M) in HH' |- * by lia.
        rewrite <- (HA m M) by lia. exact HH'.
  - (* a fixpoint: enter_fix *)
    destruct (proj_fix V M0 HmV Hnb mfix rho0 i E0) as [EV HmR].
    inversion HdV as [| |? ? ? es Hes Hcl Hi| | | | |]; subst.
    inversion Hw0 as [| |? ? ? Hwr _ Hfx| | | |]; subst. inversion Hh0 as [| |? ? ? Hac _| | | | | |]; subst.
    destruct (HEN mfix i (fun n M => V (S n) M) (fun n M => p_env (V (S n) M)) (fun n M => A (S n) M) false M0 es (ta :: as'))
      as [h' Hh'].
    + apply (lmono_S (fun n M => p_env (V n M))). exact HmR.
    + exact HmA'.
    + intros n M H1 H2. destruct (HoV (S n) M ltac:(lia) H2) as [Hw Hh]. rewrite (EV (S n) M) in Hw, Hh by lia.
      inversion Hw; inversion Hh; subst. split; auto.
    + exact HoA'.
    + apply vok_gok. apply (vok_S k V). exact HoV.
    + apply (tdecs_fam (fun n M => p_env (V n M)) M0); [exact HmR| |cbv beta; rewrite E0; exact Hes|lia|lia].
      intros n M H1 H2. destruct (HoV n M H1 H2) as [Hw _]. rewrite (EV n M) in Hw by auto. inversion Hw; auto.
    + exact HdA'.
    + reflexivity.
    + rewrite <- (tdecs_length _ _ Hes). exact Hcl.
    + exact Hfx.
    + exact Hac.
    + discriminate.
    + exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      pose proof (Hh' m M ltac:(lia) ltac:(lia)) as HH'. cbv beta in HH'.
      rewrite (HA m M) in HH' |- * by lia. rewrite uapply_S, ?uokapply_S. rewrite (EV (S m) M) in HH' |- * by lia. exact HH'.
  - (* a block: the accumulator of its arguments, the parameters as thunks *)
    destruct (proj_blk V M0 HmV Hnb r np bt prho0 fs0 E0) as (EV & HmP & HmF).
    inversion HdV as [| | | | |? ? ? ? ? esp ts Hesp Hclp Hts| |]; subst.
    inversion Hw0 as [| | | |? ? ? ? ? Hwp Hwf Hlp Hclp' Hfxp _ _| |]; subst.
    inversion Hh0 as [| | | | |? ? ? ? ? Hacp Hhp Hhf| | |]; subst.
    assert (E1 : p_prho (V M0 M0) = prho0) by (rewrite E0; reflexivity).
    destruct (mkthunks_ok k (tblock_pars np bt) (fun n M => p_prho (V (S n) M)) M0 esp) as [h' Hh'].
    + apply Forall_forall. intros p Hp. split; [|split; [|split]].
      * apply (Pall_eval _ k). apply HB. eapply kole_olt; [|exact Hu]. apply kisub_ole.
        apply isub_mkIApps_arg. apply in_or_app. left. apply in_map. exact Hp.
      * rewrite <- (tdecs_length _ _ Hesp). rewrite forallb_forall in Hclp. apply Hclp, Hp.
      * rewrite forallb_forall in Hfxp. apply Hfxp, Hp.
      * rewrite Forall_forall in Hacp. apply Hacp, Hp.
    + apply (lmono_S (fun n M => p_prho (V n M))). exact HmP.
    + intros n M H1 H2. destruct (HoV (S n) M ltac:(lia) H2) as [Hw Hh]. rewrite (EV (S n) M) in Hw, Hh by lia.
      inversion Hw; inversion Hh; subst. split; auto.
    + apply (tdecs_fam (fun n M => p_prho (V n M)) M0); [exact HmP| |rewrite E1; exact Hesp|lia|lia].
      intros n M H1 H2. destruct (HoV n M H1 H2) as [Hw _]. rewrite (EV n M) in Hw by auto. inversion Hw; auto.
    + exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite (HA m M) by lia. rewrite uapply_S, ?uokapply_S. rewrite (EV (S m) M) by lia. rewrite <- (HA m M) by lia.
      split; [discriminate|]. split; [|apply (Hh' m M); lia]. apply hh2_accu; [constructor|]. apply Forall_forall.
      apply Forall_app. split; [apply (proj1 (Hh' m M ltac:(lia) ltac:(lia)))|]. apply Forall_app. split.
      * destruct (HoV (S m) M ltac:(lia) ltac:(lia)) as [_ Hh]. rewrite (EV (S m) M) in Hh by lia.
        inversion Hh; subst. apply Forall_forall. assumption.
      * apply HoA; lia.
  - (* a product *)
    exists (S M0). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
    pose proof (shape_step V M0 HmV Hnb M0 M0 (S m) M (le_n _) (le_n _) ltac:(lia) ltac:(lia)) as H. rewrite E0 in H.
    destruct H as (a1 & b1 & E1 & _). rewrite (HA m M) by lia. rewrite uapply_S, ?uokapply_S. rewrite E1. rewrite <- E1.
    rewrite <- (HA m M) by lia. split; [discriminate|]. split; [|exact I]. apply hh2_accu.
    + apply hha2_app. apply HoV; lia.
    + apply Forall_forall. apply HoA; lia.
  - (* an accumulator: T2 ([apply_quot_ok]), or it grows *)
    pose proof (proj_accu V M0 HmV Hnb at0 old0 E0) as EV.
    pose proof (quot_pos_shape V M0 HmV Hnb at0 old0 E0) as HQP.
    destruct (quot_pos gr at0) as [p|] eqn:Eqp.
    { destruct (ILLazySound.quot_pos_some _ _ _ Eqp) as (q & -> & _).
      inversion HdV as [| | | | | | |? ? ta0 ts0 Hta0 Hts0]; subst. inversion Hta0; subst.
      rewrite <- mkIApps_app in HB, HSN.
      apply (apply_quot_ok k V A M0 q ts0 (ta :: as') p HB HSN Eqp HmV HoV HmA HoA ltac:(discriminate)).
      - intros n M H1 H2. rewrite (EV n M H1 H2) at 1. rewrite (proj2 (HQP n M H1 H2) q eq_refl). reflexivity.
      - cbv beta. rewrite E0. exact Hts0.
      - exact HdA. }
    exists (S M0). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
    rewrite (HA m M) by lia. rewrite uapply_S, ?uokapply_S. rewrite (EV (S m) M) by lia. rewrite <- (HA m M) by lia.
    rewrite (proj1 (HQP (S m) M ltac:(lia) ltac:(lia))).
    split; [discriminate|]. split; [|exact I]. destruct (HoV (S m) M ltac:(lia) ltac:(lia)) as [_ Hh]. rewrite (EV (S m) M) in Hh by lia.
    inversion Hh; subst. apply hh2_accu; [assumption|]. apply Forall_forall. apply Forall_app. split.
    + apply Forall_forall. assumption.
    + apply HoA; lia.
  - exfalso. exact (ktwf_not_bot F dA Ft mr R Hw0).
Qed.

Lemma Happly_Happly_nt : forall k T, Happly k T -> Happly_nt k T.
Proof. intros k T H V A M0 u as_ _. apply H. Qed.

Lemma apply_ok : forall T k, Below T -> Happly_nt k T -> Happly k T.
Proof.
  intros T k HB HNT V A M0 u as_ HmV HmA HoV HoA HdV HdA ET.
  destruct (is_thunk (V M0 M0)) eqn:Et; [|exact (HNT V A M0 u as_ Et HmV HmA HoV HoA HdV HdA ET)].
  destruct as_ as [|ta as'].
  { exists (S M0). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite (fam_nil A M0 (S m) M) by (auto; lia).
    rewrite uapply_nil, uokapply_nil.
    destruct (HoV (S m) M ltac:(lia) ltac:(lia)) as [Hw Hh]. split; [apply (ktwf_neq_bot F dA Ft mr R), Hw|split; [exact Hh|exact I]]. }
  assert (Hu : olt u T) by (rewrite ET; apply kolt_mkIApps_head; discriminate).
  destruct (force_fam T k V M0 u HB HmV HoV HdV (or_intror Hu)) as (h1 & Hh1 & Hf1).
  destruct (force_vfam k V M0 u h1 HmV HoV HdV Hh1 Hf1) as (u' & Hr & HmW & HoW & HdW & HtW).
  assert (HR : R T (mkIApps u' (ta :: as'))) by (rewrite ET; apply kired_mkIApps_head; exact Hr).
  assert (HNT' : Happly_nt k (mkIApps u' (ta :: as'))).
  { destruct (kired_ole _ _ _ _ _ _ HR) as [E|Ho]; [rewrite E; exact HNT|].
    apply Happly_Happly_nt. exact (Pall_apply _ k (HB _ Ho)). }
  destruct (HNT' (fun n M => force_val (V (S n) M)) (fun n M => A (S n) M) h1 u' (ta :: as')) as [h' Hh'].
  - apply HtW; lia.
  - apply (vmono_S (fun n M => force_val (V n M))). exact HmW.
  - apply (lmono_up _ M0); [lia|]. apply (lmono_S A). exact HmA.
  - apply (vok_S k (fun n M => force_val (V n M))). exact HoW.
  - apply (lok_up k _ M0); [lia|]. apply (lok_S k A). exact HoA.
  - apply (tdec_fam (fun n M => force_val (V n M)) h1); [exact HmW|intros; apply HoW; auto|exact HdW|lia|lia].
  - apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia].
  - reflexivity.
  - exists (S (Nat.max h1 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
    pose proof (Hh' m M ltac:(lia) ltac:(lia)) as HH'. cbv beta in HH'.
    rewrite (fam_cons A M0 ta as' (S m) M) in HH' |- * by (auto; lia). rewrite uapply_S, ?uokapply_S.
    assert (Hth : is_thunk (V (S m) M) = true).
    { rewrite (is_thunk_tle (V M0 M0) (V (S m) M)); [exact Et|apply HmV; lia|].
      apply (ktwf_neq_bot F dA Ft mr R). apply HoV; lia. }
    destruct (V (S m) M) as [| | |gh th| | | |]; try discriminate. exact HH'.
Qed.

(** ** 13. eval: helpers *)

Lemma eok_sub : forall k l l' (E : lfam) M0, (forall i, In i l' -> In i l) -> eok k l E M0 -> eok k l' E M0.
Proof. intros k l l' E M0 Hi H n M H1 H2. destruct (H n M H1 H2) as [Hw Hh]. split; [exact Hw|]. intros i v Hl Hv. eauto. Qed.

Lemma nth_vfam_env : forall k l (E : lfam) M0 i v0 u, lmono E M0 -> eok k l E M0 -> In i l ->
  nth_error (E M0 M0) i = Some v0 -> tdec v0 u ->
  vmono (fun n M => match nth_error (E n M) i with Some v => v | None => Tbot end) M0 /\
  vok k (fun n M => match nth_error (E n M) i with Some v => v | None => Tbot end) M0 /\
  tdec (match nth_error (E M0 M0) i with Some v => v | None => Tbot end) u.
Proof.
  intros k l E M0 i v0 u Hm Ho Hi Hv0 Hd.
  assert (HN : forall n M, M0 <= n -> M0 <= M -> exists v, nth_error (E n M) i = Some v /\ tle v0 v).
  { intros n M H1 H2. assert (Hl : tles (E M0 M0) (E n M)) by (apply Hm; lia).
    destruct (tles_nth i _ _ v0 Hl Hv0) as (v & Ev & Hle & _). eauto. }
  split; [|split].
  - intros n M n' M' H1 H2 H3 H4. destruct (HN n M H1 H2) as (v & Ev & _).
    assert (Hl : tles (E n M) (E n' M')) by (apply Hm; auto).
    destruct (tles_nth i _ _ v Hl Ev) as (v' & Ev' & Hle & _). rewrite Ev, Ev'. exact Hle.
  - intros n M H1 H2. destruct (HN n M H1 H2) as (v & Ev & _). rewrite Ev.
    destruct (Ho n M H1 H2) as [Hw Hh]. split; [eapply Forall_nth_error; eauto|eapply Hh; eauto].
  - rewrite Hv0. exact Hd.
Qed.

Lemma mkthunk_twf : forall n G p e, gtab_ok G -> Forall twf e -> iclosed (length e) p = true -> ifix_ok p = true ->
  twf (mkthunk F mr gr hk n G p e).
Proof.
  intros [|n] G p e HG He Hc Hf; [rewrite umkthunk_0'; apply ILLazySound.botthunk_twf; auto|]. rewrite umkthunk_S, ?uokmkthunk_S.
  constructor; [exact He|split; assumption|]. rewrite Thunk.force_delay.
  destruct (is_bot (force_val (eval F mr gr hk n G p e []))) eqn:Eb; [left; destruct (force_val _); try discriminate; reflexivity|].
  right. assert (Hne : force_val (eval F mr gr hk n G p e []) <> Tbot) by (destruct (force_val _); discriminate).
  assert (Hne' : eval F mr gr hk n G p e [] <> Tbot) by (intros E; rewrite E in Hne; apply Hne; reflexivity).
  destruct (keval_sound n G p e [] HG He (Forall_nil _) Hc Hf Hne') as [Hw Hs].
  destruct (ILLazySound.force_val_ok F dA Ft mr R (kired_refl _ _ _ _) _ Hw Hne) as (Hw' & Hnt & Hd). split; [exact Hw'|]. split; [exact Hnt|].
  intros T HT. inversion HT as [| | |? ? ? es Hes Hcl| | | |]; subst.
  destruct (Hs es [] Hes (tds_nil)) as (u & Hu & Hr). destruct (Hd u Hu) as (u' & Hu' & Hr').
  exists u'. split; [exact Hu'|]. eapply kired_trans; [exact Hr|exact Hr'].
Qed.

Lemma apply_accu_ok : forall k M m G X args, quot_pos gr X = None -> HH k M (Taccu X []) -> Forall (HH k M) args -> 1 <= m ->
  apply F mr gr hk m G (Taccu X []) args <> Tbot /\ HH k M (apply F mr gr hk m G (Taccu X []) args) /\
  ok_apply F mr gr hk hok m G (Taccu X []) args.
Proof.
  intros k M m G X args HQ HX Ha Hm. destruct m as [|m]; [lia|].
  destruct args as [|a args]; [rewrite uapply_nil, uokapply_nil; split; [discriminate|split; [exact HX|exact I]]|].
  rewrite uapply_S, ?uokapply_S, HQ. split; [discriminate|]. split; [|exact I]. inversion HX; subst.
  apply hh2_accu; [assumption|]. cbn [app]. intros x Hx. rewrite Forall_forall in Ha. apply Ha, Hx.
Qed.

(** A constructor, whatever its arguments. *)
Lemma ctor_eval_ok : forall k M m r env args, 3 <= m -> Forall (HH k M) args ->
  eval F mr gr hk m (Gk k M) (Ictor r) env args <> Tbot /\ HH k M (eval F mr gr hk m (Gk k M) (Ictor r) env args) /\
  ok_eval F mr gr hk hok m (Gk k M) (Ictor r) env args.
Proof.
  intros k M m r env args Hm Ha. destruct m as [|[|[|m]]]; try lia. rewrite ueval_ctor_S, ?uokeval_ctor_S.
  destruct (Nat.eqb (mr_npars mr r + mr_arity mr r) 0).
  - destruct args as [|a args]; [rewrite uapply_nil, uokapply_nil; split; [discriminate|split; [|exact I]]|].
    + apply hh2_blk; [constructor|intros ? ? []|intros ? []].
    + rewrite uapply_S, ?uokapply_S. split; [discriminate|]. split.
      * apply hh2_accu; [constructor|].
        unfold tblock_pars. cbn [firstn]. rewrite ?umkthunks_S_nil; cbn [botthunks app].
        intros x Hx; rewrite Forall_forall in Ha; apply Ha, Hx.
      * unfold tblock_pars. cbn [firstn]. rewrite uokmkthunks_S_nil. exact I.
  - apply apply_accu_ok; [reflexivity| |exact Ha|lia]. apply hh2_accu; [constructor|intros ? []].
Qed.

(** Spines. *)
Lemma spine_arg_facts : forall t a, In a (spine_args t) ->
  (forall es, isub_rt (dsubst es 0 a) (dsubst es 0 t)) /\ (forall i, In i (fvs 0 a) -> In i (fvs 0 t)) /\
  (forall k, acode k t -> acode k a) /\ (forall n, iclosed n t = true -> iclosed n a = true) /\
  (ifix_ok t = true -> ifix_ok a = true).
Proof.
  induction t; intros x Hx; try (cbn in Hx; contradiction).
  rewrite spine_args_app in Hx. apply in_app_iff in Hx as [Hx|[<-|[]]].
  - destruct (IHt1 x Hx) as (H1 & H2 & H3 & H4 & H5). split; [|split; [|split; [|split]]].
    + intros es. eapply isub_rt_snoc; [apply H1|]. constructor.
    + intros i Hi. cbn. apply in_or_app. left. auto.
    + intros k Hk. apply H3. unfold acode in *. cbn in Hk. apply Forall_app in Hk. apply Hk.
    + intros n Hn. cbn in Hn. apply andb_prop in Hn as [Hn _]. auto.
    + intros Hf. cbn in Hf. apply andb_prop in Hf as [Hf _]. auto.
  - split; [|split; [|split; [|split]]].
    + intros es. apply isub_rt_one. constructor.
    + intros i Hi. cbn. apply in_or_app. right. auto.
    + intros k Hk. unfold acode in *. cbn in Hk. apply Forall_app in Hk. apply Hk.
    + intros n Hn. cbn in Hn. apply andb_prop in Hn as [_ Hn]. auto.
    + intros Hf. cbn in Hf. apply andb_prop in Hf as [_ Hf]. auto.
Qed.

Lemma uevargs_nil : forall n G env, evargs F mr gr hk n G [] env = Some [].
Proof. intros; apply evargs_nil. Qed.

Lemma uevargs_S : forall n G a l env, evargs F mr gr hk (S n) G (a :: l) env =
  if is_bot (eval F mr gr hk n G a env []) then None
  else match evargs F mr gr hk n G l env with Some vs => Some (eval F mr gr hk n G a env [] :: vs) | None => None end.
Proof. intros; apply evargs_S. Qed.

Lemma evargs_ok : forall k l (E : lfam) M0 es,
  Forall (fun a => Heval1 k (dsubst es 0 a) a /\ iclosed (length es) a = true /\ ifix_ok a = true /\ acode k a) l ->
  lmono E M0 -> eok k (flat_map (fvs 0) l) E M0 -> tdecs (E M0 M0) es ->
  exists h, forall n M, h <= n -> h <= M ->
    (exists vs, evargs F mr gr hk n (Gk k M) l (E n M) = Some vs /\ Forall (HH k M) vs) /\
    ok_evargs F mr gr hk hok n (Gk k M) l (E n M).
Proof.
  intros k l; induction l as [|a l IH]; intros E M0 es Hl Hm Ho Hd.
  - exists 1. intros n M H1 _. destruct n as [|n]; [lia|]. split; [exists []; rewrite uevargs_nil; auto|].
    rewrite uokevargs_nil. exact I.
  - inversion Hl as [|? ? (HE & Hcl & Hfx & Hac) Hl']; subst.
    assert (Hd' : tdecs (E (S M0) M0) es)
      by (apply (tdecs_fam E M0); [exact Hm|exact (eok_twf _ _ _ _ Ho)|exact Hd|lia|lia]).
    destruct (sub_eval k (dsubst es 0 a) a (fun n M => E (S n) M) M0 es HE) as (ha & ua & Hha & _ & _ & Hoa & _ & _ & Hka); auto.
    + apply (lmono_S E). exact Hm.
    + apply (eok_sub k (flat_map (fvs 0) (a :: l))); [intros i Hi; cbn; apply in_or_app; left; exact Hi|].
      apply (eok_S k _ E). exact Ho.
    + destruct (IH (fun n M => E (S n) M) M0 es Hl') as [hl Hhl]; auto.
      * apply (lmono_S E). exact Hm.
      * apply (eok_sub k (flat_map (fvs 0) (a :: l))); [intros i Hi; cbn; apply in_or_app; right; exact Hi|].
        apply (eok_S k _ E). exact Ho.
      * exists (S (Nat.max ha hl)). intros n M H1 H2. destruct n as [|m]; [lia|]. rewrite uevargs_S, ?uokevargs_S.
        destruct (Hoa m M ltac:(lia) ltac:(lia)) as [Hw Hh]. cbv beta in Hw, Hh.
        pose proof (Hka m M ltac:(lia) ltac:(lia)) as Hk1. cbv beta in Hk1.
        destruct (eval F mr gr hk m (Gk k M) a (E (S m) M) []) eqn:Ev; [| | | | | | |exfalso; exact (ktwf_not_bot F dA Ft mr R Hw)];
          cbn [is_bot]; destruct (Hhl m M ltac:(lia) ltac:(lia)) as ((vs & Evs & Hvs) & Hkl); rewrite Evs;
          (split; [eexists; split; [reflexivity|constructor; assumption]|split; assumption]).
Qed.

Lemma evfields_ok : forall k kk t (E Acc : lfam) M0 es, kk <= spine_len t ->
  (forall a, In a (spine_args t) -> Heval1 k (dsubst es 0 a) a) ->
  iclosed (length es) t = true -> ifix_ok t = true -> acode k t ->
  lmono E M0 -> eok k (fvs 0 t) E M0 -> tdecs (E M0 M0) es -> glok k Acc M0 ->
  exists h, forall n M, h <= n -> h <= M ->
    (exists fs, evfields F mr gr hk n (Gk k M) t kk (E n M) (Acc n M) = Some fs /\ Forall (HH k M) fs) /\
    ok_evfields F mr gr hk hok n (Gk k M) t kk (E n M) (Acc n M).
Proof.
  intros k kk; induction kk as [|kk IH]; intros t E Acc M0 es Hkk Hsub Hcl Hfx Hac Hm Ho Hd HoA.
  - exists (S M0). intros n M H1 H2. destruct n as [|n]; [lia|]. rewrite uevfields_0, uokevfields_0.
    split; [|exact I]. eexists; split; [reflexivity|]. apply HoA; lia.
  - destruct t as [| | | | |f a| | | | | |]; cbn [spine_len] in Hkk; try lia.
    assert (Ha : In a (spine_args (Iapp f a))) by (rewrite spine_args_app; apply in_or_app; right; left; reflexivity).
    destruct (spine_arg_facts (Iapp f a) a Ha) as (_ & Hfa & Haa & Hca & Hxa).
    assert (Hd' : tdecs (E (S M0) M0) es)
      by (apply (tdecs_fam E M0); [exact Hm|exact (eok_twf _ _ _ _ Ho)|exact Hd|lia|lia]).
    destruct (sub_eval k (dsubst es 0 a) a (fun n M => E (S n) M) M0 es (Hsub a Ha)) as (ha & ua & Hha & _ & _ & Hoa & _ & _ & Hka);
      auto.
    + apply (lmono_S E). exact Hm.
    + apply (eok_sub k (fvs 0 (Iapp f a))); [exact Hfa|]. apply (eok_S k _ E). exact Ho.
    + destruct (IH f (fun n M => E (S n) M) (fun n M => eval F mr gr hk n (Gk k M) a (E (S n) M) [] :: Acc (S n) M) ha es)
        as [hf Hhf].
      * lia.
      * intros x Hx. apply Hsub. rewrite spine_args_app. apply in_or_app. left. exact Hx.
      * cbn in Hcl. apply andb_prop in Hcl. apply Hcl.
      * cbn in Hfx. apply andb_prop in Hfx. apply Hfx.
      * unfold acode in *. cbn in Hac. apply Forall_app in Hac. apply Hac.
      * apply (lmono_up _ M0); [lia|]. apply (lmono_S E). exact Hm.
      * apply (eok_up k _ _ M0); [lia|]. apply (eok_sub k (fvs 0 (Iapp f a))); [intros i Hi; cbn; apply in_or_app; left; exact Hi|].
        apply (eok_S k _ E). exact Ho.
      * apply (tdecs_fam E M0); [exact Hm|exact (eok_twf _ _ _ _ Ho)|exact Hd|lia|lia].
      * intros n M H1 H2. constructor; [apply Hoa; auto|apply HoA; lia].
      * exists (S (Nat.max ha hf)). intros n M H1 H2. destruct n as [|m]; [lia|]. rewrite uevfields_S, ?uokevfields_S.
        destruct (Hoa m M ltac:(lia) ltac:(lia)) as [Hw _]. cbv beta in Hw.
        pose proof (Hka m M ltac:(lia) ltac:(lia)) as Hk1. cbv beta in Hk1.
        destruct (eval F mr gr hk m (Gk k M) a (E (S m) M) []) eqn:Ev; [| | | | | | |exfalso; exact (ktwf_not_bot F dA Ft mr R Hw)];
          cbn [is_bot]; destruct (Hhf m M ltac:(lia) ltac:(lia)) as ((fs & Efs & Hfs) & Hkf); rewrite Ev in Efs, Hkf;
          (split; [eexists; split; [exact Efs|exact Hfs]|split; assumption]).
Qed.

Lemma spine_arg_olt : forall t a es, In a (spine_args t) -> olt (dsubst es 0 a) (dsubst es 0 t).
Proof.
  induction t; intros x es Hx; try (cbn in Hx; contradiction).
  rewrite spine_args_app in Hx. apply in_app_iff in Hx as [Hx|[<-|[]]].
  - eapply kolt_trans; [apply IHt1; exact Hx|]. apply kolt_sub. unfold dsubst. cbn [strip isubst]. constructor.
  - apply kolt_sub. unfold dsubst. cbn [strip isubst]. constructor.
Qed.

Lemma tles_tblock_env' : forall t kk env env', tles env env' -> tles (tblock_env t kk env) (tblock_env t kk env').
Proof. intros. unfold tblock_env. destruct (tpars_closed t kk); [constructor|assumption]. Qed.

Lemma dsubst_closed0 : forall es p, iclosed 0 p = true -> dsubst es 0 p = dsubst [] 0 p.
Proof.
  intros es p H. unfold dsubst. rewrite isubst_nil. apply isubst_closed_k. rewrite iclosed_strip. exact H.
Qed.

(** A constructor spine. *)
Lemma app_ctor_ok : forall T k f a r (E A : lfam) M0 es as_, Below T -> ctor_head f = Some r ->
    lmono E M0 -> lmono A M0 -> eok k (fvs 0 (Iapp f a)) E M0 -> lok k A M0 ->
    tdecs (E M0 M0) es -> tdecs (A M0 M0) as_ -> T = mkIApps (dsubst es 0 (Iapp f a)) as_ ->
    iclosed (length es) (Iapp f a) = true -> ifix_ok (Iapp f a) = true -> acode k (Iapp f a) ->
    halts k (fun n M => eval F mr gr hk n (Gk k M) (Iapp f a) (E n M) (A n M)) (OKe k (Iapp f a) E A).
Proof.
  intros T k f a r E A M0 es as_ HB Hr HmE HmA HoE HoA HdE HdA ET Hcl Hfx Hac.
  set (t := Iapp f a) in *.
  assert (Hsub : forall x, In x (spine_args t) -> olt (dsubst es 0 x) T).
  { intros x Hx. eapply kolt_ole; [apply spine_arg_olt; exact Hx|]. rewrite ET. apply kisub_ole. apply isub_mkIApps_head. }
  assert (HmE' := lmono_S E M0 HmE). assert (HoE' := eok_S k _ E M0 HoE).
  assert (HdE' : tdecs (E (S M0) M0) es)
    by (apply (tdecs_fam E M0); [exact HmE|exact (eok_twf _ _ _ _ HoE)|exact HdE|lia|lia]).
  destruct (Nat.eqb (spine_len t) (mr_npars mr r + mr_arity mr r)) eqn:Esat.
  - (* saturated: a block *)
    apply Nat.eqb_eq in Esat.
    destruct (evfields_ok k (mr_arity mr r) t (fun n M => E (S n) M) (fun _ _ => []) M0 es) as [hf Hhf]; auto.
    { lia. }
    { intros x Hx. apply (Pall_eval _ k). apply HB. apply Hsub. exact Hx. }
    { intros n M _ _. constructor. }
    set (esB := if tpars_closed t (mr_arity mr r) then [] else es).
    assert (HparsI : forall p, In p (tblock_pars (mr_npars mr r) t) -> In p (spine_args t))
      by (intros p Hp; rewrite tblock_pars_eq in Hp; eapply firstn_In'; exact Hp).
    assert (Hpc : tpars_closed t (mr_arity mr r) = true -> forall p, In p (tblock_pars (mr_npars mr r) t) -> iclosed 0 p = true).
    { intros Hc p Hp. pose proof (tpars_closed_spec t (mr_arity mr r) Hc) as H. rewrite forallb_forall in H. apply H.
      rewrite tblock_pars_eq in Hp. unfold spine_args. replace (spine_len t - mr_arity mr r) with (mr_npars mr r) by lia. exact Hp. }
    destruct (mkthunks_ok k (tblock_pars (mr_npars mr r) t) (fun n M => tblock_env t (mr_arity mr r) (E (S (S n)) M)) M0 esB)
      as [hB HhB].
    + apply Forall_forall. intros p Hp. destruct (spine_arg_facts t p (HparsI p Hp)) as (_ & _ & Hap & Hcp & Hxp).
      split; [|split; [|split]].
      * apply (Pall_eval _ k). apply HB. unfold esB. destruct (tpars_closed t (mr_arity mr r)) eqn:Ec.
        -- rewrite <- (dsubst_closed0 es p) by (apply Hpc; auto). apply Hsub. auto.
        -- apply Hsub. auto.
      * unfold esB. destruct (tpars_closed t (mr_arity mr r)) eqn:Ec; [apply Hpc; auto|apply Hcp; exact Hcl].
      * apply Hxp. exact Hfx.
      * apply Hap. exact Hac.
    + intros n M n' M' H1 H2 H3 H4. apply tles_tblock_env'. apply HmE; lia.
    + intros n M H1 H2. unfold tblock_env. destruct (tpars_closed t (mr_arity mr r)).
      * split; [constructor|]. intros i v _ Hv. destruct i; discriminate.
      * destruct (HoE (S (S n)) M ltac:(lia) H2) as [Hw Hh]. split; [exact Hw|]. intros i v Hi Hv. apply (Hh i v); [|exact Hv].
        apply in_flat_map in Hi as (p & Hp & Hi). apply (spine_arg_facts t p (HparsI p Hp)). exact Hi.
    + unfold esB, tblock_env. destruct (tpars_closed t (mr_arity mr r)); [constructor|].
      apply (tdecs_fam E M0); [exact HmE|exact (eok_twf _ _ _ _ HoE)|exact HdE|lia|lia].
    + exists (S (S (Nat.max M0 (Nat.max hf hB)))). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      unfold t. rewrite ueval_app_S, ?uokeval_app_S, Hr. fold t. rewrite (proj2 (Nat.eqb_eq _ _) Esat).
      destruct (Hhf m M ltac:(lia) ltac:(lia)) as ((fs & Efs & Hfs) & Hkf). cbv beta in Efs, Hkf. rewrite Efs.
      destruct (HoA (S m) M ltac:(lia) ltac:(lia)) as [_ HhA].
      assert (Hblk : HH k M (Tblock r (mr_npars mr r) t (tblock_env t (mr_arity mr r) (E (S m) M)) fs)).
      { apply hh2_blk.
        - apply Forall_forall. intros p Hp. apply (spine_arg_facts t p (HparsI p Hp)). exact Hac.
        - intros i v Hi Hv. unfold tblock_env in Hv. destruct (tpars_closed t (mr_arity mr r)); [destruct i; discriminate|].
          destruct (HoE (S m) M ltac:(lia) ltac:(lia)) as [_ Hh]. apply (Hh i v); [|exact Hv].
          apply in_flat_map in Hi as (p & Hp & Hi). apply (spine_arg_facts t p (HparsI p Hp)). exact Hi.
        - rewrite Forall_forall in Hfs. exact Hfs. }
      destruct m as [|m']; [lia|].
      destruct (A (S (S m')) M) as [|x args] eqn:EA;
        [rewrite uapply_nil, uokapply_nil; split; [discriminate|split; [exact Hblk|split; [exact Hkf|exact I]]]|].
      rewrite uapply_S, ?uokapply_S. split; [discriminate|]. split; [|split; [exact Hkf|apply (HhB m' M); lia]].
      apply hh2_accu; [constructor|].
      intros y Hy. apply in_app_iff in Hy as [Hy|Hy].
      * pose proof (proj1 (HhB m' M ltac:(lia) ltac:(lia))) as HB'. rewrite Forall_forall in HB'. apply HB', Hy.
      * apply in_app_iff in Hy as [Hy|Hy]; [rewrite Forall_forall in Hfs; apply Hfs, Hy|].
        rewrite Forall_forall in HhA. apply HhA, Hy.
  - (* not saturated: the arguments, then the constructor *)
    destruct (evargs_ok k (spine_args t) (fun n M => E (S n) M) M0 es) as [hv Hhv]; auto.
    + apply Forall_forall. intros x Hx. destruct (spine_arg_facts t x Hx) as (_ & _ & Hax & Hcx & Hxx).
      split; [|split; [|split]].
      * apply (Pall_eval _ k). apply HB. apply Hsub. exact Hx.
      * apply Hcx. exact Hcl.
      * apply Hxx. exact Hfx.
      * apply Hax. exact Hac.
    + apply (eok_sub k (fvs 0 t)); [|exact HoE']. intros i Hi. apply in_flat_map in Hi as (x & Hx & Hi).
      apply (spine_arg_facts t x Hx). exact Hi.
    + exists (S (S (S (S (Nat.max M0 hv))))). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      unfold t. rewrite ueval_app_S, ?uokeval_app_S, Hr. fold t. rewrite Esat.
      destruct (Hhv m M ltac:(lia) ltac:(lia)) as ((vs & Evs & Hvs) & Hkv). cbv beta in Evs, Hkv. fold (spine_args t) in Hkv |- *.
      rewrite Evs.
      destruct (ctor_eval_ok k M m r (E (S m) M) (vs ++ A (S m) M)) as (Hc1 & Hc2 & Hc3);
        [lia|apply Forall_app; split; [exact Hvs|apply HoA; lia]|].
      split; [exact Hc1|split; [exact Hc2|split; [exact Hkv|exact Hc3]]].
Qed.

Lemma is_bot_false : forall v, v <> Tbot -> is_bot v = false.
Proof. intros [] H; try reflexivity. congruence. Qed.

(** The scrutinee of a projection or a match: evaluated, forced. *)
Lemma scrut_fam : forall T k c (E : lfam) M0 es, Below T -> olt (dsubst es 0 c) T ->
  lmono E M0 -> eok k (fvs 0 c) E M0 -> tdecs (E M0 M0) es ->
  iclosed (length es) c = true -> ifix_ok c = true -> acode k c ->
  exists h u, M0 <= h /\ R (dsubst es 0 c) u /\
    vmono (fun n M => force_val (eval F mr gr hk n (Gk k M) c (E (S n) M) [])) h /\
    vok k (fun n M => force_val (eval F mr gr hk n (Gk k M) c (E (S n) M) [])) h /\
    tdec (force_val (eval F mr gr hk h (Gk k h) c (E (S h) h) [])) u /\
    (forall n M, h <= n -> h <= M -> is_thunk (force_val (eval F mr gr hk n (Gk k M) c (E (S n) M) [])) = false) /\
    (forall n M, h <= n -> h <= M -> ok_eval F mr gr hk hok n (Gk k M) c (E (S n) M) []).
Proof.
  intros T k c E M0 es HB Ho HmE HoE HdE Hcl Hfx Hac.
  destruct (sub_eval k (dsubst es 0 c) c (fun n M => E (S n) M) M0 es (Pall_eval _ k (HB _ Ho) c))
    as (h & u & Hh & Hr & HmV & HoV & HdV & Hf & Hk); auto.
  - apply (lmono_S E). exact HmE.
  - apply (eok_S k _ E). exact HoE.
  - apply (tdecs_fam E M0); [exact HmE|exact (eok_twf _ _ _ _ HoE)|exact HdE|lia|lia].
  - destruct (force_vfam k _ h u h HmV HoV HdV (le_n _) Hf) as (u' & Hr' & HmW & HoW & HdW & HtW).
    exists h, u'. split; [exact Hh|]. split; [eapply kired_trans; eauto|]. auto.
Qed.

Lemma tdec_blk_inv : forall r np bt prho fs u, tdec (Tblock r np bt prho fs) u ->
  exists esp ts, tdecs prho esp /\ forallb (iclosed (length prho)) (tblock_pars np bt) = true /\ tdecs fs ts /\
    u = mkIApps (Ictor r) (map (dsubst esp 0) (tblock_pars np bt) ++ ts).
Proof. intros r np bt prho fs u H. inversion H; subst. eauto 10. Qed.

Lemma tdec_actor_inv : forall r args u, tdec (Taccu (TActor r) args) u ->
  exists ts, tdecs args ts /\ u = mkIApps (Ictor r) ts.
Proof. intros r args u H. inversion H as [| | | | | | |? ? ta ts Ha Hts]; subst. inversion Ha; subst. eauto. Qed.

Lemma proj_ok : forall T k p c (E A : lfam) M0 es as_, Below T ->
    lmono E M0 -> lmono A M0 -> eok k (fvs 0 (Iproj p c)) E M0 -> lok k A M0 ->
    tdecs (E M0 M0) es -> tdecs (A M0 M0) as_ -> T = mkIApps (dsubst es 0 (Iproj p c)) as_ ->
    iclosed (length es) (Iproj p c) = true -> ifix_ok (Iproj p c) = true -> acode k (Iproj p c) ->
    halts k (fun n M => eval F mr gr hk n (Gk k M) (Iproj p c) (E n M) (A n M)) (OKe k (Iproj p c) E A).
Proof.
  intros T k p c E A M0 es as_ HB HmE HmA HoE HoA HdE HdA ET Hcl Hfx Hac.
  assert (Hoc : olt (dsubst es 0 c) T).
  { rewrite ET. apply (kolt_ole _ _ _ _ _ (dsubst es 0 (Iproj p c))); [apply kolt_sub; unfold dsubst; cbn [strip isubst]; constructor|].
    apply kisub_ole, isub_mkIApps_head. }
  destruct (scrut_fam T k c E M0 es HB Hoc HmE HoE HdE Hcl Hfx Hac) as (hc & uc & Hhc & Hrc & HmS & HoS & HdS & HtS & HkS).
  set (SC := fun n M => force_val (eval F mr gr hk n (Gk k M) c (E (S n) M) [])) in *.
  change (tdec (SC hc hc) uc) in HdS.
  assert (HnbS : forall n M, hc <= n -> hc <= M -> SC n M <> Tbot) by (intros; apply (ktwf_neq_bot F dA Ft mr R); apply HoS; auto).
  assert (HRT : R T (mkIApps (Iproj p uc) as_)).
  { rewrite ET. apply kired_mkIApps_head. unfold dsubst. cbn [strip isubst]. apply kired_proj. exact Hrc. }
  assert (Hucl : iclosed 0 uc = true) by exact (tdec_closed _ _ HdS).
  assert (Hpf : forall n M, hc <= n -> hc <= M -> proj_fires F mr p (SC n M) = proj_fires F mr p (SC hc hc)).
  { intros n M H1 H2. apply proj_fires_tle; [apply HmS; lia|apply HnbS; lia]. }
  destruct (proj_fires F mr p (SC hc hc)) eqn:Ef.
  2:{ exists (S (S hc)). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite ueval_proj_S, ?uokeval_proj_S.
      fold (SC m M). rewrite (is_bot_false _ (HnbS m M ltac:(lia) ltac:(lia))), (Hpf m M) by lia. try rewrite Ef.
      destruct (apply_accu_ok k M m (Gk k M) (TAproj p (SC m M)) (A (S m) M) eq_refl) as (Ha1 & Ha2 & Ha3); [|apply HoA; lia|lia|].
      { apply hh2_accu; [apply hha2_proj; apply HoS; lia|intros ? []]. }
      split; [exact Ha1|split; [exact Ha2|split; [apply HkS; lia|exact Ha3]]]. }
  (* the projection fires: the scrutinee is a constructor application *)
  destruct (HoS hc hc (le_n _) (le_n _)) as [Hw0 Hh0].
  assert (Hc0 : tis_ctor (SC hc hc) = true).
  { unfold proj_fires in Ef. apply andb_prop in Ef as [Ef _]. apply andb_prop in Ef as [Ef _].
    apply andb_prop in Ef as [_ Ef]. exact Ef. }
  destruct (ctor_dec F dA Ft mr R (SC hc hc) uc Hw0 Hc0 HdS) as (args & Eu & Hlen).
  set (i := pr_npars (mr_rd mr) p + pr_arg (mr_rd mr) p).
  assert (Hstep : forall x, nth_error args i = Some x -> olt (mkIApps x as_) T).
  { intros x Hx. eapply kolt_ired_cred; [exact HRT|]. apply kcred_mkIApps_head. rewrite Eu.
    apply HFt_k, proj_step; [exact Ef|exact Hx|rewrite <- Eu; exact Hucl]. }
  (* the field as an [apply] *)
  assert (Hfield : forall (V : vfam) h0 x (Q : nat -> nat -> Prop), hc <= h0 -> vmono V h0 -> vok k V h0 -> tdec (V h0 h0) x ->
            nth_error args i = Some x ->
            (forall m M, h0 <= m -> h0 <= M -> eval F mr gr hk (S m) (Gk k M) (Iproj p c) (E (S m) M) (A (S m) M) =
                apply F mr gr hk m (Gk k M) (V m M) (A (S m) M)) ->
            (forall m M, h0 <= m -> h0 <= M -> ok_eval F mr gr hk hok (S m) (Gk k M) (Iproj p c) (E (S m) M) (A (S m) M) =
                (ok_eval F mr gr hk hok m (Gk k M) c (E (S m) M) [] /\ Q m M)) ->
            (forall m M, h0 <= m -> h0 <= M -> ok_apply F mr gr hk hok m (Gk k M) (V m M) (A (S m) M) -> Q m M) ->
            halts k (fun n M => eval F mr gr hk n (Gk k M) (Iproj p c) (E n M) (A n M)) (OKe k (Iproj p c) E A)).
  { intros V h0 x Q Hh0' HmV HoV HdV Hx Heq Heqk HQ.
    destruct (Pall_apply _ k (HB _ (Hstep x Hx)) V (fun n M => A (S n) M) h0 x as_) as [h' Hh']; auto.
    - apply (lmono_up _ M0); [lia|]. apply (lmono_S A). exact HmA.
    - apply (lok_up k _ M0); [lia|]. apply (lok_S k A). exact HoA.
    - apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia].
    - exists (S (Nat.max h0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite Heq, Heqk by lia. destruct (Hh' m M) as (Ha1 & Ha2 & Ha3); [lia|lia|].
      split; [exact Ha1|split; [exact Ha2|split; [apply HkS; lia|apply HQ; [lia|lia|exact Ha3]]]]. }
  assert (Hbase : (forall m M, hc <= m -> hc <= M -> eval F mr gr hk (S m) (Gk k M) (Iproj p c) (E (S m) M) (A (S m) M) =
                apply F mr gr hk m (Gk k M) (Taccu (TAproj p (SC m M)) nil) (A (S m) M)) ->
            (forall m M, hc <= m -> hc <= M -> ok_eval F mr gr hk hok (S m) (Gk k M) (Iproj p c) (E (S m) M) (A (S m) M) =
                (ok_eval F mr gr hk hok m (Gk k M) c (E (S m) M) [] /\
                 ok_apply F mr gr hk hok m (Gk k M) (Taccu (TAproj p (SC m M)) nil) (A (S m) M))) ->
            halts k (fun n M => eval F mr gr hk n (Gk k M) (Iproj p c) (E n M) (A n M)) (OKe k (Iproj p c) E A)).
  { intros Hq Hqk. exists (S (S hc)). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite (Hq m M), (Hqk m M) by lia.
    destruct (apply_accu_ok k M m (Gk k M) (TAproj p (SC m M)) (A (S m) M) eq_refl) as (Ha1 & Ha2 & Ha3); [|apply HoA; lia|lia|].
    { apply hh2_accu; [apply hha2_proj; apply HoS; lia|intros ? []]. }
    split; [exact Ha1|split; [exact Ha2|split; [apply HkS; lia|exact Ha3]]]. }
  assert (Hunf : forall m M, hc <= m -> hc <= M -> eval F mr gr hk (S m) (Gk k M) (Iproj p c) (E (S m) M) (A (S m) M) =
    match SC m M with
    | Tblock _ np bt prho fs =>
        if Nat.ltb i np then
          match nth_error (tblock_pars np bt) i with
          | Some q => apply F mr gr hk m (Gk k M) (mkthunk F mr gr hk m (Gk k M) q prho) (A (S m) M)
          | None => apply F mr gr hk m (Gk k M) (Taccu (TAproj p (SC m M)) nil) (A (S m) M)
          end
        else
          match nth_error fs (i - np) with
          | Some a => apply F mr gr hk m (Gk k M) a (A (S m) M)
          | None => apply F mr gr hk m (Gk k M) (Taccu (TAproj p (SC m M)) nil) (A (S m) M)
          end
    | Taccu _ cargs =>
        match nth_error cargs i with
        | Some a => apply F mr gr hk m (Gk k M) a (A (S m) M)
        | None => apply F mr gr hk m (Gk k M) (Taccu (TAproj p (SC m M)) nil) (A (S m) M)
        end
    | _ => apply F mr gr hk m (Gk k M) (Taccu (TAproj p (SC m M)) nil) (A (S m) M)
    end).
  { intros m M H1 H2. rewrite ueval_proj_S. fold (SC m M).
    rewrite (is_bot_false _ (HnbS m M H1 H2)), (Hpf m M H1 H2). try rewrite Ef. reflexivity. }
  assert (Hunfk : forall m M, hc <= m -> hc <= M -> ok_eval F mr gr hk hok (S m) (Gk k M) (Iproj p c) (E (S m) M) (A (S m) M) =
    (ok_eval F mr gr hk hok m (Gk k M) c (E (S m) M) [] /\
    match SC m M with
    | Tblock _ np bt prho fs =>
        if Nat.ltb i np then
          match nth_error (tblock_pars np bt) i with
          | Some q => ok_mkthunk F mr gr hk hok m (Gk k M) q prho /\ ok_apply F mr gr hk hok m (Gk k M) (mkthunk F mr gr hk m (Gk k M) q prho) (A (S m) M)
          | None => ok_apply F mr gr hk hok m (Gk k M) (Taccu (TAproj p (SC m M)) nil) (A (S m) M)
          end
        else
          match nth_error fs (i - np) with
          | Some a => ok_apply F mr gr hk hok m (Gk k M) a (A (S m) M)
          | None => ok_apply F mr gr hk hok m (Gk k M) (Taccu (TAproj p (SC m M)) nil) (A (S m) M)
          end
    | Taccu _ cargs =>
        match nth_error cargs i with
        | Some a => ok_apply F mr gr hk hok m (Gk k M) a (A (S m) M)
        | None => ok_apply F mr gr hk hok m (Gk k M) (Taccu (TAproj p (SC m M)) nil) (A (S m) M)
        end
    | _ => ok_apply F mr gr hk hok m (Gk k M) (Taccu (TAproj p (SC m M)) nil) (A (S m) M)
    end)).
  { intros m M H1 H2. rewrite uokeval_proj_S. fold (SC m M).
    rewrite (is_bot_false _ (HnbS m M H1 H2)), (Hpf m M H1 H2). try rewrite Ef. reflexivity. }
  destruct (SC hc hc) as [| | | |r np bt prho0 fs0| |a0 cargs0|] eqn:E0; try discriminate.
  - (* a block *)
    destruct (proj_blk SC hc HmS HnbS r np bt prho0 fs0 E0) as (EV & HmP & HmF).
    destruct (tdec_blk_inv _ _ _ _ _ _ HdS) as (esp & ts & Hesp & Hclp & Hts & Eu').
    cbn [tctor_r] in Eu. rewrite Eu in Eu'. apply mkIApps_ctor_inj' in Eu'. destruct Eu' as [_ Eargs]. subst args.
    assert (HBw : Forall twf prho0 /\ Forall twf fs0 /\ length (tblock_pars np bt) = np /\
                  forallb ifix_ok (tblock_pars np bt) = true) by (inversion Hw0; auto).
    destruct HBw as (Hwp & Hwf & Hlp & Hfxp).
    assert (HBh : Forall (acode k) (tblock_pars np bt)) by (inversion Hh0; auto). rename HBh into Hacp.
    destruct (Nat.ltb_spec i np) as [Hi|Hi].
    + (* a parameter: a thunk of it *)
      destruct (nth_error (tblock_pars np bt) i) as [q|] eqn:Eq.
      2:{ exfalso. apply nth_error_None in Eq. lia. }
      assert (Hq : In q (tblock_pars np bt)) by (eapply nth_error_In; eauto).
      assert (Hx : nth_error (map (dsubst esp 0) (tblock_pars np bt) ++ ts) i = Some (dsubst esp 0 q))
        by (rewrite nth_error_app1 by (rewrite length_map; lia); rewrite nth_error_map, Eq; reflexivity).
      assert (Hqo : olt (dsubst esp 0 q) T).
      { apply (kole_olt _ _ _ _ _ uc).
        - rewrite Eu. apply kisub_ole. apply isub_mkIApps_arg. eapply nth_error_In; exact Hx.
        - eapply kole_olt; [apply (kired_ole (mr_rd mr) glob Ft O); exact Hrc|exact Hoc]. }
      assert (HoP : eok k (fvs 0 q) (fun n M => p_prho (SC n M)) hc).
      { intros n M H1 H2. destruct (HoS n M H1 H2) as [Hw Hh]. rewrite (EV n M) in Hw, Hh by auto.
        inversion Hw; inversion Hh; subst. split; [assumption|]. intros j v Hj Hv. eauto using in_flat_map_Exists.
        match goal with H : forall i v, In i (flat_map _ _) -> _ |- _ => apply (H j v); [|exact Hv] end.
        apply in_flat_map. eauto. }
      assert (Hclq : iclosed (length esp) q = true).
      { rewrite <- (tdecs_length _ _ Hesp). rewrite forallb_forall in Hclp. apply Hclp, Hq. }
      assert (Hfxq : ifix_ok q = true) by (rewrite forallb_forall in Hfxp; apply Hfxp, Hq).
      assert (Hacq : acode k q) by (rewrite Forall_forall in Hacp; apply Hacp, Hq).
      assert (HdP : tdecs (p_prho (SC hc hc)) esp) by (rewrite E0; exact Hesp).
      destruct (mkthunk_ok k q (fun n M => p_prho (SC n M)) hc esp (Pall_eval _ k (HB _ Hqo) q) HmP HoP HdP Hclq Hfxq Hacq)
        as [hq Hhq].
      apply (Hfield (fun n M => mkthunk F mr gr hk n (Gk k M) q (p_prho (SC n M))) (Nat.max hc hq) (dsubst esp 0 q)
               (fun m M => ok_mkthunk F mr gr hk hok m (Gk k M) q (p_prho (SC m M)) /\
                  ok_apply F mr gr hk hok m (Gk k M) (mkthunk F mr gr hk m (Gk k M) q (p_prho (SC m M))) (A (S m) M)));
        [lia| | | |exact Hx| | |].
      * intros n M n' M' H1 H2 H3 H4. apply mkthunk_mono; [lia|apply gtle_Gk; lia|apply HmP; lia].
      * intros n M H1 H2. split; [|apply Hhq; lia]. apply mkthunk_twf; [apply gtab_ok_Gk| | |exact Hfxq].
        -- apply (eok_twf _ _ _ _ HoP); lia.
        -- rewrite (fam_len _ hc esp n M HmP HdP) by lia. exact Hclq.
      * apply ILLazySound.mkthunk_dec; [|rewrite (fam_len _ hc esp _ _ HmP HdP) by lia; exact Hclq].
        apply (tdecs_fam (fun n M => p_prho (SC n M)) hc); [exact HmP|exact (eok_twf _ _ _ _ HoP)|exact HdP|lia|lia].
      * intros m M H1 H2. rewrite Hunf by lia. rewrite (EV m M) at 1 by lia. cbv iota beta.
        rewrite (proj2 (Nat.ltb_lt _ _) Hi), Eq. reflexivity.
      * intros m M H1 H2. rewrite Hunfk by lia. rewrite (EV m M) at 1 by lia. cbv iota beta.
        rewrite (proj2 (Nat.ltb_lt _ _) Hi), Eq. reflexivity.
      * intros m M H1 H2 Hk. split; [apply Hhq; lia|exact Hk].
    + (* a field *)
      destruct (nth_error fs0 (i - np)) as [x0|] eqn:Ex.
      2:{ apply Hbase; intros m M H1 H2; [rewrite Hunf by lia|rewrite Hunfk by lia]; rewrite (EV m M) at 1 by lia; cbv iota beta;
          rewrite (proj2 (Nat.ltb_ge _ _) Hi);
          (rewrite (proj2 (nth_error_None _ _)); [reflexivity|]); apply nth_error_None in Ex;
          rewrite <- (tles_length _ _ (HmF hc hc m M (le_n _) (le_n _) H1 H2)); rewrite E0; exact Ex. }
      destruct (tdecs_nth _ _ _ _ Hts Ex) as (tx & Htx & Hdx).
      assert (Hx : nth_error (map (dsubst esp 0) (tblock_pars np bt) ++ ts) i = Some tx)
        by (rewrite nth_error_app2 by (rewrite length_map; lia); rewrite length_map, Hlp; exact Htx).
      assert (Ex' : nth_error (p_args (SC hc hc)) (i - np) = Some x0) by (rewrite E0; exact Ex).
      assert (HoF : lok k (fun n M => p_args (SC n M)) hc).
      { intros n M H1 H2. destruct (HoS n M H1 H2) as [Hw Hh]. rewrite (EV n M) in Hw, Hh by auto.
        inversion Hw; inversion Hh; subst. split; [assumption|]. apply Forall_forall. assumption. }
      destruct (nth_vfam k (fun n M => p_args (SC n M)) hc (i - np) x0 tx HmF HoF Ex' Hdx) as (HmV & HoV & HdV).
      apply (Hfield _ hc tx (fun m M => ok_apply F mr gr hk hok m (Gk k M) (match nth_error (p_args (SC m M)) (i - np) with
                                          Some v => v | None => Tbot end) (A (S m) M)) (le_n _) HmV HoV HdV Hx);
        intros m M H1 H2; [rewrite Hunf by lia|rewrite Hunfk by lia|tauto]; rewrite (EV m M) at 1 by lia; cbv iota beta;
        rewrite (proj2 (Nat.ltb_ge _ _) Hi);
        destruct (nth_fam k (fun n M => p_args (SC n M)) hc (i - np) x0 HmF HoF Ex' m M H1 H2) as (a & Ea & _ & _);
        cbv beta in Ea; rewrite Ea; reflexivity.
  - (* an accumulator: a constructor *)
    destruct a0 as [|n| | | | | | ]; try discriminate.
    pose proof (proj_accu SC hc HmS HnbS (TActor n) cargs0 E0) as EV.
    assert (EA : forall m M, hc <= m -> hc <= M -> p_atom (SC m M) = TActor n).
    { intros m M H1 H2. pose proof (shape_step SC hc HmS HnbS hc hc m M (le_n _) (le_n _) H1 H2) as H.
      rewrite E0 in H. destruct H as (a' & args' & E' & Ha & _). rewrite E'. cbn in Ha |- *. exact Ha. }
    assert (HmF : lmono (fun n M => p_args (SC n M)) hc).
    { intros n1 M1 n' M' H1 H2 H3 H4. pose proof (shape_step SC hc HmS HnbS n1 M1 n' M' H1 H2 H3 H4) as H.
      rewrite (EV n1 M1) in H by auto. destruct H as (a' & args' & E' & _ & Hs). rewrite E'. exact Hs. }
    assert (HoF : lok k (fun n M => p_args (SC n M)) hc).
    { intros n1 M1 H1 H2. destruct (HoS n1 M1 H1 H2) as [Hw Hh]. rewrite (EV n1 M1) in Hw, Hh by auto.
      inversion Hw; inversion Hh; subst. split; [assumption|]. apply Forall_forall. assumption. }
    destruct (tdec_actor_inv _ _ _ HdS) as (ts & Hts & Eu').
    cbn [tctor_r] in Eu. rewrite Eu in Eu'. apply mkIApps_ctor_inj' in Eu'. destruct Eu' as [_ Eargs]. subst args.
    destruct (nth_error cargs0 i) as [x0|] eqn:Ex.
    + destruct (tdecs_nth _ _ _ _ Hts Ex) as (tx & Htx & Hdx).
      assert (Ex' : nth_error (p_args (SC hc hc)) i = Some x0) by (rewrite E0; exact Ex).
      destruct (nth_vfam k (fun n M => p_args (SC n M)) hc i x0 tx HmF HoF Ex' Hdx) as (HmV & HoV & HdV).
      apply (Hfield _ hc tx (fun m M => ok_apply F mr gr hk hok m (Gk k M) (match nth_error (p_args (SC m M)) i with
                                          Some v => v | None => Tbot end) (A (S m) M)) (le_n _) HmV HoV HdV Htx);
        intros m M H1 H2; [rewrite Hunf by lia|rewrite Hunfk by lia|tauto]; rewrite (EV m M) at 1 by lia; cbv iota beta;
        destruct (nth_fam k (fun n M => p_args (SC n M)) hc i x0 HmF HoF Ex' m M H1 H2) as (a & Ea & _ & _);
        cbv beta in Ea; rewrite Ea; reflexivity.
    + apply Hbase; intros m M H1 H2; [rewrite Hunf by lia|rewrite Hunfk by lia]; rewrite (EV m M) at 1 by lia; cbv iota beta;
      (rewrite (proj2 (nth_error_None _ _)); [reflexivity|]); apply nth_error_None in Ex;
      rewrite <- (tles_length _ _ (HmF hc hc m M (le_n _) (le_n _) H1 H2)); rewrite E0; exact Ex.
Qed.

(** ** 14. Matches: the branch prologue *)

Lemma has_let_false' : forall ctx, has_let ctx = false -> forall d, In d (map snd ctx) -> d = None.
Proof. exact ILStepCalc.has_let_false. Qed.


Lemma length_bind_ctx' : forall n G mask parv cx rf, length rf = iassum cx -> length (bind_ctx F mr gr hk n G mask parv cx rf) = length cx.
Proof.
  induction n as [|n IH]; intros G mask parv cx rf Hl.
  - rewrite ubind_ctx_0. revert rf Hl. induction cx as [|[na [bd|]] cx IHc]; intros rf Hl; cbn in *; auto.
    destruct rf; cbn in *; [discriminate|]. rewrite IHc; auto.
  - destruct cx as [|[na [bd|]] cx]; [rewrite ubind_ctx_S_nil; reflexivity| |].
    + rewrite ubind_ctx_S_let. cbn in *. rewrite IH; auto.
    + destruct rf as [|a rf]; cbn in Hl; [discriminate|]. rewrite ubind_ctx_S_ass. cbn. rewrite IH; auto.
Qed.

Lemma bind_ctx_twf : forall n G mask parv cx rf, gtab_ok G -> Forall twf parv -> Forall twf rf -> length rf = iassum cx ->
  ictx_closed (length parv) (map snd cx) = true -> ctx_fixok cx = true -> Forall twf (bind_ctx F mr gr hk n G mask parv cx rf).
Proof.
  induction n as [|n IH]; intros G mask parv cx rf HG Hp Hr Hl Hc Hf.
  - rewrite ubind_ctx_0. apply ILLazySound.bind_ctx_bot_twf; auto.
  - destruct cx as [|[na [bd|]] cx]; [rewrite ubind_ctx_S_nil; constructor| |].
    + rewrite ubind_ctx_S_let. cbn in Hc, Hf, Hl. apply andb_prop in Hc as [Hc Hb]. apply andb_prop in Hf as [Hfb Hf].
      assert (Hs := IH G (tl mask) parv cx rf HG Hp Hr Hl Hc Hf). constructor; [|exact Hs].
      destruct (hd false mask); [apply mkthunk_twf; [exact HG| | |exact Hfb]|apply ILLazySound.botthunk_twf; [| |exact Hfb]].
      all: try (apply Forall_app; split; [exact Hs|apply Forall_rev; exact Hp]).
      all: rewrite length_app, length_rev, length_bind_ctx' by exact Hl; rewrite length_map in Hb; exact Hb.
    + destruct rf as [|a rf]; cbn in Hl; [discriminate|]. rewrite ubind_ctx_S_ass. inversion Hr; subst.
      constructor; [assumption|]. apply IH; auto.
Qed.

Lemma mkthunks_twf : forall n G ps e, gtab_ok G -> Forall twf e -> forallb (iclosed (length e)) ps = true ->
  forallb ifix_ok ps = true -> Forall twf (mkthunks F mr gr hk n G ps e).
Proof.
  induction n as [|n IH]; intros G ps e HG He Hc Hf; [rewrite umkthunks_0; apply ILLazySound.botthunks_twf; auto|].
  destruct ps as [|p ps]; [rewrite umkthunks_S_nil; constructor|]. rewrite umkthunks_S_cons, ?uokmkthunks_S_cons.
  cbn in Hc, Hf. apply andb_prop in Hc as [Hc1 Hc]. apply andb_prop in Hf as [Hf1 Hf].
  constructor; [apply mkthunk_twf|apply IH]; auto.
Qed.

Lemma case_fields_mono : forall n n' G G' npar sc sc', n <= n' -> gtle G G' -> tle sc sc' -> sc <> Tbot ->
  tles (case_fields F mr gr hk n G npar sc) (case_fields F mr gr hk n' G' npar sc').
Proof.
  intros n n' G G' npar sc sc' Hn HG H Hb. pose proof (tle_inv sc sc' H Hb) as H1.
  destruct sc as [|f args s|mfix rho i|[[og p] e] th|r np bt prho fs|na a b|a args|]; cbn in H1.
  - destruct H1 as (? & -> & _). constructor.
  - destruct H1 as (? & ? & -> & _). constructor.
  - destruct H1 as (? & -> & _). constructor.
  - destruct H1 as (? & ? & -> & _). constructor.
  - destruct H1 as (prho' & fs' & -> & Hp & Hf). cbn [case_fields]. destruct (Nat.leb np npar).
    + apply tles_skipn. exact Hf.
    + apply tles_app; [apply mkthunks_mono; auto|exact Hf].
  - destruct H1 as (? & ? & -> & _). constructor.
  - destruct H1 as (a' & args' & -> & _ & Hs). cbn [case_fields]. apply tles_skipn. exact Hs.
  - contradiction.
Qed.

Lemma case_fields_twf : forall n G npar sc, gtab_ok G -> twf sc -> Forall twf (case_fields F mr gr hk n G npar sc).
Proof.
  intros n G npar sc HG Hw. destruct sc as [| | | |r np bt prho fs| |a args|]; cbn [case_fields]; try constructor.
  - inversion Hw as [| | | |? ? ? ? ? Hwp Hwf Hlp Hclp Hfxp _ _| |]. destruct (Nat.leb np npar).
    + apply Forall_skipn'. exact Hwf.
    + apply Forall_app. split; [|exact Hwf]. apply mkthunks_twf; auto; [apply forallb_skipn; exact Hclp|].
      apply forallb_skipn. exact Hfxp.
  - inversion Hw; subst. apply Forall_skipn'. assumption.
Qed.

Lemma finite_max : forall (P : nat -> nat -> Prop) l, (forall i h h', h <= h' -> P h i -> P h' i) ->
  (forall i, In i l -> exists h, P h i) -> exists h, forall i, In i l -> P h i.
Proof.
  intros P l Hup; induction l as [|x l IH]; intros H; [exists 0; intros i []|].
  destruct (H x (or_introl eq_refl)) as [hx Hx]. destruct IH as [hl Hl]; [intros; apply H; right; assumption|].
  exists (Nat.max hx hl). intros i [<-|Hi]; [eapply Hup; [|exact Hx]; lia|eapply Hup; [|apply Hl; exact Hi]; lia].
Qed.

Lemma nassum_o_strip : forall l, nassum_o (map (option_map strip) l) = nassum_o l.
Proof. induction l as [|[x|] l IH]; cbn; auto. Qed.

Lemma length_ictx_subst' : forall parts cx trf, length trf = iassum cx ->
  length (ictx_subst parts (map (option_map strip) (map snd cx)) trf) = length cx.
Proof.
  intros parts cx trf H. rewrite length_ictx_subst; [rewrite !length_map; reflexivity|].
  rewrite nassum_o_strip, <- iassum_nassum_o. exact H.
Qed.

(** WP-U7f2b: the reachability mask ([ILLazyMachine.used_mask]).  A
    mask is closed if every free index of a reached let body, inside the
    context, is reached. *)
Definition mask_closed (mask : list bool) (cx : list (aname * option il)) : Prop :=
  forall j na bd i, nth_error cx j = Some (na, Some bd) -> nth_error mask j = Some true -> In i (fvs 0 bd) ->
    S (j + i) < length cx -> nth_error mask (S (j + i)) = Some true.

Lemma nth_error_tl {X} : forall (l : list X) i, nth_error (tl l) i = nth_error l (S i).
Proof. intros [|x l] i; [destruct i|]; reflexivity. Qed.

Lemma mask_closed_tl : forall mask d cx, mask_closed mask (d :: cx) -> mask_closed (tl mask) cx.
Proof.
  intros mask d cx H j na bd i Hj Hm Hi Hl. rewrite nth_error_tl in Hm |- *.
  apply (H (S j) na bd i); [exact Hj|exact Hm|exact Hi|cbn; lia].
Qed.

Lemma used_mask_fvs : forall cx F0 i, In i F0 -> i < length cx -> nth_error (used_mask cx F0) i = Some true.
Proof.
  induction cx as [|[na ob] cx IH]; intros F0 i Hi Hl; cbn in Hl; [lia|]. cbn [used_mask].
  destruct i as [|i]; cbn [nth_error].
  - f_equal. apply existsb_exists. exists 0. split; [exact Hi|reflexivity].
  - apply IH; [|lia].
    assert (Hi' : In i (map pred (filter (fun i => negb (Nat.eqb i 0)) F0))).
    { apply in_map_iff. exists (S i). split; [reflexivity|]. apply filter_In. split; [exact Hi|reflexivity]. }
    destruct ob as [bd|]; [destruct (existsb (Nat.eqb 0) F0); [apply in_or_app; right|]|]; exact Hi'.
Qed.

Lemma used_mask_closed : forall cx F0, mask_closed (used_mask cx F0) cx.
Proof.
  induction cx as [|[na0 ob] cx IH]; intros F0 j na bd i Hj Hm Hi Hl; [destruct j; discriminate|].
  cbn [used_mask] in Hm |- *. destruct j as [|j]; cbn [nth_error] in Hj, Hm |- *.
  - injection Hj as -> ->. injection Hm as Hm. change (existsb (Nat.eqb 0) F0 = true) in Hm. rewrite Hm. cbn in Hl.
    apply used_mask_fvs; [apply in_or_app; left; exact Hi|lia].
  - apply (IH _ j na bd i Hj Hm Hi). cbn in Hl. lia.
Qed.

(** Where a reached binder comes from: the body's free indices, or a
    reached let body before it. *)
Lemma used_mask_src : forall cx F0 j, nth_error (used_mask cx F0) j = Some true ->
  In j F0 \/ exists i na bd, i < j /\ nth_error cx i = Some (na, Some bd) /\
    nth_error (used_mask cx F0) i = Some true /\ In (j - S i) (fvs 0 bd).
Proof.
  induction cx as [|[na0 ob] cx IH]; intros F0 j Hj; [destruct j; discriminate|].
  cbn [used_mask] in Hj |- *. destruct j as [|j]; cbn [nth_error] in Hj.
  - left. injection Hj as Hj. change (existsb (Nat.eqb 0) F0 = true) in Hj.
    apply existsb_exists in Hj as (x & Hx & Ex). apply Nat.eqb_eq in Ex. subst x. exact Hx.
  - set (u := existsb (Nat.eqb 0) F0) in *.
    set (F' := map pred (filter (fun i => negb (Nat.eqb i 0)) F0)) in *.
    assert (HF' : In j F' -> In (S j) F0).
    { intros H. unfold F' in H. apply in_map_iff in H as (x & Ex & Hx). apply filter_In in Hx as [Hx Hn].
      destruct x as [|x]; [discriminate|]. cbn in Ex. subst x. exact Hx. }
    destruct (IH _ j Hj) as [Hd|(i & na & bd & Hi & Hci & Hmi & Hfi)].
    + destruct ob as [bd|]; [destruct u eqn:Eu|].
      * apply in_app_iff in Hd as [Hd|Hd]; [|left; apply HF'; exact Hd].
        right. exists 0, na0, bd. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
        replace (S j - 1) with j by lia. exact Hd.
      * left. apply HF'. exact Hd.
      * left. apply HF'. exact Hd.
    + right. exists (S i), na, bd. split; [lia|]. split; [exact Hci|]. split; [exact Hmi|].
      replace (S j - S (S i)) with (j - S i) by lia. exact Hfi.
Qed.

Lemma ictx_subst_let_nth : forall parts cx' trf i bd ui, nth_error cx' i = Some (Some bd) ->
  nth_error (ictx_subst parts cx' trf) i = Some ui ->
  ui = isubst (skipn (S i) (ictx_subst parts cx' trf) ++ List.rev parts) 0 bd.
Proof.
  intros parts cx'. induction cx' as [|[b|] cx' IH]; intros trf i bd ui Hi Hu; [destruct i; discriminate|..].
  - cbn [ictx_subst] in Hu |- *. destruct i as [|i]; cbn [nth_error] in Hi, Hu.
    + injection Hi as ->. injection Hu as <-. reflexivity.
    + rewrite (IH trf i bd ui Hi Hu). reflexivity.
  - destruct trf as [|a trf]; cbn [ictx_subst] in Hu |- *; [destruct i; discriminate|].
    destruct i as [|i]; cbn [nth_error] in Hi, Hu; [discriminate|].
    rewrite (IH trf i bd ui Hi Hu). reflexivity.
Qed.

Lemma nth_error_skipn' {X} : forall n (l : list X) i, nth_error (skipn n l) i = nth_error l (n + i).
Proof. induction n as [|n IH]; intros [|x l] i; cbn; auto; destruct i; reflexivity. Qed.

(** Every reached instance has a property closed under subterms, if the
    body's direct requests have it. *)
Lemma used_mask_reach : forall (Q : il -> Prop) ctx parts trf F0,
  (forall j u, In j F0 -> nth_error (ictx_subst parts (map (option_map strip) (map snd ctx)) trf) j = Some u -> Q u) ->
  (forall u u', Q u -> isub_rt u' u -> Q u') ->
  forall j u, nth_error (used_mask ctx F0) j = Some true ->
    nth_error (ictx_subst parts (map (option_map strip) (map snd ctx)) trf) j = Some u -> Q u.
Proof.
  intros Q ctx parts trf F0 Hd Hsub j. induction j as [j IHj] using lt_wf_ind. intros u Hm Hu.
  set (Sx := ictx_subst parts (map (option_map strip) (map snd ctx)) trf) in *.
  destruct (used_mask_src ctx F0 j Hm) as [Hj|(i & na & bd & Hi & Hci & Hmi & Hfi)]; [exact (Hd j u Hj Hu)|].
  assert (Hj' : j < length Sx) by (apply nth_error_Some; congruence).
  destruct (nth_error Sx i) as [ui|] eqn:Eui; [|apply nth_error_None in Eui; lia].
  assert (Hci' : nth_error (map (option_map strip) (map snd ctx)) i = Some (Some (strip bd)))
    by (rewrite !nth_error_map, Hci; reflexivity).
  pose proof (ictx_subst_let_nth parts _ trf i (strip bd) ui Hci' Eui) as Eu.
  apply (Hsub ui u (IHj i Hi ui Hmi Eui)). rewrite Eu.
  apply (isub_isubst bd 0 _ (j - S i) u Hfi).
  rewrite nth_error_app1 by (rewrite length_skipn; unfold Sx in Hj'; lia). rewrite nth_error_skipn'.
  replace (S i + (j - S i)) with j by lia. exact Hu.
Qed.

(** The let binders of a branch context: the relevant ones (their
    decoding below [T]) halt. *)
Lemma bind_ctx_rel : forall T k, Below T -> forall cx mask (PV RF : lfam) M0 parts trf,
  lmono PV M0 -> lok k PV M0 -> tdecs (PV M0 M0) parts ->
  lmono RF M0 -> lok k RF M0 -> tdecs (RF M0 M0) trf -> length trf = iassum cx ->
  ictx_closed (length parts) (map snd cx) = true -> ctx_fixok cx = true ->
  Forall (fun d => match snd d with Some bd => acode k bd | None => True end) cx ->
  mask_closed mask cx ->
  forall j u, nth_error (ictx_subst parts (map (option_map strip) (map snd cx)) trf) j = Some u -> olt u T ->
  nth_error mask j = Some true ->
  exists h, forall n M, h <= n -> h <= M ->
    exists v, nth_error (bind_ctx F mr gr hk n (Gk k M) mask (PV n M) cx (RF n M)) j = Some v /\ HH k M v.
Proof.
  intros T k HB cx. induction cx as [|[na [bd|]] cx IH];
    intros mask PV RF M0 parts trf HmP HoP HdP HmR HoR HdR Hl Hc Hf Ha Hmc j u Hj Hu Hmj.
  - destruct j; discriminate.
  - cbn [map option_map snd ictx_subst] in Hj. cbn in Hl, Hc, Hf. apply andb_prop in Hc as [Hc Hcb].
    apply andb_prop in Hf as [Hfb Hf]. inversion Ha as [|? ? Hab Ha']; subst. cbn in Hab.
    rewrite length_map in Hcb.
    assert (HlS : length (ictx_subst parts (map (option_map strip) (map snd cx)) trf) = length cx)
      by (apply length_ictx_subst'; exact Hl).
    set (S' := ictx_subst parts (map (option_map strip) (map snd cx)) trf) in *.
    assert (HmP' := lmono_S PV M0 HmP). assert (HmR' := lmono_S RF M0 HmR).
    assert (HoP' := lok_S k PV M0 HoP). assert (HoR' := lok_S k RF M0 HoR).
    assert (HdP' : tdecs (PV (S M0) M0) parts) by (apply (tdecs_fam PV M0); [exact HmP|exact (lok_twf _ _ _ HoP)|exact HdP|lia|lia]).
    assert (HdR' : tdecs (RF (S M0) M0) trf) by (apply (tdecs_fam RF M0); [exact HmR|exact (lok_twf _ _ _ HoR)|exact HdR|lia|lia]).
    assert (Hmc' := mask_closed_tl _ _ _ Hmc).
    destruct j as [|j].
    + (* the let binder itself: a thunk of its body *)
      cbn in Hj. injection Hj as <-.
      assert (HlenP : forall n M, M0 <= n -> M0 <= M -> length (PV (S n) M) = length parts)
        by (intros; eapply fam_len; eauto; lia).
      assert (HlenR : forall n M, M0 <= n -> M0 <= M -> length (RF (S n) M) = iassum cx)
        by (intros; rewrite <- Hl; eapply fam_len; eauto; lia).
      (* the relevant positions of the body *)
      destruct (finite_max (fun h i => i < length cx -> forall n M, h <= n -> h <= M ->
                  exists v, nth_error (bind_ctx F mr gr hk n (Gk k M) (tl mask) (PV (S n) M) cx (RF (S n) M)) i = Some v /\ HH k M v)
                  (fvs 0 bd)) as [hr Hhr].
      { intros i h h' Hh H Hi n M H1 H2. apply H; auto; lia. }
      { intros i Hi. destruct (Nat.ltb_spec i (length cx)) as [Hlt|Hge]; [|exists 0; intros; lia].
        destruct (nth_error S' i) as [ui|] eqn:Eui; [|apply nth_error_None in Eui; lia].
        destruct (IH (tl mask) (fun n M => PV (S n) M) (fun n M => RF (S n) M) M0 parts trf) with (j := i) (u := ui)
          as [hi Hhi]; auto.
        - apply (kole_olt _ _ _ _ _ (isubst (S' ++ List.rev parts) 0 (strip bd))); [|exact Hu].
          apply kisub_ole. apply isub_isubst with i; [exact Hi|]. rewrite nth_error_app1 by lia. exact Eui.
        - rewrite nth_error_tl. apply (Hmc 0 na bd i eq_refl Hmj Hi). cbn [length]. lia.
        - exists hi. intros _. exact Hhi. }
      set (PE := fun n M => bind_ctx F mr gr hk n (Gk k M) (tl mask) (PV (S n) M) cx (RF (S n) M) ++ List.rev (PV (S n) M)).
      set (h0 := Nat.max M0 hr).
      destruct (mkthunk_ok k bd PE h0 (S' ++ List.rev parts)) as [ht Hht].
      * apply (Pall_eval _ k). apply HB. exact Hu.
      * intros n M n' M' H1 H2 H3 H4. unfold PE. apply tles_app; [apply bind_ctx_mono; [lia|apply gtle_Gk; lia| |]|].
        -- apply HmP; lia.
        -- apply HmR; lia.
        -- apply tles_rev. apply HmP; lia.
      * intros n M H1 H2. unfold PE. split.
        -- apply Forall_app. split; [|apply Forall_rev; apply HoP; lia].
           apply bind_ctx_twf; [apply gtab_ok_Gk|apply HoP; lia|apply HoR; lia|apply HlenR; lia|rewrite HlenP by lia; exact Hc|exact Hf].
        -- intros i v Hi Hv. destruct (Nat.ltb_spec i (length cx)) as [Hlt|Hge].
           ++ rewrite nth_error_app1 in Hv by (rewrite length_bind_ctx' by (apply HlenR; lia); lia).
              destruct (Hhr i Hi Hlt n M ltac:(lia) ltac:(lia)) as (v' & Ev' & Hv'). congruence.
           ++ rewrite nth_error_app2 in Hv by (rewrite length_bind_ctx' by (apply HlenR; lia); lia).
              apply nth_error_In in Hv. apply in_rev in Hv. destruct (HoP (S n) M ltac:(lia) ltac:(lia)) as [_ Hh].
              rewrite Forall_forall in Hh. apply Hh, Hv.
      * unfold PE. apply tdecs_app; [|apply tdecs_rev; apply (tdecs_fam PV M0); [exact HmP|exact (lok_twf _ _ _ HoP)|exact HdP|lia|lia]].
        eapply proj2. apply (ILLazySound.bind_ctx_dec F mr gr hk h0 (Gk k h0) (tl mask) (PV (S h0) h0) cx (RF (S h0) h0) parts trf).
        -- apply (tdecs_fam PV M0); [exact HmP|exact (lok_twf _ _ _ HoP)|exact HdP|lia|lia].
        -- apply (tdecs_fam RF M0); [exact HmR|exact (lok_twf _ _ _ HoR)|exact HdR|lia|lia].
        -- apply HlenR; lia.
        -- rewrite HlenP by lia. exact Hc.
      * rewrite length_app, length_rev, HlS. exact Hcb.
      * exact Hfb.
      * exact Hab.
      * assert (Hhd : hd false mask = true) by (destruct mask; cbn in Hmj |- *; congruence).
        exists (S (Nat.max h0 ht)). intros n M H1 H2. destruct n as [|m]; [lia|]. rewrite ubind_ctx_S_let, Hhd. cbn [nth_error].
        eexists; split; [reflexivity|]. apply (Hht m M); lia.
    + cbn in Hj. destruct (IH (tl mask) (fun n M => PV (S n) M) (fun n M => RF (S n) M) M0 parts trf) with (j := j) (u := u)
        as [h Hh]; auto; [rewrite nth_error_tl; exact Hmj|].
      exists (S h). intros n M H1 H2. destruct n as [|m]; [lia|]. rewrite ubind_ctx_S_let. cbn [nth_error].
      apply (Hh m M); lia.
  - cbn in Hl, Hc, Hf. inversion Ha as [|? ? _ Ha']; subst.
    destruct trf as [|ta trf]; cbn in Hl; [discriminate|]. injection Hl as Hl.
    cbn [map option_map snd ictx_subst] in Hj.
    assert (Hcons : forall n M, M0 <= n -> M0 <= M -> RF n M = hd Tbot (RF n M) :: tl (RF n M))
      by (intros; eapply fam_cons; eauto).
    destruct j as [|j].
    + exists (S M0). intros n M H1 H2. destruct n as [|m]; [lia|]. rewrite (Hcons (S m) M) by lia.
      rewrite ubind_ctx_S_ass, ?uokbind_ctx_S_ass. cbn [nth_error]. eexists; split; [reflexivity|].
      apply (lok_hd k RF M0 ta trf HmR HoR HdR); lia.
    + cbn in Hj. destruct (tdecs_hd_tl (fun n M => RF (S n) M) M0 ta trf) as [_ Htl].
      { apply (tdecs_fam RF M0); [exact HmR|exact (lok_twf _ _ _ HoR)|exact HdR|lia|lia]. }
      assert (HmP' := lmono_S PV M0 HmP). assert (HoP' := lok_S k PV M0 HoP).
      assert (HmR' := lmono_S (fun n M => tl (RF n M)) M0 (lmono_tl RF M0 HmR)).
      assert (HoR' := lok_S k (fun n M => tl (RF n M)) M0 (lok_tl k RF M0 HoR)).
      assert (HdP' : tdecs (PV (S M0) M0) parts) by (apply (tdecs_fam PV M0); [exact HmP|exact (lok_twf _ _ _ HoP)|exact HdP|lia|lia]).
      destruct (IH (tl mask) (fun n M => PV (S n) M) (fun n M => tl (RF (S n) M)) M0 parts trf) with (j := j) (u := u)
        as [h Hh]; auto; [exact (mask_closed_tl _ _ _ Hmc)|rewrite nth_error_tl; exact Hmj|].
      exists (S (Nat.max M0 h)). intros n M H1 H2. destruct n as [|m]; [lia|]. rewrite (Hcons (S m) M) by lia.
      rewrite ubind_ctx_S_ass. cbn [nth_error]. apply (Hh m M); lia.
Qed.

(** WP-U7f2: the run of [bind_ctx] is adequate (every issued let
    suspension, i.e. every reached let binder, is), when every reached
    instance is below [T]. *)
Lemma bind_ctx_okm : forall T k, Below T -> forall cx mask (PV RF : lfam) M0 parts trf,
  lmono PV M0 -> lok k PV M0 -> tdecs (PV M0 M0) parts ->
  lmono RF M0 -> lok k RF M0 -> tdecs (RF M0 M0) trf -> length trf = iassum cx ->
  ictx_closed (length parts) (map snd cx) = true -> ctx_fixok cx = true ->
  Forall (fun d => match snd d with Some bd => acode k bd | None => True end) cx ->
  mask_closed mask cx ->
  (forall j u, nth_error (ictx_subst parts (map (option_map strip) (map snd cx)) trf) j = Some u ->
     nth_error mask j = Some true -> olt u T) ->
  exists h, forall n M, h <= n -> h <= M -> ok_bind_ctx F mr gr hk hok n (Gk k M) mask (PV n M) cx (RF n M).
Proof.
  intros T k HB cx. induction cx as [|[na [bd|]] cx IH];
    intros mask PV RF M0 parts trf HmP HoP HdP HmR HoR HdR Hl Hc Hf Ha Hmc Hall.
  - exists 1. intros n M H1 _. destruct n as [|n]; [lia|]. rewrite uokbind_ctx_S_nil. exact I.
  - cbn [map option_map snd ictx_subst] in Hall. cbn in Hl, Hc, Hf. apply andb_prop in Hc as [Hc Hcb].
    apply andb_prop in Hf as [Hfb Hf]. inversion Ha as [|? ? Hab Ha']; subst. cbn in Hab.
    rewrite length_map in Hcb.
    assert (HlS : length (ictx_subst parts (map (option_map strip) (map snd cx)) trf) = length cx)
      by (apply length_ictx_subst'; exact Hl).
    set (S' := ictx_subst parts (map (option_map strip) (map snd cx)) trf) in *.
    assert (HmP' := lmono_S PV M0 HmP). assert (HmR' := lmono_S RF M0 HmR).
    assert (HoP' := lok_S k PV M0 HoP). assert (HoR' := lok_S k RF M0 HoR).
    assert (HdP' : tdecs (PV (S M0) M0) parts) by (apply (tdecs_fam PV M0); [exact HmP|exact (lok_twf _ _ _ HoP)|exact HdP|lia|lia]).
    assert (HdR' : tdecs (RF (S M0) M0) trf) by (apply (tdecs_fam RF M0); [exact HmR|exact (lok_twf _ _ _ HoR)|exact HdR|lia|lia]).
    assert (Hmc' := mask_closed_tl _ _ _ Hmc).
    destruct (IH (tl mask) (fun n M => PV (S n) M) (fun n M => RF (S n) M) M0 parts trf) as [hl Hhl]; auto.
    { intros j u Hj Hm. apply (Hall (S j) u); [exact Hj|rewrite <- nth_error_tl; exact Hm]. }
    destruct (hd false mask) eqn:Hhd.
    2:{ exists (S hl). intros n M H1 H2. destruct n as [|m]; [lia|]. rewrite uokbind_ctx_S_let, Hhd.
        split; [apply Hhl; lia|exact I]. }
    assert (Hmj : nth_error mask 0 = Some true) by (destruct mask; cbn in Hhd |- *; congruence).
    assert (Hu : olt (isubst (S' ++ List.rev parts) 0 (strip bd)) T) by (apply (Hall 0); [reflexivity|exact Hmj]).
    assert (HlenP : forall n M, M0 <= n -> M0 <= M -> length (PV (S n) M) = length parts)
      by (intros; eapply fam_len; eauto; lia).
    assert (HlenR : forall n M, M0 <= n -> M0 <= M -> length (RF (S n) M) = iassum cx)
      by (intros; rewrite <- Hl; eapply fam_len; eauto; lia).
    destruct (finite_max (fun h i => i < length cx -> forall n M, h <= n -> h <= M ->
                exists v, nth_error (bind_ctx F mr gr hk n (Gk k M) (tl mask) (PV (S n) M) cx (RF (S n) M)) i = Some v /\ HH k M v)
                (fvs 0 bd)) as [hr Hhr].
    { intros i h h' Hh H Hi n M H1 H2. apply H; auto; lia. }
    { intros i Hi. destruct (Nat.ltb_spec i (length cx)) as [Hlt|Hge]; [|exists 0; intros; lia].
      destruct (nth_error S' i) as [ui|] eqn:Eui; [|apply nth_error_None in Eui; lia].
      destruct (bind_ctx_rel T k HB cx (tl mask) (fun n M => PV (S n) M) (fun n M => RF (S n) M) M0 parts trf)
        with (j := i) (u := ui) as [hi Hhi]; auto.
      - apply (kole_olt _ _ _ _ _ (isubst (S' ++ List.rev parts) 0 (strip bd))); [|exact Hu].
        apply kisub_ole. apply isub_isubst with i; [exact Hi|]. rewrite nth_error_app1 by lia. exact Eui.
      - rewrite nth_error_tl. apply (Hmc 0 na bd i eq_refl Hmj Hi). cbn [length]. lia.
      - exists hi. intros _. exact Hhi. }
    set (PE := fun n M => bind_ctx F mr gr hk n (Gk k M) (tl mask) (PV (S n) M) cx (RF (S n) M) ++ List.rev (PV (S n) M)).
    set (h0 := Nat.max M0 hr).
    destruct (mkthunk_ok k bd PE h0 (S' ++ List.rev parts)) as [ht Hht].
    + apply (Pall_eval _ k). apply HB. exact Hu.
    + intros n M n' M' H1 H2 H3 H4. unfold PE. apply tles_app; [apply bind_ctx_mono; [lia|apply gtle_Gk; lia| |]|].
      * apply HmP; lia.
      * apply HmR; lia.
      * apply tles_rev. apply HmP; lia.
    + intros n M H1 H2. unfold PE. split.
      * apply Forall_app. split; [|apply Forall_rev; apply HoP; lia].
        apply bind_ctx_twf; [apply gtab_ok_Gk|apply HoP; lia|apply HoR; lia|apply HlenR; lia|rewrite HlenP by lia; exact Hc|exact Hf].
      * intros i v Hi Hv. destruct (Nat.ltb_spec i (length cx)) as [Hlt|Hge].
        -- rewrite nth_error_app1 in Hv by (rewrite length_bind_ctx' by (apply HlenR; lia); lia).
           destruct (Hhr i Hi Hlt n M ltac:(lia) ltac:(lia)) as (v' & Ev' & Hv'). congruence.
        -- rewrite nth_error_app2 in Hv by (rewrite length_bind_ctx' by (apply HlenR; lia); lia).
           apply nth_error_In in Hv. apply in_rev in Hv. destruct (HoP (S n) M ltac:(lia) ltac:(lia)) as [_ Hh].
           rewrite Forall_forall in Hh. apply Hh, Hv.
    + unfold PE. apply tdecs_app; [|apply tdecs_rev; apply (tdecs_fam PV M0); [exact HmP|exact (lok_twf _ _ _ HoP)|exact HdP|lia|lia]].
      eapply proj2. apply (ILLazySound.bind_ctx_dec F mr gr hk h0 (Gk k h0) (tl mask) (PV (S h0) h0) cx (RF (S h0) h0) parts trf).
      * apply (tdecs_fam PV M0); [exact HmP|exact (lok_twf _ _ _ HoP)|exact HdP|lia|lia].
      * apply (tdecs_fam RF M0); [exact HmR|exact (lok_twf _ _ _ HoR)|exact HdR|lia|lia].
      * apply HlenR; lia.
      * rewrite HlenP by lia. exact Hc.
    + rewrite length_app, length_rev, HlS. exact Hcb.
    + exact Hfb.
    + exact Hab.
    + exists (S (Nat.max hl (Nat.max h0 ht))). intros n M H1 H2. destruct n as [|m]; [lia|].
      rewrite uokbind_ctx_S_let, Hhd. split; [apply Hhl; lia|]. apply (Hht m M); lia.
  - cbn in Hl, Hc, Hf. inversion Ha as [|? ? _ Ha']; subst.
    destruct trf as [|ta trf]; cbn in Hl; [discriminate|]. injection Hl as Hl.
    cbn [map option_map snd ictx_subst] in Hall.
    assert (Hcons : forall n M, M0 <= n -> M0 <= M -> RF n M = hd Tbot (RF n M) :: tl (RF n M))
      by (intros; eapply fam_cons; eauto).
    destruct (tdecs_hd_tl (fun n M => RF (S n) M) M0 ta trf) as [_ Htl].
    { apply (tdecs_fam RF M0); [exact HmR|exact (lok_twf _ _ _ HoR)|exact HdR|lia|lia]. }
    assert (HmP' := lmono_S PV M0 HmP). assert (HoP' := lok_S k PV M0 HoP).
    assert (HmR' := lmono_S (fun n M => tl (RF n M)) M0 (lmono_tl RF M0 HmR)).
    assert (HoR' := lok_S k (fun n M => tl (RF n M)) M0 (lok_tl k RF M0 HoR)).
    assert (HdP' : tdecs (PV (S M0) M0) parts) by (apply (tdecs_fam PV M0); [exact HmP|exact (lok_twf _ _ _ HoP)|exact HdP|lia|lia]).
    destruct (IH (tl mask) (fun n M => PV (S n) M) (fun n M => tl (RF (S n) M)) M0 parts trf) as [h Hh]; auto.
    { exact (mask_closed_tl _ _ _ Hmc). }
    { intros j u Hj Hm. apply (Hall (S j) u); [exact Hj|rewrite <- nth_error_tl; exact Hm]. }
    exists (S (Nat.max M0 h)). intros n M H1 H2. destruct n as [|m]; [lia|]. rewrite (Hcons (S m) M) by lia.
    rewrite uokbind_ctx_S_ass. apply (Hh m M); lia.
Qed.

Lemma iota_br_in : forall ci brs sc br, iota_br F mr ci brs sc = Some br -> In br brs.
Proof.
  intros ci brs sc br H. rewrite iota_br_eq in H.
  destruct (f_iota F && tis_ctor sc && gidx_eqb (cr_ind (ILLazyMachine.trd mr) (tctor_r sc)) (ci_ind_i ci)); [|discriminate].
  destruct (nth_error brs (cr_c (ILLazyMachine.trd mr) (tctor_r sc))) as [br'|] eqn:E; [|discriminate].
  destruct (Nat.eqb _ _); [|discriminate]. injection H as <-. eapply nth_error_In; eauto.
Qed.

Lemma iassum_nolet : forall ctx, has_let ctx = false -> iassum ctx = length ctx.
Proof.
  intros ctx H. pose proof (has_let_false' ctx H) as H'. clear H. induction ctx as [|[na [bd|]] ctx IH]; cbn; auto.
  - specialize (H' (Some bd) (or_introl eq_refl)). discriminate.
  - f_equal. apply IH. intros d Hd. apply H'. right. exact Hd.
Qed.

Lemma case_code_facts : forall n k ci pars pr c brs, iclosed n (Icase ci pars pr c brs) = true ->
  ifix_ok (Icase ci pars pr c brs) = true -> acode k (Icase ci pars pr c brs) ->
  (iclosed n c = true /\ ifix_ok c = true /\ acode k c /\ (forall i, In i (fvs 0 c) -> In i (fvs 0 (Icase ci pars pr c brs)))) /\
  (switch_closed n ci pars pr brs = true /\ ifix_ok (Icase ci pars pr (Ictor gidx_first) brs) = true /\
   acode k (Icase ci pars pr (Ictor gidx_first) brs) /\
   (forall i, In i (fvs 0 (Icase ci pars pr (Ictor gidx_first) brs)) -> In i (fvs 0 (Icase ci pars pr c brs)))) /\
  (forall p, In p pars -> iclosed n p = true /\ ifix_ok p = true /\ acode k p /\
     (forall i, In i (fvs 0 p) -> In i (fvs 0 (Icase ci pars pr c brs)))) /\
  (forall ctx b, In (ctx, b) brs -> iclosed (length ctx + n) b = true /\ ictx_closed (length pars) (map snd ctx) = true /\
     ifix_ok b = true /\ ctx_fixok ctx = true /\ acode k b /\
     Forall (fun d => match snd d with Some bd => acode k bd | None => True end) ctx /\
     (forall i, In i (fvs 0 b) -> length ctx <= i -> In (i - length ctx) (fvs 0 (Icase ci pars pr c brs)))).
Proof.
  intros n k ci pars pr c brs Hc Hf Ha. unfold acode in *. unfold switch_closed.
  cbn [iclosed ifix_ok atoms_of fvs] in *. rewrite !Bool.andb_true_iff in *. rewrite !Forall_app in *.
  destruct Hc as [[[Hcp Hcr] Hcc] Hcb]. destruct Hf as [[[Hfp Hfr] Hfc] Hfb]. destruct Ha as (Hap & Har & Hac & Hab).
  split; [|split; [|split]].
  - split; [exact Hcc|]. split; [exact Hfc|]. split; [exact Hac|]. intros i Hi. rewrite !in_app_iff. tauto.
  - split; [repeat split; assumption|]. split; [repeat split; assumption|]. split; [repeat split; auto; constructor|].
    intros i Hi. rewrite !in_app_iff in *. cbn in Hi. tauto.
  - intros p Hp. rewrite forallb_forall in Hcp, Hfp. split; [auto|]. split; [auto|]. split.
    + eapply Forall_flat_map_in; eauto.
    + intros i Hi. rewrite !in_app_iff. left. apply in_flat_map. eauto.
  - intros ctx b Hin. rewrite forallb_forall in Hcb, Hfb. specialize (Hcb _ Hin). specialize (Hfb _ Hin).
    cbn [fst snd] in Hcb, Hfb. rewrite Bool.andb_true_iff in Hcb, Hfb. destruct Hcb as [Hctx Hcb]. destruct Hfb as [Hfx Hfb].
    pose proof (Forall_flat_map_in _ _ _ _ Hab Hin) as Hab'. cbn [fst snd] in Hab'. apply Forall_app in Hab' as [Habx Habb].
    split; [exact Hcb|]. split; [rewrite <- ctxc_ictx_closed; exact Hctx|]. split; [exact Hfb|]. split; [exact Hfx|].
    split; [exact Habb|]. split.
    + clear -Habx. induction ctx as [|[na [bd|]] ctx IH]; constructor; cbn in *; auto.
      * apply Forall_app in Habx. apply Habx.
      * apply IH. apply Forall_app in Habx. apply Habx.
    + intros i Hi Hl. rewrite !in_app_iff. right. right. right. apply in_flat_map. exists (ctx, b). split; [exact Hin|].
      cbn [fst snd]. rewrite Nat.add_0_r. apply fvs_under. replace (i - length ctx + length ctx) with i by lia. exact Hi.
Qed.

Lemma case_fields_hh : forall T k (SC : vfam) h uc npar, Below T -> vmono SC h -> vok k SC h -> tdec (SC h h) uc ->
  olt uc T -> exists h', forall n M, h' <= n -> h' <= M -> Forall (HH k M) (case_fields F mr gr hk n (Gk k M) npar (SC n M)) /\
    match SC n M with
    | Tblock _ np bt prho fs => if Nat.leb np npar then True else ok_mkthunks F mr gr hk hok n (Gk k M) (skipn npar (tblock_pars np bt)) prho
    | _ => True
    end.
Proof.
  intros T k SC h uc npar HB Hm Ho Hd Hu.
  assert (Hnb : forall n M, h <= n -> h <= M -> SC n M <> Tbot) by (intros; apply (ktwf_neq_bot F dA Ft mr R); apply Ho; auto).
  destruct (Ho h h (le_n _) (le_n _)) as [Hw0 Hh0].
  assert (Hnil : forall v, match v with Tblock _ _ _ _ _ | Taccu _ _ => False | _ => True end ->
            forall n G, case_fields F mr gr hk n G npar v = []) by (intros v Hv n0 G0; destruct v; cbn; tauto).
  destruct (SC h h) as [t0 rh0|f0 pa0 s0|mf0 rh0 i0|[[og p] e] th|r np bt prho0 fs0|na0 va0 vb0|a0 args0|] eqn:E0;
    [| | | | | | |exfalso; exact (ktwf_not_bot F dA Ft mr R Hw0)].
  1-4,6: exists h; intros n M H1 H2;
    pose proof (shape_step SC h Hm Hnb h h n M (le_n _) (le_n _) H1 H2) as Hs; rewrite E0 in Hs; cbn [tle1] in Hs;
    first [destruct Hs as (x & y & E & _) | destruct Hs as (x & E & _)]; rewrite E;
    (split; [rewrite Hnil; [apply Forall_nil|exact I]|exact I]).
  - destruct (proj_blk SC h Hm Hnb r np bt prho0 fs0 E0) as (EV & HmP & HmF).
    assert (HF : forall n M, h <= n -> h <= M -> Forall (HH k M) (p_args (SC n M)) /\ Forall twf (p_prho (SC n M))).
    { intros n M H1 H2. destruct (Ho n M H1 H2) as [Hw Hh]. rewrite (EV n M) in Hw, Hh by auto.
      inversion Hw; inversion Hh; subst. split; [apply Forall_forall; assumption|assumption]. }
    destruct (Nat.leb_spec np npar).
    + exists h. intros n M H1 H2. rewrite (EV n M) by auto. cbn [case_fields].
      rewrite (proj2 (Nat.leb_le _ _)) by lia. split; [|exact I]. apply Forall_skipn'. apply HF; auto.
    + destruct (tdec_blk_inv _ _ _ _ _ _ Hd) as (esp & ts & Hesp & Hclp & Hts & Eu).
      assert (HBw : length (tblock_pars np bt) = np /\ forallb ifix_ok (tblock_pars np bt) = true)
        by (inversion Hw0; auto).
      assert (Hacp : Forall (acode k) (tblock_pars np bt) /\
                     (forall i v, In i (flat_map (fvs 0) (tblock_pars np bt)) -> nth_error prho0 i = Some v -> HH k h v))
        by (inversion Hh0; auto).
      destruct (mkthunks_ok k (skipn npar (tblock_pars np bt)) (fun n M => p_prho (SC n M)) h esp) as [hm Hhm].
      * apply Forall_forall. intros p Hp. pose proof (skipn_In' _ _ _ Hp) as Hp'. split; [|split; [|split]].
        -- apply (Pall_eval _ k). apply HB. eapply kolt_trans; [|exact Hu]. rewrite Eu. apply kolt_mkIApps_arg.
           apply in_or_app. left. apply in_map. exact Hp'.
        -- rewrite <- (tdecs_length _ _ Hesp). rewrite forallb_forall in Hclp. apply Hclp, Hp'.
        -- destruct HBw as [_ Hfx]. rewrite forallb_forall in Hfx. apply Hfx, Hp'.
        -- destruct Hacp as [Hacp _]. rewrite Forall_forall in Hacp. apply Hacp, Hp'.
      * exact HmP.
      * intros n M H1 H2. split; [apply HF; auto|]. destruct (Ho n M H1 H2) as [_ Hh]. rewrite (EV n M) in Hh by auto.
        inversion Hh; subst. intros i v Hi Hv. match goal with H : forall i v, In i (flat_map _ _) -> _ |- _ => apply (H i v) end;
          [|exact Hv]. apply in_flat_map in Hi as (p & Hp & Hi). apply in_flat_map. exists p. split; [|exact Hi].
        eapply skipn_In'; eauto.
      * cbv beta. rewrite E0. exact Hesp.
      * exists (Nat.max h hm). intros n M H1 H2. rewrite (EV n M) by lia. cbn [case_fields].
        rewrite (proj2 (Nat.leb_gt _ _)) by lia. destruct (Hhm n M ltac:(lia) ltac:(lia)) as [Hm1 Hm2].
        split; [|exact Hm2]. apply Forall_app. split; [exact Hm1|apply HF; lia].
  - pose proof (proj_accu SC h Hm Hnb a0 args0 E0) as EV.
    exists h. intros n M H1 H2. rewrite (EV n M) by auto. cbn [case_fields]. split; [|exact I]. apply Forall_skipn'.
    destruct (Ho n M H1 H2) as [_ Hh]. rewrite (EV n M) in Hh by auto. inversion Hh; subst. apply Forall_forall. assumption.
Qed.

Lemma case_ok : forall T k ci pars pr c brs (E A : lfam) M0 es as_, Below T -> SNk T ->
    lmono E M0 -> lmono A M0 -> eok k (fvs 0 (Icase ci pars pr c brs)) E M0 -> lok k A M0 ->
    tdecs (E M0 M0) es -> tdecs (A M0 M0) as_ -> T = mkIApps (dsubst es 0 (Icase ci pars pr c brs)) as_ ->
    iclosed (length es) (Icase ci pars pr c brs) = true -> ifix_ok (Icase ci pars pr c brs) = true ->
    acode k (Icase ci pars pr c brs) ->
    halts k (fun n M => eval F mr gr hk n (Gk k M) (Icase ci pars pr c brs) (E n M) (A n M)) (OKe k (Icase ci pars pr c brs) E A).
Proof.
  intros T k ci pars pr c brs E A M0 es as_ HB HSN HmE HmA HoE HoA HdE HdA ET Hcl Hfx Hac.
  destruct (case_code_facts _ k ci pars pr c brs Hcl Hfx Hac) as ((Hclc & Hfxc & Hacc & Hfvc) & (Hsw & Hfxs & Hacs & Hfvs) & Hpars & Hbrs).
  assert (Hlen : forall n M, M0 <= n -> M0 <= M -> length (E n M) = length es) by (intros; eapply fam_len; eauto).
  assert (HdEat : forall n M, M0 <= n -> M0 <= M -> tdecs (E n M) es)
    by (intros; apply (tdecs_fam E M0); [exact HmE|exact (eok_twf _ _ _ _ HoE)|exact HdE|lia|lia]).
  assert (HdAat : forall n M, M0 <= n -> M0 <= M -> tdecs (A n M) as_)
    by (intros; apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia]).
  assert (Hhead : olt (dsubst es 0 (Icase ci pars pr c brs)) T \/ as_ = [] /\ T = dsubst es 0 (Icase ci pars pr c brs)).
  { destruct as_ as [|x as']; [right; auto|left; rewrite ET; apply kolt_mkIApps_head; discriminate]. }
  assert (Hsub : forall x, isubp x (dsubst es 0 (Icase ci pars pr c brs)) -> olt x T).
  { intros x Hx. destruct Hhead as [Ho|[_ ->]]; [eapply kolt_trans; [apply kolt_sub; exact Hx|exact Ho]|apply kolt_sub; exact Hx]. }
  assert (Hoc : olt (dsubst es 0 c) T) by (apply Hsub; unfold dsubst; cbn [strip isubst]; constructor).
  destruct (scrut_fam T k c E M0 es HB Hoc HmE (eok_sub k _ _ E M0 Hfvc HoE) HdE Hclc Hfxc Hacc)
    as (hc & uc & Hhc & Hrc & HmS & HoS & HdS & HtS & HkS).
  set (SC := fun n M => force_val (eval F mr gr hk n (Gk k M) c (E (S n) M) [])) in *.
  change (tdec (SC hc hc) uc) in HdS.
  assert (HnbS : forall n M, hc <= n -> hc <= M -> SC n M <> Tbot) by (intros; apply (ktwf_neq_bot F dA Ft mr R); apply HoS; auto).
  assert (Hucl : iclosed 0 uc = true) by exact (tdec_closed _ _ HdS).
  assert (HRT : R T (mkIApps (switch_term es ci pars pr uc brs) as_)).
  { rewrite ET, dsubst_case. apply kired_mkIApps_head. unfold switch_term. apply kired_case_scr. exact Hrc. }
  assert (Huo : olt uc T) by (eapply kole_olt; [apply (kired_ole (mr_rd mr) glob Ft O); exact Hrc|exact Hoc]).
  assert (Hib : forall n M, hc <= n -> hc <= M -> iota_br F mr ci brs (SC n M) = iota_br F mr ci brs (SC hc hc)).
  { intros n M H1 H2. apply iota_br_tle; [apply HmS; lia|apply HnbS; lia]. }
  destruct (iota_br F mr ci brs (SC hc hc)) as [[ctx b]|] eqn:Eib.
  2:{ (* ι does not fire: the stuck switch, or T1 ([FCaseInvert]) *)
      assert (Hblk : forall m M, S hc <= m -> S hc <= M ->
        apply F mr gr hk m (Gk k M) (Taccu (TAswitch ci pars pr (SC m M) brs (E (S m) M)) nil) (A (S m) M) <> Tbot /\
        HH k M (apply F mr gr hk m (Gk k M) (Taccu (TAswitch ci pars pr (SC m M) brs (E (S m) M)) nil) (A (S m) M)) /\
        ok_apply F mr gr hk hok m (Gk k M) (Taccu (TAswitch ci pars pr (SC m M) brs (E (S m) M)) nil) (A (S m) M)).
      { intros m M H1 H2.
        apply (apply_accu_ok k M m (Gk k M) (TAswitch ci pars pr (SC m M) brs (E (S m) M)) (A (S m) M) eq_refl);
          [|apply HoA; lia|lia].
        apply hh2_accu; [|intros ? []]. apply hha2_switch.
        - apply HoS; lia.
        - exact Hacs.
        - intros i w Hi Hw. destruct (HoE (S m) M ltac:(lia) ltac:(lia)) as [_ Hh]. apply (Hh i w); [apply Hfvs; exact Hi|exact Hw]. }
      destruct (sing_fires F gr ci brs) as [[nidx b]|] eqn:Es.
      2:{ exists (S (S hc)). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite ueval_case_S, ?uokeval_case_S. fold (SC m M).
          rewrite (is_bot_false _ (HnbS m M ltac:(lia) ltac:(lia))), (Hib m M), Es by lia.
          destruct (Hblk m M ltac:(lia) ltac:(lia)) as (Ha1 & Ha2 & Ha3).
          split; [exact Ha1|split; [exact Ha2|split; [apply HkS; lia|exact Ha3]]]. }
      pose proof (ILLazySound.sing_fires_brs _ _ _ _ _ _ Es) as Ebrs. subst brs.
      destruct (Hbrs [] b (or_introl eq_refl)) as (Hclb & _ & Hfxb & _ & Hacb & _ & Hfvb). cbn [length] in Hclb.
      (* the branch under the same stack, a configuration below [T] once the kernel step is taken *)
      assert (Hbr : O (switch_term es ci pars pr uc [([], b)]) (dsubst es 0 b) ->
        fhalts k (fun n M => eval F mr gr hk n (Gk k M) b (E (S n) M) (A (S n) M)) (OKe k b (fun n M => E (S n) M) (fun n M => A (S n) M))).
      { intros HO.
        assert (HT' : olt (mkIApps (dsubst es 0 b) as_) T).
        { eapply kolt_ired_cred; [exact HRT|]. apply kcred_mkIApps_head. apply kc_oracle. exact HO. }
        apply (Pall_eval _ k (HB _ HT') b (fun n M => E (S n) M) (fun n M => A (S n) M) M0 es as_).
        - apply lmono_S. exact HmE.
        - apply lmono_S. exact HmA.
        - apply (eok_sub k (fvs 0 (Icase ci pars pr c [([], b)]))); [|apply eok_S; exact HoE].
          intros i Hi. specialize (Hfvb i Hi ltac:(cbn; lia)). cbn [length] in Hfvb. rewrite Nat.sub_0_r in Hfvb. exact Hfvb.
        - apply lok_S. exact HoA.
        - apply HdEat; lia.
        - apply HdAat; lia.
        - reflexivity.
        - exact Hclb.
        - exact Hfxb.
        - exact Hacb. }
      assert (Hsw' : switch_closed (length es) ci pars pr [([], b)] = true) by exact Hsw.
      destruct nidx as [|k'].
      + (* no index: no hook *)
        destruct (Hbr (KO_sing0 es ci pars pr uc [([], b)] b Es (tdecs_closed _ _ HdE) Hsw' Hucl)) as [hb Hhb].
        exists (S (Nat.max (S hc) hb)). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
        rewrite ueval_case_S, ?uokeval_case_S. fold (SC m M).
        rewrite (is_bot_false _ (HnbS m M ltac:(lia) ltac:(lia))), (Hib m M), Es by lia.
        destruct (Hhb m M ltac:(lia) ltac:(lia)) as (Hb1 & Hb2 & _ & _ & Hb5).
        split; [exact Hb1|split; [exact Hb2|split; [apply HkS; lia|exact Hb5]]].
      + (* indices: the guard hook *)
        assert (HSNs : SNk (switch_term es ci pars pr uc [([], b)])).
        { apply (SNk_isub (mkIApps (switch_term es ci pars pr uc [([], b)]) as_)); [|apply isub_mkIApps_head].
          exact (SNk_kired _ _ HSN HRT). }
        destruct (HT_guard k ci pars pr [([], b)] k' b SC (fun n M => E (S n) M) hc uc es Es HmS HoS HtS
                    (lmono_up _ M0 hc ltac:(lia) (lmono_S E M0 HmE))
                    (eok_up k _ _ M0 hc ltac:(lia) (eok_sub k _ _ (fun n M => E (S n) M) M0 Hfvs (eok_S k _ E M0 HoE))) HdS
                    (HdEat (S hc) hc ltac:(lia) ltac:(lia)) Hsw' HSNs) as (hg & bg & Hg).
        set (h3 := Nat.max (S hc) hg).
        destruct bg.
        * (* [Some true]: the branch *)
          destruct (Hg h3 h3 ltac:(lia) ltac:(lia)) as [Eg _].
          assert (HO : O (switch_term es ci pars pr uc [([], b)]) (dsubst es 0 b)).
          { apply (KO_guard h3 (Gk k h3) ci pars pr (SC h3 h3) [([], b)] (E (S h3) h3) k' b Eg Es (gtab_ok_Gk k h3)).
            - apply HoS; lia.
            - apply HtS; lia.
            - apply (eok_twf _ _ _ _ HoE); lia.
            - rewrite Hlen by lia. exact Hsw'.
            - apply HdEat; lia.
            - apply (tdec_fam SC hc); [exact HmS|intros; apply HoS; auto|exact HdS|lia|lia]. }
          destruct (Hbr HO) as [hb Hhb].
          exists (S (Nat.max h3 hb)). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
          rewrite ueval_case_S, ?uokeval_case_S. fold (SC m M).
          rewrite (is_bot_false _ (HnbS m M ltac:(lia) ltac:(lia))), (Hib m M), Es by lia.
          destruct (Hg m M ltac:(lia) ltac:(lia)) as [Egm Hokm]. rewrite Egm.
          destruct (Hhb m M ltac:(lia) ltac:(lia)) as (Hb1 & Hb2 & _ & _ & Hb5).
          split; [exact Hb1|split; [exact Hb2|split; [apply HkS; lia|split; [exact Hokm|exact Hb5]]]].
        * (* [Some false]: the stuck switch *)
          exists (S h3). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
          rewrite ueval_case_S, ?uokeval_case_S. fold (SC m M).
          rewrite (is_bot_false _ (HnbS m M ltac:(lia) ltac:(lia))), (Hib m M), Es by lia.
          destruct (Hg m M ltac:(lia) ltac:(lia)) as [Egm Hokm]. rewrite Egm.
          destruct (Hblk m M ltac:(lia) ltac:(lia)) as (Ha1 & Ha2 & Ha3).
          split; [exact Ha1|split; [exact Ha2|split; [apply HkS; lia|split; [exact Hokm|exact Ha3]]]]. }
  (* ι *)
  destruct (HoS hc hc (le_n _) (le_n _)) as [Hw0 _].
  destruct (iota_step F dA Ft mr glob gr hk R hc (Gk k hc) ci pars pr brs (SC hc hc) uc (E (S hc) hc) es ctx b Hw0 HdS Eib
              (HdEat (S hc) hc ltac:(lia) ltac:(lia)) ltac:(rewrite Hlen by lia; exact Hsw)) as (fl & Hfl & Hlfl & Hcr).
  destruct (Hbrs ctx b (iota_br_in _ _ _ _ Eib)) as (Hclb & Hctxc & Hfxb & Hctxf & Hacb & Hactx & Hfvb).
  set (Pd := map (dsubst es 0) pars).
  set (Sx := ictx_subst Pd (map (option_map strip) (map snd ctx)) (List.rev fl)).
  assert (HlSx : length Sx = length ctx) by (apply length_ictx_subst'; rewrite length_rev; exact Hlfl).
  assert (ET' : isubst Sx 0 (dsubst es (length ctx) b) = dsubst (Sx ++ es) 0 b).
  { unfold dsubst. rewrite <- HlSx. apply isubst_compose0. exact (tdecs_closed _ _ HdE). }
  set (T' := mkIApps (dsubst (Sx ++ es) 0 b) as_).
  assert (HT' : olt T' T).
  { eapply kolt_ired_cred; [exact HRT|]. unfold T'. rewrite <- ET'. apply kcred_mkIApps_head. apply HFt_k. exact Hcr. }
  (* the parameters' thunks *)
  destruct (mkthunks_ok k pars (fun n M => E (S n) M) M0 es) as [hp Hhp].
  { apply Forall_forall. intros p Hp. destruct (Hpars p Hp) as (Hclp & Hfxp & Hacp & _). split; [|auto].
    apply (Pall_eval _ k). apply HB. apply Hsub. unfold dsubst. cbn [strip isubst].
    destruct (in_split p pars Hp) as (p1 & p2 & ->). rewrite !map_app. cbn [map]. apply is_case_par. }
  { apply (lmono_S E). exact HmE. }
  { apply (eok_sub k (fvs 0 (Icase ci pars pr c brs))); [|apply (eok_S k _ E); exact HoE].
    intros i Hi. apply in_flat_map in Hi as (p & Hp & Hi). apply (Hpars p Hp). exact Hi. }
  { apply HdEat; lia. }
  (* the fields *)
  destruct (case_fields_hh T k SC hc uc (ci_npar_i ci) HB HmS HoS HdS Huo) as [hf Hhf].
  set (PV := fun n M => mkthunks F mr gr hk n (Gk k M) pars (E (S n) M)).
  set (RF := fun n M => List.rev (case_fields F mr gr hk n (Gk k M) (ci_npar_i ci) (SC n M))).
  set (h0 := Nat.max M0 (Nat.max hc (Nat.max hp hf))).
  assert (HmPV : lmono PV h0).
  { intros n M n' M' H1 H2 H3 H4. apply mkthunks_mono; [lia|apply gtle_Gk; lia|apply HmE; lia]. }
  assert (HoPV : lok k PV h0).
  { intros n M H1 H2. split; [|apply Hhp; lia]. apply mkthunks_twf; [apply gtab_ok_Gk|apply (eok_twf _ _ _ _ HoE); lia| |].
    - rewrite Hlen by lia. apply forallb_forall. intros p Hp. apply (Hpars p Hp).
    - apply forallb_forall. intros p Hp. apply (Hpars p Hp). }
  assert (HdPV : tdecs (PV h0 h0) Pd).
  { apply ILLazySound.mkthunks_dec; [apply HdEat; lia|]. rewrite Hlen by lia. apply forallb_forall. intros p Hp. apply (Hpars p Hp). }
  assert (HmRF : lmono RF h0).
  { intros n M n' M' H1 H2 H3 H4. apply tles_rev. apply case_fields_mono; [lia|apply gtle_Gk; lia|apply HmS; lia|apply HnbS; lia]. }
  assert (HoRF : lok k RF h0).
  { intros n M H1 H2. split; apply Forall_rev; [apply case_fields_twf; [apply gtab_ok_Gk|apply HoS; lia]|apply Hhf; lia]. }
  assert (HdRF : tdecs (RF h0 h0) (List.rev fl)).
  { apply tdecs_rev. apply (tdecs_tles (case_fields F mr gr hk hc (Gk k hc) (ci_npar_i ci) (SC hc hc))); [| |exact Hfl].
    - apply case_fields_mono; [lia|apply gtle_Gk; lia|apply HmS; lia|apply HnbS; lia].
    - apply Forall_twf_nonbot. apply case_fields_twf; [apply gtab_ok_Gk|exact Hw0]. }
  assert (HlRF : forall n M, h0 <= n -> h0 <= M -> length (RF n M) = iassum ctx).
  { intros n M H1 H2. rewrite (fam_len RF h0 (List.rev fl) n M HmRF HdRF H1 H2), length_rev. exact Hlfl. }
  assert (HlPV : forall n M, h0 <= n -> h0 <= M -> length (PV n M) = length pars).
  { intros n M H1 H2. rewrite (fam_len PV h0 Pd n M HmPV HdPV H1 H2). unfold Pd. apply length_map. }
  assert (HgE : forall n M i v, M0 <= n -> M0 <= M -> In i (fvs 0 b) -> length ctx <= i ->
            nth_error (E n M) (i - length ctx) = Some v -> HH k M v).
  { intros n M i v H1 H2 Hi Hl Hv. destruct (HoE n M H1 H2) as [_ Hh]. apply (Hh (i - length ctx) v); [|exact Hv].
    apply Hfvb; assumption. }
  destruct (has_let ctx) eqn:Ehl.
  - (* let binders: the relevant ones halt *)
    destruct (finite_max (fun h i => i < length ctx -> forall n M, h <= n -> h <= M ->
                exists v, nth_error (bind_ctx F mr gr hk n (Gk k M) (used_mask ctx (fvs 0 b)) (PV n M) ctx (RF n M)) i = Some v /\ HH k M v)
                (fvs 0 b)) as [hr Hhr].
    { intros i h h' Hh H Hi n M H1 H2. apply H; auto; lia. }
    { intros i Hi. destruct (Nat.ltb_spec i (length ctx)) as [Hlt|Hge]; [|exists 0; intros; lia].
      destruct (nth_error Sx i) as [ui|] eqn:Eui; [|apply nth_error_None in Eui; lia].
      destruct (bind_ctx_rel T k HB ctx (used_mask ctx (fvs 0 b)) PV RF h0 Pd (List.rev fl) HmPV HoPV HdPV HmRF HoRF HdRF)
        with (j := i) (u := ui) as [hi Hhi].
      - rewrite length_rev. exact Hlfl.
      - unfold Pd. rewrite length_map. exact Hctxc.
      - exact Hctxf.
      - exact Hactx.
      - apply used_mask_closed.
      - exact Eui.
      - eapply kole_olt; [|exact HT']. eapply kole_trans.
        + apply kisub_ole. apply (isub_isubst b 0 (Sx ++ es) i ui Hi). rewrite nth_error_app1 by lia. exact Eui.
        + apply kisub_ole. unfold T'. apply isub_mkIApps_head.
      - apply used_mask_fvs; assumption.
      - exists hi. intros _. exact Hhi. }
    set (h1 := Nat.max h0 hr).
    set (Env' := fun n M => bind_ctx F mr gr hk n (Gk k M) (used_mask ctx (fvs 0 b)) (PV n M) ctx (RF n M) ++ E (S n) M).
    destruct (Pall_eval _ k (HB _ HT') b Env' (fun n M => A (S n) M) h1 (Sx ++ es) as_) as [h' Hh'].
    + intros n M n' M' H1 H2 H3 H4. unfold Env'. apply tles_app; [apply bind_ctx_mono|apply HmE]; try lia.
      * apply gtle_Gk. lia.
      * apply HmPV; lia.
      * apply HmRF; lia.
    + apply (lmono_up _ M0); [lia|]. apply (lmono_S A). exact HmA.
    + intros n M H1 H2. unfold Env'. split.
      * apply Forall_app. split; [|apply (eok_twf _ _ _ _ HoE); lia].
        apply bind_ctx_twf; [apply gtab_ok_Gk|apply HoPV; lia|apply HoRF; lia|apply HlRF; lia| |exact Hctxf].
        rewrite HlPV by lia. exact Hctxc.
      * intros i v Hi Hv. destruct (Nat.ltb_spec i (length ctx)) as [Hlt|Hge].
        -- rewrite nth_error_app1 in Hv by (rewrite length_bind_ctx' by (apply HlRF; lia); lia).
           destruct (Hhr i Hi Hlt n M ltac:(lia) ltac:(lia)) as (v' & Ev' & Hv'). congruence.
        -- rewrite nth_error_app2 in Hv by (rewrite length_bind_ctx' by (apply HlRF; lia); lia).
           rewrite length_bind_ctx' in Hv by (apply HlRF; lia). eapply (HgE (S n) M i v); eauto; lia.
    + apply (lok_up k _ M0); [lia|]. apply (lok_S k A). exact HoA.
    + unfold Env'. apply tdecs_app; [|apply HdEat; lia].
      eapply proj2. apply (ILLazySound.bind_ctx_dec F mr gr hk h1 (Gk k h1) (used_mask ctx (fvs 0 b)) (PV h1 h1) ctx (RF h1 h1) Pd (List.rev fl)).
      * apply (tdecs_fam PV h0); [exact HmPV|exact (lok_twf _ _ _ HoPV)|exact HdPV|lia|lia].
      * apply (tdecs_fam RF h0); [exact HmRF|exact (lok_twf _ _ _ HoRF)|exact HdRF|lia|lia].
      * apply HlRF; lia.
      * rewrite HlPV by lia. exact Hctxc.
    + apply HdAat; lia.
    + reflexivity.
    + rewrite length_app, HlSx. exact Hclb.
    + exact Hfxb.
    + exact Hacb.
    + (* the adequacy of the context's run: every reached instance is below [T] *)
      destruct (bind_ctx_okm T k HB ctx (used_mask ctx (fvs 0 b)) PV RF h0 Pd (List.rev fl) HmPV HoPV HdPV HmRF HoRF HdRF)
        as [hb Hhb].
      { rewrite length_rev. exact Hlfl. }
      { unfold Pd. rewrite length_map. exact Hctxc. }
      { exact Hctxf. }
      { exact Hactx. }
      { apply used_mask_closed. }
      { intros j u Hj Hm. refine (used_mask_reach (fun u => olt u T) ctx Pd (List.rev fl) (fvs 0 b) _ _ j u Hm Hj).
        - intros i ui Hi Eui. assert (Hlt : i < length ctx) by (rewrite <- HlSx; apply nth_error_Some; unfold Sx; congruence).
          eapply kole_olt; [|exact HT']. eapply kole_trans.
          + apply kisub_ole. apply (isub_isubst b 0 (Sx ++ es) i ui Hi). rewrite nth_error_app1 by lia. exact Eui.
          + apply kisub_ole. unfold T'. apply isub_mkIApps_head.
        - intros u0 u' Hu0 Hs. eapply kole_olt; [apply kisub_ole; exact Hs|exact Hu0]. }
      exists (S (Nat.max hb (Nat.max h1 h'))). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite ueval_case_S, uokeval_case_S. fold (SC m M).
      rewrite (is_bot_false _ (HnbS m M ltac:(lia) ltac:(lia))), (Hib m M) by lia. rewrite Ehl.
      destruct (Hh' m M ltac:(lia) ltac:(lia)) as (Ha & Hb & _ & _ & Hc'). split; [exact Ha|split; [exact Hb|]].
      split; [apply HkS; lia|]. split; [apply (proj2 (Hhf m M ltac:(lia) ltac:(lia)))|].
      split; [apply (proj2 (Hhp m M ltac:(lia) ltac:(lia)))|]. split; [apply (Hhb m M); lia|exact Hc'].
  - (* no let binder: the fields, reversed *)
    assert (HSx : Sx = List.rev fl).
    { unfold Sx. apply ictx_subst_none.
      - intros d Hd. rewrite in_map_iff in Hd. destruct Hd as (d' & <- & Hd'). rewrite (has_let_false' ctx Ehl d' Hd'). reflexivity.
      - rewrite length_rev, !length_map, Hlfl. apply iassum_nolet. exact Ehl. }
    set (Env' := fun n M => List.rev_append (case_fields F mr gr hk n (Gk k M) (ci_npar_i ci) (SC n M)) (E (S n) M)).
    destruct (Pall_eval _ k (HB _ HT') b Env' (fun n M => A (S n) M) h0 (Sx ++ es) as_) as [h' Hh'].
    + intros n M n' M' H1 H2 H3 H4. unfold Env'. apply tles_rev_append; [|apply HmE; lia].
      apply case_fields_mono; [lia|apply gtle_Gk; lia|apply HmS; lia|apply HnbS; lia].
    + apply (lmono_up _ M0); [lia|]. apply (lmono_S A). exact HmA.
    + intros n M H1 H2. unfold Env'. rewrite rev_append_rev. split.
      * apply Forall_app. split; [|apply (eok_twf _ _ _ _ HoE); lia]. apply HoRF; lia.
      * intros i v Hi Hv. assert (HlF : length (List.rev (case_fields F mr gr hk n (Gk k M) (ci_npar_i ci) (SC n M))) = length ctx).
        { change (length (RF n M) = length ctx). rewrite HlRF by lia. apply iassum_nolet. exact Ehl. }
        destruct (Nat.ltb_spec i (length ctx)) as [Hlt|Hge].
        -- rewrite nth_error_app1 in Hv by lia. apply nth_error_In in Hv. destruct (HoRF n M H1 H2) as [_ Hh].
           rewrite Forall_forall in Hh. apply Hh, Hv.
        -- rewrite nth_error_app2 in Hv by lia. rewrite HlF in Hv. eapply (HgE (S n) M i v); eauto; lia.
    + apply (lok_up k _ M0); [lia|]. apply (lok_S k A). exact HoA.
    + unfold Env'. rewrite rev_append_rev, HSx. apply tdecs_app; [|apply HdEat; lia]. exact HdRF.
    + apply HdAat; lia.
    + reflexivity.
    + rewrite length_app, HlSx. exact Hclb.
    + exact Hfxb.
    + exact Hacb.
    + exists (S (Nat.max h0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite ueval_case_S, uokeval_case_S. fold (SC m M).
      rewrite (is_bot_false _ (HnbS m M ltac:(lia) ltac:(lia))), (Hib m M) by lia. rewrite Ehl.
      destruct (Hh' m M ltac:(lia) ltac:(lia)) as (Ha & Hb & _ & _ & Hc'). split; [exact Ha|split; [exact Hb|]].
      split; [apply HkS; lia|]. split; [apply (proj2 (Hhf m M ltac:(lia) ltac:(lia)))|exact Hc'].
Qed.

(** ** 15. eval, by induction on the code *)

Lemma dsubst_rel : forall es i u, nth_error es i = Some u -> dsubst es 0 (Irel i) = u.
Proof. intros es i u H. unfold dsubst. cbn. rewrite Nat.sub_0_r, H. reflexivity. Qed.

Lemma eval_ok : forall T k, Below T -> SNk T -> Happly k T -> Heval k T.
Proof.
  intros T k HB HSN HAP t.
  induction t as [t IHt] using (well_founded_induction (well_founded_ltof il osize)).
  intros E A M0 es as_ HmE HmA HoE HoA HdE HdA ET Hcl Hfx Hac.
  apply (eval_fhalts T k t E A M0 es as_ HB HmE HmA HoE HoA HdE HdA ET Hcl Hfx).
  assert (Hlen : forall n M, M0 <= n -> M0 <= M -> length (E n M) = length es) by (intros; eapply fam_len; eauto).
  assert (HdEat : forall n M, M0 <= n -> M0 <= M -> tdecs (E n M) es)
    by (intros; apply (tdecs_fam E M0); [exact HmE|exact (eok_twf _ _ _ _ HoE)|exact HdE|lia|lia]).
  assert (HdAat : forall n M, M0 <= n -> M0 <= M -> tdecs (A n M) as_)
    by (intros; apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia]).
  assert (HmE' := lmono_S E M0 HmE). assert (HmA' := lmono_S A M0 HmA).
  assert (HoE' := eok_S k _ E M0 HoE). assert (HoA' := lok_S k A M0 HoA).
  assert (HdE' : tdecs (E (S M0) M0) es) by (apply HdEat; lia).
  assert (HdA' : tdecs (A (S M0) M0) as_) by (apply HdAat; lia).
  assert (Hes : forallb (iclosed 0) es = true) by exact (tdecs_closed _ _ HdE).
  assert (Hsub : forall x, isubp x (dsubst es 0 t) -> olt x T).
  { intros x Hx. rewrite ET. eapply kolt_ole; [apply kolt_sub; exact Hx|]. apply kisub_ole, isub_mkIApps_head. }
  (* the head is [T] itself or below it *)
  assert (Hhead : forall p, dsubst es 0 p = dsubst es 0 t -> ltof il osize p t -> Heval1 k (dsubst es 0 p) p).
  { intros p Ep Hlt. destruct as_ as [|x xs].
    - rewrite Ep. cbn in ET. rewrite <- ET. apply IHt. exact Hlt.
    - apply (Pall_eval _ k). apply HB. rewrite Ep, ET. apply kolt_mkIApps_head. discriminate. }
  destruct t as [i|g|na B C|na B b|na d B b|f a|r|ci pars pr c brs|p c|mfix i|p|p].
  - (* a variable *)
    cbn [iclosed] in Hcl. apply Nat.ltb_lt in Hcl.
    destruct (nth_error es i) as [ui|] eqn:Eui; [|apply nth_error_None in Eui; lia].
    destruct (nth_error (E (S M0) M0) i) as [v0|] eqn:Ev0.
    2:{ exfalso. apply nth_error_None in Ev0. rewrite Hlen in Ev0 by lia. lia. }
    destruct (tdecs_nth _ _ _ _ HdE' Ev0) as (u0 & Eu0 & Hd0). rewrite Eui in Eu0. injection Eu0 as <-.
    destruct (nth_vfam_env k _ (fun n M => E (S n) M) M0 i v0 ui HmE' HoE' ltac:(cbn; left; lia) Ev0 Hd0)
      as (HmV & HoV & HdV).
    destruct (HAP _ (fun n M => A (S n) M) M0 ui as_ HmV HmA' HoV HoA' HdV HdA') as [h' Hh'].
    { rewrite ET. f_equal. apply dsubst_rel. exact Eui. }
    exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
    rewrite ueval_rel_S, ?uokeval_rel_S, inth_nth_error. pose proof (Hh' m M ltac:(lia) ltac:(lia)) as HH'. cbv beta in HH'.
    destruct (nth_error (E (S m) M) i) as [v|] eqn:Ev; [exact HH'|].
    exfalso. apply nth_error_None in Ev. rewrite Hlen in Ev by lia. lia.
  - (* an atom: its slot *)
    unfold acode in Hac. cbn in Hac. inversion Hac as [|? ? Hg _]; subst.
    set (V := fun (n M : nat) => tlink_slot F mr gr hk gcode M (Gk (gidx_to_nat g) M) g).
    assert (EV : forall M, gget (Gk k M) g = Some (V 0 M)).
    { intros M. unfold V, Gk. rewrite gget_tlink_lt by exact Hg. reflexivity. }
    destruct (HAP V (fun n M => A (S n) M) M0 (Iatom g) as_) as [h' Hh']; auto.
    + intros n M n' M' H1 H2 H3 H4. destruct (proj1 (gtle_Gk k M M' H4) g (V 0 M) (EV M)) as (v' & Ev' & Hle).
      rewrite (EV M') in Ev'. injection Ev' as <-. exact Hle.
    + intros n M H1 H2. destruct (proj1 (gtab_ok_Gk k M) g (V n M) (EV M)) as [Hw _]. split; [exact Hw|].
      apply (hh2_slot k M g). exact (EV M).
    + apply (proj1 (gtab_ok_Gk k M0) g (V M0 M0) (EV M0)).
    + exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite ueval_atom_S, ?uokeval_atom_S, (EV M). apply (Hh' m M); lia.
  - (* a product: the domain, then the value *)
    destruct (sub_eval k (dsubst es 0 B) B (fun n M => E (S n) M) M0 es) as (hb & ub & Hhb & _ & _ & HoV & _ & _ & HkB).
    + apply (Pall_eval _ k). apply HB. apply Hsub. unfold dsubst. cbn [strip isubst]. constructor.
    + exact HmE'.
    + apply (eok_sub k (fvs 0 (Iprod na B C))); [intros j Hj; cbn; apply in_or_app; left; exact Hj|exact HoE'].
    + exact HdE'.
    + reflexivity.
    + cbn in Hcl. apply andb_prop in Hcl. apply Hcl.
    + cbn in Hfx. apply andb_prop in Hfx. apply Hfx.
    + unfold acode in *. cbn in Hac. apply Forall_app in Hac. apply Hac.
    + exists (S (S (Nat.max M0 hb))). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite ueval_prod_S, ?uokeval_prod_S.
      destruct (HoV m M ltac:(lia) ltac:(lia)) as [Hw Hh]. cbv beta in Hw, Hh.
      rewrite (is_bot_false _ (ktwf_neq_bot F dA Ft mr R _ Hw)).
      assert (Hp : HH k M (Tprod na (eval F mr gr hk m (Gk k M) B (E (S m) M) []) (Tclos (Ilam na B C) (E (S m) M)))).
      { apply hh2_prod; [exact Hh|]. apply hh2_clos; [exact Hac|]. apply HoE; lia. }
      destruct m as [|m']; [lia|].
      destruct (A (S (S m')) M) as [|x xs] eqn:EA;
        [rewrite uapply_nil, uokapply_nil; split; [discriminate|split; [exact Hp|split; [apply HkB; lia|exact I]]]|].
      rewrite uapply_S, uokapply_S. split; [discriminate|]. split; [|split; [apply HkB; lia|exact I]].
      apply hh2_accu; [apply hha2_app; exact Hp|].
      rewrite <- EA. apply Forall_forall. apply HoA; lia.
  - (* a λ: its closure *)
    destruct (HAP (fun n M => Tclos (Ilam na B b) (E (S n) M)) (fun n M => A (S n) M) M0 (dsubst es 0 (Ilam na B b)) as_)
      as [h' Hh']; auto.
    + intros n M n' M' H1 H2 H3 H4. apply tle_intro; [discriminate|]. cbn. eexists; split; [reflexivity|]. apply HmE'; lia.
    + intros n M H1 H2. destruct (HoE' n M H1 H2) as [Hw Hh]. split.
      * constructor; [exact Hw| |exact Hfx|reflexivity]. rewrite Hlen by lia. exact Hcl.
      * apply hh2_clos; [exact Hac|exact Hh].
    + constructor; [exact HdE'|rewrite (tdecs_length _ _ HdE'); exact Hcl|reflexivity].
    + exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite ueval_lam_S, ?uokeval_lam_S. apply (Hh' m M); lia.
  - (* a let *)
    unfold acode in Hac. cbn [atoms_of] in Hac. apply Forall_app in Hac as [Hacd Hac']. apply Forall_app in Hac' as [HacB Hacb].
    destruct (f_zeta F) eqn:Ez.
    + destruct (sub_eval k (dsubst es 0 d) d (fun n M => E (S n) M) M0 es) as (hd & ud & Hhd & Hrd & HmV & HoV & HdV & _ & HkD).
      * apply (Pall_eval _ k). apply HB. apply Hsub. unfold dsubst. cbn [strip isubst]. constructor.
      * exact HmE'.
      * apply (eok_sub k (fvs 0 (Ilet na d B b))); [intros j Hj; cbn; apply in_or_app; left; exact Hj|exact HoE'].
      * exact HdE'.
      * reflexivity.
      * cbn in Hcl. apply andb_prop in Hcl as [Hcl _]. apply andb_prop in Hcl. apply Hcl.
      * cbn in Hfx. apply andb_prop in Hfx as [Hfx _]. apply andb_prop in Hfx. apply Hfx.
      * exact Hacd.
      * assert (HT' : olt (mkIApps (dsubst (ud :: es) 0 b) as_) T).
        { rewrite ET. eapply kolt_ired_cred.
          - apply kired_mkIApps_head. unfold dsubst at 1. cbn [strip isubst]. apply kired_let_d. exact Hrd.
          - apply kcred_mkIApps_head. apply HFt_k. apply (zeta_step F mr glob es na d B b ud Ez Hes); [exact (tdec_closed _ _ HdV)|exact Hcl]. }
        destruct (Pall_eval _ k (HB _ HT') b (fun n M => eval F mr gr hk n (Gk k M) d (E (S n) M) [] :: E (S n) M)
                    (fun n M => A (S n) M) hd (ud :: es) as_) as [h' Hh'].
        -- apply lmono_cons; [exact HmV|apply (lmono_up _ M0); [lia|exact HmE']|].
           intros n M H1 H2. apply (ktwf_neq_bot F dA Ft mr R). apply HoV; auto.
        -- apply (lmono_up _ M0); [lia|exact HmA'].
        -- intros n M H1 H2. destruct (HoV n M H1 H2) as [Hw Hh]. destruct (HoE' n M ltac:(lia) ltac:(lia)) as [HwE HhE].
           split; [constructor; assumption|]. intros [|j] v Hj Hv; cbn in Hv.
           ++ injection Hv as <-. exact Hh.
           ++ apply (HhE j v); [|exact Hv]. cbn. apply in_or_app. right. apply in_or_app. right. apply fvs_under1. exact Hj.
        -- apply (lok_up k _ M0); [lia|exact HoA'].
        -- constructor; [exact HdV|apply HdEat; lia].
        -- apply HdAat; lia.
        -- reflexivity.
        -- cbn in Hcl |- *. apply andb_prop in Hcl as [_ Hcl]. exact Hcl.
        -- cbn in Hfx. apply andb_prop in Hfx as [_ Hfx]. exact Hfx.
        -- exact Hacb.
        -- exists (S (Nat.max hd h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite ueval_let_S, ?uokeval_let_S, Ez.
           destruct (HoV m M ltac:(lia) ltac:(lia)) as [Hw _]. cbv beta in Hw.
           rewrite (is_bot_false _ (ktwf_neq_bot F dA Ft mr R _ Hw)).
           destruct (Hh' m M ltac:(lia) ltac:(lia)) as (Ha & Hb & _ & _ & Hc').
           split; [exact Ha|split; [exact Hb|split; [apply HkD; lia|exact Hc']]].
    + exists (S (S M0)). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite ueval_let_S, ?uokeval_let_S, Ez.
      apply apply_accu_ok; [reflexivity| |apply HoA; lia|lia]. apply hh2_accu; [|intros ? []]. apply hha2_let.
      * unfold acode. cbn [atoms_of]. apply Forall_app. split; [exact Hacd|]. apply Forall_app. auto.
      * apply HoE; lia.
  - (* an application *)
    destruct (ctor_head f) as [r|] eqn:Ech; [eapply app_ctor_ok; eauto|].
    destruct (sub_eval k (dsubst es 0 a) a (fun n M => E (S n) M) M0 es) as (ha & ua & Hha & Hra & HmV & HoV & HdV & _ & HkA).
    + apply (Pall_eval _ k). apply HB. apply Hsub. unfold dsubst. cbn [strip isubst]. constructor.
    + exact HmE'.
    + apply (eok_sub k (fvs 0 (Iapp f a))); [intros j Hj; cbn; apply in_or_app; right; exact Hj|exact HoE'].
    + exact HdE'.
    + reflexivity.
    + cbn in Hcl. apply andb_prop in Hcl. apply Hcl.
    + cbn in Hfx. apply andb_prop in Hfx. apply Hfx.
    + unfold acode in *. cbn in Hac. apply Forall_app in Hac. apply Hac.
    + assert (HR : R T (mkIApps (dsubst es 0 f) (ua :: as_))).
      { rewrite ET. exact (ired_mkIApps_arg (dsubst es 0 f) [] _ _ as_ Hra). }
      assert (HE1 : Heval1 k (mkIApps (dsubst es 0 f) (ua :: as_)) f).
      { destruct (kired_ole _ _ _ _ _ _ HR) as [E'|Ho].
        - rewrite E'. apply IHt. unfold ltof. cbn. lia.
        - apply (Pall_eval _ k). apply HB. exact Ho. }
      destruct (HE1 (fun n M => E (S n) M) (fun n M => eval F mr gr hk n (Gk k M) a (E (S n) M) [] :: A (S n) M)
                  ha es (ua :: as_)) as [h' Hh'].
      * apply (lmono_up _ M0); [lia|exact HmE'].
      * apply lmono_cons; [exact HmV|apply (lmono_up _ M0); [lia|exact HmA']|].
        intros n M H1 H2. apply (ktwf_neq_bot F dA Ft mr R). apply HoV; auto.
      * apply (eok_up k _ _ M0); [lia|]. apply (eok_sub k (fvs 0 (Iapp f a))); [intros j Hj; cbn; apply in_or_app; left; exact Hj|exact HoE'].
      * intros n M H1 H2. destruct (HoV n M H1 H2) as [Hw Hh]. destruct (HoA' n M ltac:(lia) ltac:(lia)) as [HwA HhA].
        split; constructor; assumption.
      * apply HdEat; lia.
      * constructor; [exact HdV|apply HdAat; lia].
      * reflexivity.
      * cbn in Hcl. apply andb_prop in Hcl. apply Hcl.
      * cbn in Hfx. apply andb_prop in Hfx. apply Hfx.
      * unfold acode in *. cbn in Hac. apply Forall_app in Hac. apply Hac.
      * exists (S (Nat.max ha h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite ueval_app_S, ?uokeval_app_S, Ech.
        destruct (HoV m M ltac:(lia) ltac:(lia)) as [Hw _]. cbv beta in Hw.
        rewrite (is_bot_false _ (ktwf_neq_bot F dA Ft mr R _ Hw)).
        destruct (Hh' m M ltac:(lia) ltac:(lia)) as (Ha & Hb & _ & _ & Hc').
        split; [exact Ha|split; [exact Hb|split; [apply HkA; lia|exact Hc']]].
  - (* a constructor *)
    exists (Nat.max 3 M0). intros n M H1 H2. apply ctor_eval_ok; [lia|]. apply HoA; lia.
  - (* a match *)
    eapply case_ok; eauto.
  - (* a projection *)
    eapply proj_ok; eauto.
  - (* a fixpoint: its closure *)
    destruct (HAP (fun n M => Tfix mfix (E (S n) M) i) (fun n M => A (S n) M) M0 (dsubst es 0 (Ifix mfix i)) as_)
      as [h' Hh']; auto.
    + intros n M n' M' H1 H2 H3 H4. apply tle_intro; [discriminate|]. cbn. eexists; split; [reflexivity|]. apply HmE'; lia.
    + intros n M H1 H2. destruct (HoE' n M H1 H2) as [Hw Hh]. split.
      * constructor; [exact Hw| |exact Hfx]. rewrite Hlen by lia. exact Hcl.
      * apply hh2_fix; [exact Hac|exact Hh].
    + constructor; [exact HdE'|rewrite (tdecs_length _ _ HdE'); exact Hcl|].
      cbn in Hfx. apply andb_prop in Hfx as [Hi _]. unfold fix_hdr_ok in Hi. apply andb_prop in Hi as [Hi _]. apply Nat.ltb_lt. exact Hi.
    + exists (S (Nat.max M0 h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite ueval_fix_S, ?uokeval_fix_S. apply (Hh' m M); lia.
  - (* a suspension *)
    assert (HEp : Heval1 k (dsubst es 0 p) p) by (apply Hhead; [reflexivity|unfold ltof; cbn; lia]).
    destruct (mkthunk_ok k p (fun n M => E (S n) M) M0 es HEp HmE' HoE' HdE' Hcl Hfx Hac) as [hm Hhm].
    destruct (HAP (fun n M => mkthunk F mr gr hk n (Gk k M) p (E (S n) M)) (fun n M => A (S n) M) (Nat.max M0 hm)
                (dsubst es 0 p) as_) as [h' Hh'].
    + intros n M n' M' H1 H2 H3 H4. apply mkthunk_mono; [lia|apply gtle_Gk; lia|apply HmE'; lia].
    + apply (lmono_up _ M0); [lia|exact HmA'].
    + intros n M H1 H2. split; [|apply (proj1 (Hhm n M ltac:(lia) ltac:(lia)))].
      apply mkthunk_twf; [apply gtab_ok_Gk|apply (eok_twf _ _ _ _ HoE'); lia| |exact Hfx].
      rewrite Hlen by lia. exact Hcl.
    + apply (lok_up k _ M0); [lia|exact HoA'].
    + apply ILLazySound.mkthunk_dec; [apply HdEat; lia|]. rewrite Hlen by lia. exact Hcl.
    + apply HdAat; lia.
    + rewrite ET. reflexivity.
    + exists (S (Nat.max (Nat.max M0 hm) h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
      rewrite ueval_thunk_S, uokeval_thunk_S. destruct (Hh' m M ltac:(lia) ltac:(lia)) as (Ha & Hb & Hc').
      split; [exact Ha|split; [exact Hb|split; [apply (proj2 (Hhm m M ltac:(lia) ltac:(lia)))|exact Hc']]].
  - (* forcing *)
    assert (HEp : Heval1 k (dsubst es 0 p) p) by (apply Hhead; [reflexivity|unfold ltof; cbn; lia]).
    destruct (sub_eval k (dsubst es 0 p) p (fun n M => E (S n) M) M0 es HEp HmE' HoE' HdE' eq_refl Hcl Hfx Hac)
      as (hp & up & Hhp & Hrp & HmV & HoV & HdV & Hf & HkP).
    destruct (force_vfam k _ hp up hp HmV HoV HdV (le_n _) Hf) as (u' & Hr' & HmW & HoW & HdW & _).
    assert (HR : R T (mkIApps u' as_)).
    { rewrite ET. apply kired_mkIApps_head. eapply kired_trans; [exact Hrp|exact Hr']. }
    assert (HA1 : Happly k (mkIApps u' as_)).
    { destruct (kired_ole _ _ _ _ _ _ HR) as [E'|Ho]; [rewrite E'; exact HAP|exact (Pall_apply _ k (HB _ Ho))]. }
    destruct (HA1 (fun n M => force_val (eval F mr gr hk n (Gk k M) p (E (S n) M) [])) (fun n M => A (S n) M) hp u' as_
                HmW (lmono_up _ M0 hp ltac:(lia) HmA') HoW (lok_up k _ M0 hp ltac:(lia) HoA') HdW
                (HdAat (S hp) hp ltac:(lia) ltac:(lia)) eq_refl) as [h' Hh'].
    exists (S (Nat.max hp h')). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta.
    rewrite ueval_force_S, uokeval_force_S. destruct (Hh' m M ltac:(lia) ltac:(lia)) as (Ha & Hb & Hc').
    split; [exact Ha|split; [exact Hb|split; [apply HkP; lia|exact Hc']]].
Qed.

(** ** 16. grab and bind_nest on other code; the induction *)

Lemma grab_ok : forall T k, Heval k T -> Hgrab_on (fun t => is_lam t = true) k T -> Hgrab k T.
Proof.
  intros T k HEV HGL t FN Rh A skip M0 es as_ _ HmR HmA HoR HoA HoF HdR HdA ET Hcl Hfx Hac.
  destruct (is_lam t) eqn:El; [exact (HGL t FN Rh A skip M0 es as_ El HmR HmA HoR HoA HoF HdR HdA ET Hcl Hfx Hac)|].
  destruct (HEV t (fun n M => Rh (S n) M) (fun n M => A (S n) M) M0 es as_) as [h' Hh'].
  - apply (lmono_S Rh). exact HmR.
  - apply (lmono_S A). exact HmA.
  - apply (eok_S k _ Rh). exact HoR.
  - apply (lok_S k A). exact HoA.
  - apply (tdecs_fam Rh M0); [exact HmR|exact (eok_twf _ _ _ _ HoR)|exact HdR|lia|lia].
  - apply (tdecs_fam A M0); [exact HmA|exact (lok_twf _ _ _ HoA)|exact HdA|lia|lia].
  - exact ET.
  - exact Hcl.
  - exact Hfx.
  - exact Hac.
  - exists (S h'). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite ugrab_S, ?uokgrab_S.
    destruct t; try discriminate; destruct (Hh' m M ltac:(lia) ltac:(lia)) as (Ha & Hb & _ & _ & Hc);
      (split; [exact Ha|split; [exact Hb|exact Hc]]).
Qed.

Lemma bind_ok : forall T k, Heval k T -> Hbind_on (fun t => is_lam t = true) k T -> Hbind k T.
Proof.
  intros T k HEV HBL t FN Env Rest All skip M0 es as_ _ Hb HmE HmR HoE HoR HoF HoA HdE HdR ET Hcl Hfx Hac.
  destruct (is_lam t) eqn:El; [exact (HBL t FN Env Rest All skip M0 es as_ El Hb HmE HmR HoE HoR HoF HoA HdE HdR ET Hcl Hfx Hac)|].
  destruct (HEV t (fun n M => Env (S n) M) (fun n M => Rest (S n) M) M0 es as_) as [h' Hh'].
  - apply (lmono_S Env). exact HmE.
  - apply (lmono_S Rest). exact HmR.
  - apply (eok_S k _ Env). exact HoE.
  - apply (lok_S k Rest). exact HoR.
  - apply (tdecs_fam Env M0); [exact HmE|exact (eok_twf _ _ _ _ HoE)|exact HdE|lia|lia].
  - apply (tdecs_fam Rest M0); [exact HmR|exact (lok_twf _ _ _ HoR)|exact HdR|lia|lia].
  - exact ET.
  - exact Hcl.
  - exact Hfx.
  - exact Hac.
  - exists (S h'). intros n M H1 H2. destruct n as [|m]; [lia|]. cbv beta. rewrite ubind_nest_S, ?uokbind_nest_S.
    destruct t; try discriminate; destruct (Hh' m M ltac:(lia) ltac:(lia)) as (Ha & Hb' & _ & _ & Hc);
      (split; [exact Ha|split; [exact Hb'|exact Hc]]).
Qed.

(** The whole statement at [T], from the statement below [T]. *)
Lemma Pall_step : forall T, Below T -> SNk T -> Pall T.
Proof.
  intros T HB HSN k.
  pose proof (grab_lam_ok T k HB) as HGL.
  pose proof (grabrec_ok T k HB) as HGR.
  pose proof (enter_ok T k HB HGR) as HEN.
  pose proof (apply_ok T k HB (apply_nt_ok T k HB HSN HGL HEN)) as HAP.
  pose proof (eval_ok T k HB HSN HAP) as HEV.
  split; [exact HEV|]. split; [exact HAP|]. split; [exact (grab_ok T k HEV HGL)|].
  split; [exact (bind_ok T k HEV (bind_lam_ok T k HB))|]. split; [exact HEN|exact HGR].
Qed.

Lemma Pall_acc : forall T, Acc olt T -> SNk T -> Pall T.
Proof.
  intros T H. induction H as [T _ IH]. intros HSN. apply Pall_step; [|exact HSN].
  intros T' HT'. apply IH; [exact HT'|]. exact (SNk_olt T T' HSN HT').
Qed.

(** ** 17. The theorems *)

(** Every family of configurations of [eval] whose decoding is strongly
    normalising halts for all large enough fuels, on a good value whose
    forced value is good (the form the readback's re-runs use: their
    environments are good values of the first run and fresh variables
    [Taccu (TAid g) nil], δ off at [g]). *)
Theorem halts_family : forall T, Acc olt T -> forall k, Heval k T.
Proof. intros T H k. apply (Pall_acc T H H k). Qed.

(** The top level: the code [t] closed, its decoding [T] strongly
    normalising, its atoms below [k].  §2.9 (G-mix): the order is [cred Ft],
    goodness is over the machine table and the thunk table [Gt M]. *)
Theorem eval_halts : forall T, Acc olt T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr gr hk n (tlink F mr gr hk gcode k M) t [] <> Tbot /\
    hh2 (tlink F mr gr hk gcode k M) (Gt M) k (whnf F mr gr hk n (tlink F mr gr hk gcode k M) t []).
Proof.
  intros T HT k t Ed Hcl Hfx Hac.
  destruct (halts_family T HT k t (fun _ _ => []) (fun _ _ => []) 0 [] []) as [h Hh].
  - apply lmono_nil.
  - apply lmono_nil.
  - apply eok_nil.
  - apply lok_nil.
  - constructor.
  - constructor.
  - cbn. symmetry. exact Ed.
  - exact Hcl.
  - exact Hfx.
  - exact Hac.
  - exists h. intros M n H1 H2. destruct (Hh n M H2 H1) as (_ & _ & Ha & Hb & _). unfold whnf. split; assumption.
Qed.

(** The family version for environments indexed by the table's fuel
    only (the readback's re-runs, [nil] arguments). *)
Corollary halts_env : forall T, Acc olt T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall twf (E M) /\ envh (hh2 (tlink F mr gr hk gcode k M) (Gt M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr hk n (tlink F mr gr hk gcode k M) t (E M) [] <> Tbot /\
      hh2 (tlink F mr gr hk gcode k M) (Gt M) k (eval F mr gr hk n (tlink F mr gr hk gcode k M) t (E M) []) /\
      force_val (eval F mr gr hk n (tlink F mr gr hk gcode k M) t (E M) []) <> Tbot /\
      hh2 (tlink F mr gr hk gcode k M) (Gt M) k (force_val (eval F mr gr hk n (tlink F mr gr hk gcode k M) t (E M) [])).
Proof.
  intros T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac.
  destruct (halts_family T HT k t (fun _ M => E M) (fun _ _ => []) M0 es []) as [h Hh].
  - intros n M n' M' _ H2 _ H4. apply Hm; auto.
  - apply lmono_nil.
  - intros n M _ H2. apply Ho. exact H2.
  - apply lok_nil.
  - exact Hd.
  - constructor.
  - cbn. symmetry. exact ET.
  - exact Hcl.
  - exact Hfx.
  - exact Hac.
  - exists h. intros M n H1 H2. destruct (Hh n M H2 H1) as (Ha & Hb & Hc & Hd' & _). auto.
Qed.

(** WP-U7f2: the same, with the run's adequacy ([ILLazyOk.ok_eval]: no
    call of the run, suspended ones included, reaches fuel [0]). *)
Corollary halts_env_ok : forall T, Acc olt T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall twf (E M) /\ envh (hh2 (tlink F mr gr hk gcode k M) (Gt M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr gr hk n (tlink F mr gr hk gcode k M) t (E M) [] <> Tbot /\
      hh2 (tlink F mr gr hk gcode k M) (Gt M) k (eval F mr gr hk n (tlink F mr gr hk gcode k M) t (E M) []) /\
      force_val (eval F mr gr hk n (tlink F mr gr hk gcode k M) t (E M) []) <> Tbot /\
      hh2 (tlink F mr gr hk gcode k M) (Gt M) k (force_val (eval F mr gr hk n (tlink F mr gr hk gcode k M) t (E M) [])) /\
      ok_eval F mr gr hk hok n (tlink F mr gr hk gcode k M) t (E M) [].
Proof.
  intros T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac.
  destruct (halts_family T HT k t (fun _ M => E M) (fun _ _ => []) M0 es []) as [h Hh].
  - intros n M n' M' _ H2 _ H4. apply Hm; auto.
  - apply lmono_nil.
  - intros n M _ H2. apply Ho. exact H2.
  - apply lok_nil.
  - exact Hd.
  - constructor.
  - cbn. symmetry. exact ET.
  - exact Hcl.
  - exact Hfx.
  - exact Hac.
  - exists h. intros M n H1 H2. exact (Hh n M H2 H1).
Qed.

Corollary eval_halts_ok : forall T, Acc olt T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr gr hk n (tlink F mr gr hk gcode k M) t [] <> Tbot /\
    hh2 (tlink F mr gr hk gcode k M) (Gt M) k (whnf F mr gr hk n (tlink F mr gr hk gcode k M) t []) /\
    ok_eval F mr gr hk hok n (tlink F mr gr hk gcode k M) t [] [].
Proof.
  intros T HT k t Ed Hcl Hfx Hac.
  destruct (halts_family T HT k t (fun _ _ => []) (fun _ _ => []) 0 [] []) as [h Hh].
  - apply lmono_nil.
  - apply lmono_nil.
  - apply eok_nil.
  - apply lok_nil.
  - constructor.
  - constructor.
  - cbn. symmetry. exact Ed.
  - exact Hcl.
  - exact Hfx.
  - exact Hac.
  - exists h. intros M n H1 H2. destruct (Hh n M H2 H1) as (_ & _ & Ha & Hb & Hc). unfold whnf. auto.
Qed.

(** §2.9: [Pall]'s [Happly] conjunct, exported like [halts_env_ok]: a
    good value applied to good arguments, the decoding of the application
    strongly normalising, halts on a good value (with the run's adequacy
    [ok_apply]).  The families are indexed by the table's fuel only. *)
Corollary halts_apply_ok : forall T, Acc olt T ->
  forall k (V : nat -> tvalue) (A : nat -> list tvalue) M0 u as_,
    (forall M M', M0 <= M -> M <= M' -> tle (V M) (V M') /\ tles (A M) (A M')) ->
    (forall M, M0 <= M -> twf (V M) /\ hh2 (tlink F mr gr hk gcode k M) (Gt M) k (V M) /\
                          Forall twf (A M) /\ Forall (hh2 (tlink F mr gr hk gcode k M) (Gt M) k) (A M)) ->
    tdec (V M0) u -> tdecs (A M0) as_ -> mkIApps u as_ = T ->
    exists h, forall M n, h <= M -> h <= n ->
      apply F mr gr hk n (tlink F mr gr hk gcode k M) (V M) (A M) <> Tbot /\
      hh2 (tlink F mr gr hk gcode k M) (Gt M) k (apply F mr gr hk n (tlink F mr gr hk gcode k M) (V M) (A M)) /\
      ok_apply F mr gr hk hok n (tlink F mr gr hk gcode k M) (V M) (A M).
Proof.
  intros T HT k V A M0 u as_ Hm Ho HdV HdA ET.
  destruct (proj1 (proj2 (Pall_acc T HT HT k)) (fun _ M => V M) (fun _ M => A M) M0 u as_) as [h Hh].
  - intros n M n' M' _ H2 _ H4. apply Hm; auto.
  - intros n M n' M' _ H2 _ H4. apply Hm; auto.
  - intros n M _ H2. split; apply Ho; exact H2.
  - intros n M _ H2. split; apply Ho; exact H2.
  - exact HdV.
  - exact HdA.
  - symmetry. exact ET.
  - exists h. intros M n H1 H2. exact (Hh n M H2 H1).
Qed.

End KTerm.
