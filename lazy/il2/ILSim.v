(** * ILSim.v — the machine simulates the calculus, at every flag set
    (DESIGN.md §4.3, §10 M1)

    M1, ported from [model/theories/ILSim.v] ([sim_step] per rule,
    [il_run_sound], [policy_independence]).  Per [istep F] row: a fired row
    is one [cred F] step — β ([GRAB] with enough arguments, [ar] steps), ζ
    ([OPletbind], see below), ι ([SWITCH] on a
    block or an [Actor] with E2's condition, C25), fix ([GRABREC]'s test,
    E5a/E5b), proj ([PROJ] with [f_proj p], C2), δ (R4, C30: the force of a
    global thunk, which decodes to [Iatom g]: [Iatom g ⇒ glob g];
    [GETGLOBAL] is administrative); a blocked row builds or extends an
    accumulator and is administrative (the decoding is unchanged); forcing
    an evaluated thunk is the reduction [wfh_ev] records.  No safety
    hypothesis: the rows test PCUIC's side conditions themselves.

    The ζ row: [OPletbind na A] pushes the let's value (a value decoding to
    [d']) and continues with the body; the decoding goes from [Ilet na d' A'
    b'] to [b'[d']] — one [ih_zeta] step (the redex is closed). *)

From Stdlib Require Import List Arith Lia Relations.
From IL2 Require Import IL ILRed ILMachine ILDecode ILInv.
From IL2 Require ILStepLemmas ILStepCalc ILSimRows.
Import ListNotations.

Set Default Goal Selector "!".

Section Sim.
Variables (F : flags) (c : ilconfig) (glob : nat -> il).

Local Definition rd : readings := rdc c.

(** *** The per-row analysis ([ILSimRows]), dispatched on the code head *)

Lemma step_sound : forall s T s', ILSimRows.rest_ok F c glob s -> dstate rd glob F c s T ->
  istep_opt F c s = Some (IRunning s') -> ILSimRows.step_ok F c glob s' T.
Proof.
  intros [code a fn rho stk ea h] T s' Hr Hd Hs.
  destruct code as [|op k]; [discriminate|].
  destruct op.
  - eapply ILSimRows.row_eval; eauto.
  - eapply ILSimRows.row_access; eauto.
  - eapply ILSimRows.row_global; eauto.
  - eapply ILSimRows.row_pusharg; eauto.
  - eapply ILSimRows.row_letbind; eauto.
  - eapply ILSimRows.row_unbind; eauto.
  - eapply ILSimRows.row_pushret; eauto.
  - eapply ILSimRows.row_apply; eauto.
  - eapply ILSimRows.row_applyn; eauto.
  - eapply ILSimRows.row_appterm; eauto.
  - eapply ILSimRows.row_return_gen; [left; reflexivity|eauto..].
  - eapply ILSimRows.row_return_gen; [right; reflexivity|eauto..].
  - eapply ILSimRows.row_grab; eauto.
  - eapply ILSimRows.row_grabrec; eauto.
  - eapply ILSimRows.row_restart; eauto.
  - eapply ILSimRows.row_closure; eauto.
  - eapply ILSimRows.row_closurerec; eauto.
  - eapply ILSimRows.row_ctor; eauto.
  - eapply ILSimRows.row_makeblock; eauto.
  - eapply ILSimRows.row_makeprod; eauto.
  - eapply ILSimRows.row_bindfields; eauto.
  - eapply ILSimRows.row_proj; eauto.
  - eapply ILSimRows.row_switch; eauto.
  - eapply ILSimRows.row_makeswitch; eauto.
  - eapply ILSimRows.row_accumulate; eauto.
  - eapply ILSimRows.row_lazy; eauto.
  - eapply ILSimRows.row_force; eauto.
  - eapply ILSimRows.row_update; eauto.
  - discriminate.
Qed.

Lemma inv_rest : forall s, inv F c glob s -> ILSimRows.rest_ok F c glob s.
Proof. intros s [_ Hw Hg Hh Hc Hst]. split; [split; [exact Hw|split; assumption]|split; assumption]. Qed.

Lemma step_ok_inv : forall s' T, ILSimRows.step_ok F c glob s' T -> inv F c glob s'.
Proof.
  intros s' T ((T' & Hd & _) & ((Hw & Hg & Hh) & Hc & Hst)). constructor; auto. exists T'. exact Hd.
Qed.

(** The invariant is preserved (moved here from [ILInv.v], verbatim: its
    decoding half is [sim_step]'s per-row analysis). *)
Theorem inv_step : forall s s', inv F c glob s -> istep_opt F c s = Some (IRunning s') -> inv F c glob s'.
Proof.
  intros s s' I Hs. destruct (inv_dec _ _ _ _ I) as (T & Hd).
  exact (step_ok_inv _ _ (step_sound s T s' (inv_rest s I) Hd Hs)).
Qed.

(** One step. *)
Theorem sim_step : forall s T s', inv F c glob s -> dstate rd glob F c s T ->
  istep_opt F c s = Some (IRunning s') ->
  exists T', dstate rd glob F c s' T' /\ ired rd glob F T T'.
Proof. intros s T s' I Hd Hs. exact (proj1 (step_sound s T s' (inv_rest s I) Hd Hs)). Qed.

(** *** Halting *)

Lemma ienter_not_halt : forall v stk ea h v' h', ienter v stk ea h <> Some (IHalted v' h').
Proof. intros. unfold ienter. destruct (prologue h v) as [[? ?]|]; discriminate. Qed.

Lemma il_force_not_halt : forall s v k v' h', il_force s v k <> Some (IHalted v' h').
Proof.
  intros. unfold il_force.
  destruct (il_read_through (il_rt_fuel (is_heap s)) (is_heap s) v); [|discriminate].
  destruct (deref (is_heap s) i) as [[| | |? [?|] ? ?| | |]|]; discriminate.
Qed.

Lemma grabrec_body_not_halt : forall r t k s v' h', ILSimRows.grabrec_body F r t k s <> Some (IHalted v' h').
Proof.
  intros r t k s v' h' H. unfold ILSimRows.grabrec_body in H.
  repeat match goal with
    | H : Some (IRunning _) = Some (IHalted _ _) |- _ => discriminate H
    | H : None = Some _ |- _ => discriminate H
    | H : context [match ?x with _ => _ end] |- _ => destruct x
    end.
Qed.

Lemma istep_halted_stop : forall code a fn rho stk ea h v h',
  istep_opt F c (mkistate code a fn rho stk ea h) = Some (IHalted v h') ->
  exists k, code = OPstop :: k /\ v = a /\ h' = h.
Proof.
  intros code a fn rho stk ea h v h' H.
  destruct code as [|op k]; [discriminate|].
  destruct op;
    try (rewrite ILSimRows.istep_grabrec in H;
         repeat match goal with
           | H : ILSimRows.grabrec_body _ _ _ _ _ = Some (IHalted _ _) |- _ => exfalso; eapply grabrec_body_not_halt; exact H
           | H : il_force _ _ _ = Some (IHalted _ _) |- _ => exfalso; eapply il_force_not_halt; exact H
           | H : None = Some _ |- _ => discriminate H
           | H : context [match ?x with _ => _ end] |- _ => destruct x
           | H : context [if ?x then _ else _] |- _ => destruct x
           end; fail);
    unfold istep_opt in H;
    cbv beta zeta iota delta [is_stack is_ea is_heap is_accu is_env is_fn is_code] in H;
    repeat match goal with
      | H : ienter _ _ _ _ = Some (IHalted _ _) |- _ => exfalso; eapply ienter_not_halt; exact H
      | H : il_force _ _ _ = Some (IHalted _ _) |- _ => exfalso; eapply il_force_not_halt; exact H
      | H : Some (IRunning _) = Some (IHalted _ _) |- _ => discriminate H
      | H : None = Some _ |- _ => discriminate H
      | H : context [match ?x with _ => _ end] |- _ => destruct x
      end.
  injection H; intros; subst. eauto.
Qed.

Theorem sim_halt : forall s T v h, inv F c glob s -> dstate rd glob F c s T ->
  istep_opt F c s = Some (IHalted v h) -> dval h v T.
Proof.
  intros [code a fn rho stk ea h0] T v h _ Hd Hs.
  destruct (istep_halted_stop _ _ _ _ _ _ _ _ _ Hs) as (k & -> & -> & ->).
  inversion Hd; subst; try ILStepLemmas.not_consumer; try ILStepLemmas.not_prologue.
  match goal with H : dk _ _ _ _ (OPstop :: _) _ _ _ _ _ _ |- _ => inversion H; subst end;
    try ILStepLemmas.kill_argtail. assumption.
Qed.

(** *** Runs *)

Lemma istep_running : forall s s', istep F c s = IRunning s' -> istep_opt F c s = Some (IRunning s').
Proof.
  intros s s' H. unfold istep in H. destruct (istep_opt F c s); [congruence|].
  destruct (is_code s); discriminate.
Qed.

Lemma istep_halted : forall s v h, istep F c s = IHalted v h -> istep_opt F c s = Some (IHalted v h).
Proof.
  intros s v h H. unfold istep in H. destruct (istep_opt F c s); [congruence|].
  destruct (is_code s); discriminate.
Qed.

Lemma reaches_trans : forall s1 s2 s3, reaches F c s1 s2 -> reaches F c s2 s3 -> reaches F c s1 s3.
Proof. induction 1; intros; auto. econstructor; eauto. Qed.

Lemma irunp_running : forall fuel s s', irunp F c fuel s = IRunning s' -> reaches F c s s'.
Proof.
  induction fuel as [f IH|f IH|]; intros s s' H; cbn in H.
  - destruct (istep F c s) as [s1| |] eqn:E1; try discriminate.
    apply istep_running in E1.
    destruct (irunp F c f s1) as [s2| |] eqn:E2; try discriminate.
    econstructor; [exact E1|]. eapply reaches_trans; [eapply IH; exact E2|eapply IH; exact H].
  - destruct (irunp F c f s) as [s1| |] eqn:E1; try discriminate.
    eapply reaches_trans; [eapply IH; exact E1|eapply IH; exact H].
  - apply istep_running in H. econstructor; [exact H|constructor].
Qed.

Lemma irunp_halts : forall fuel s v h, irunp F c fuel s = IHalted v h ->
  exists sf, reaches F c s sf /\ istep_opt F c sf = Some (IHalted v h).
Proof.
  induction fuel as [f IH|f IH|]; intros s v h H; cbn in H.
  - destruct (istep F c s) as [s1| |] eqn:E1; try discriminate.
    + apply istep_running in E1.
      destruct (irunp F c f s1) as [s2| |] eqn:E2; try discriminate.
      * destruct (IH _ _ _ H) as (sf & R & Hf). exists sf; split; [|exact Hf].
        econstructor; [exact E1|]. eapply reaches_trans; [eapply irunp_running; exact E2|exact R].
      * injection H; intros; subst. destruct (IH _ _ _ E2) as (sf & R & Hf).
        exists sf; split; [econstructor; [exact E1|exact R]|exact Hf].
    + injection H; intros; subst. exists s; split; [constructor|]. apply istep_halted; exact E1.
  - destruct (irunp F c f s) as [s1| |] eqn:E1; try discriminate.
    + destruct (IH _ _ _ H) as (sf & R & Hf). exists sf; split; [|exact Hf].
      eapply reaches_trans; [eapply irunp_running; exact E1|exact R].
    + injection H; intros; subst. eapply IH; exact E1.
  - exists s; split; [constructor|]. apply istep_halted; exact H.
Qed.

Lemma sim_reaches : forall s s', reaches F c s s' -> forall T, inv F c glob s -> dstate rd glob F c s T ->
  exists T', dstate rd glob F c s' T' /\ ired rd glob F T T' /\ inv F c glob s'.
Proof.
  induction 1 as [s|s s1 s2 Hst R IH]; intros T I Hd.
  - exists T; split; [exact Hd|split; [apply ired_refl|exact I]].
  - destruct (sim_step s T s1 I Hd Hst) as (T1 & Hd1 & R1).
    destruct (IH T1 (inv_step s s1 I Hst) Hd1) as (T2 & Hd2 & R2 & I2).
    exists T2; split; [exact Hd2|split; [eapply ired_trans; eauto|exact I2]].
Qed.

(** **Soundness at every [F]** ([il_run_sound F]): a run that stops returns
    a value decoding to an [ired F]-reduct of the program closed by its
    environment. *)
Theorem il_run_sound : forall t env h es fuel v h',
  init_ok F c glob t env h es ->
  il_run F c fuel (il_init t env h) = IStopped v h' ->
  exists T', ired rd glob F (dsubst es 0 t) T' /\ dval h' v T'.
Proof.
  intros t env h es fuel v h' Hok Hrun. unfold il_run in Hrun.
  destruct (irunp F c fuel (il_init t env h)) as [s'|v0 h0|e s'] eqn:E; try discriminate.
  injection Hrun; intros; subst.
  destruct (irunp_halts _ _ _ _ E) as (sf & R & Hf).
  assert (Hd0 : dstate rd glob F c (il_init t env h) (dsubst es 0 t)).
  { destruct Hok as (_ & _ & _ & Hes & Hc). eapply ds_eval; [exact Hes|apply (cwf_iclosed c); exact Hc|constructor]. }
  destruct (sim_reaches _ _ R _ (inv_init F c glob t env h es Hok) Hd0) as (T' & Hd' & HR & I').
  exists T'; split; [exact HR|eapply sim_halt; eauto].
Qed.

(** **Policy independence** (Lemma 7.2.B): two programs with the same
    [strip] (different laziness markers) compute reducts of the same term. *)
Theorem policy_independence : forall t1 t2 env h es fuel1 fuel2 v1 h1 v2 h2,
  strip t1 = strip t2 ->
  init_ok F c glob t1 env h es -> init_ok F c glob t2 env h es ->
  il_run F c fuel1 (il_init t1 env h) = IStopped v1 h1 ->
  il_run F c fuel2 (il_init t2 env h) = IStopped v2 h2 ->
  exists T1 T2, ired rd glob F (dsubst es 0 t1) T1 /\ ired rd glob F (dsubst es 0 t1) T2 /\
                dval h1 v1 T1 /\ dval h2 v2 T2.
Proof.
  intros t1 t2 env h es fuel1 fuel2 v1 h1 v2 h2 E Hok1 Hok2 R1 R2.
  destruct (il_run_sound t1 env h es fuel1 v1 h1 Hok1 R1) as (T1 & S1 & D1).
  destruct (il_run_sound t2 env h es fuel2 v2 h2 Hok2 R2) as (T2 & S2 & D2).
  assert (Ed : dsubst es 0 t1 = dsubst es 0 t2) by (unfold dsubst; rewrite E; reflexivity).
  exists T1, T2. rewrite <- Ed in S2. auto.
Qed.

End Sim.
