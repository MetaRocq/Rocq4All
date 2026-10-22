(** * ILLazyTermInst.v — [ILLazyTerm]'s halting theorems with their hypotheses discharged (R7c)

    [ILLazyTerm] is proved over an abstract order; here it is
    [ILLazyMono.tle], whose list lift [ILLazyMono.tles] is the bot-strict
    [Forall2] of [ILLazyTerm.tles] ([tles_iff]); the one-level inversion
    and introduction ([tle_inv], [tle_intro]) are [tle]'s clauses; the
    rest is [ILLazySound] (soundness, the table) and [ILLazyMono]
    (monotonicity, decodings along the order). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode ILLazyInv ILLazySound
  ILLazyMono ILLazyTermBase ILLazyTerm.
Import ListNotations.

Set Default Goal Selector "!".

(** ** 1. The order *)

Lemma tles_iff : forall l l', ILLazyMono.tles l l' <-> ILLazyTerm.tles ILLazyMono.tle l l'.
Proof.
  intros l l'. split.
  - induction 1; constructor; auto.
  - induction 1 as [|v v' l l' [H1 H2] _ IH]; constructor; auto.
Qed.

Lemma tle_inv_c : forall v v', ILLazyMono.tle v v' -> v <> Tbot -> tle1 ILLazyMono.tle v v'.
Proof.
  intros v v' H Hv. destruct H as [v|t rho rho' Hr|f f' args args' s Hf Ha|mfix rho rho' i Hr|og p e e' th th' He Hf
    |r np bt prho prho' fs fs' Hp Hf|na a a' b b' Ha Hb|a a' args args' Ha Hs]; cbn [tle1].
  - contradiction.
  - exists rho'. split; [reflexivity|apply tles_iff; exact Hr].
  - exists f', args'. split; [reflexivity|]. split; [exact Hf|apply tles_iff; exact Ha].
  - exists rho'. split; [reflexivity|apply tles_iff; exact Hr].
  - exists e', th'. split; [reflexivity|]. split; [apply tles_iff; exact He|right; exact Hf].
  - exists prho', fs'. split; [reflexivity|]. split; apply tles_iff; assumption.
  - exists a', b'. auto.
  - exists a', args'. split; [reflexivity|]. split; [|apply tles_iff; exact Hs].
    destruct Ha; cbn [tlea1]; eauto; try (eexists; split; [reflexivity|apply tles_iff; assumption]).
    eexists _, _. split; [reflexivity|]. split; [assumption|apply tles_iff; assumption].
Qed.

Lemma tle_intro_c : forall v v', v <> Tbot -> tle1 ILLazyMono.tle v v' -> ILLazyMono.tle v v'.
Proof.
  intros v v' Hv H. destruct v as [t rho|f args s|mfix rho i|[[og p] e] th|r np bt prho fs|na a b|a args|];
    cbn [tle1] in H.
  - destruct H as (rho' & -> & Hr). constructor. apply tles_iff. exact Hr.
  - destruct H as (f' & args' & -> & Hf & Ha). constructor; [exact Hf|apply tles_iff; exact Ha].
  - destruct H as (rho' & -> & Hr). constructor. apply tles_iff. exact Hr.
  - destruct H as (e' & th' & -> & He & Hf). apply tle_thunk_intro; [apply tles_iff; exact He|exact Hf].
  - destruct H as (prho' & fs' & -> & Hp & Hf). constructor; apply tles_iff; assumption.
  - destruct H as (a' & b' & -> & Ha & Hb). constructor; assumption.
  - destruct H as (a' & args' & -> & Ha & Hs). constructor; [|apply tles_iff; exact Hs].
    destruct a; cbn [tlea1] in Ha; repeat match goal with H : exists _, _ |- _ => destruct H end;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; subst; constructor; auto; apply tles_iff; auto.
  - contradiction.
Qed.

(** ** 2. The theorems, closed *)

Section Inst.
Variables (F : flags) (dA : gidx -> bool) (mr : mreadings) (gcode glob : gidx -> il) (ng : nat).
Hypothesis gcode_ok : forall g, f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true.
Hypothesis gbelow : glob_below F glob.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.

Lemma tlink_ok_c : forall k M,
  (forall g, gidx_to_nat g < k -> f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat k) 0 (gcode g) = true) ->
  gtab_ok F dA F mr glob (tlink F mr gcode k M).
Proof. intros k M H. apply tlink_ok; [intros g Hg; exact Hg|intros t u Hr; exact Hr|exact HdA|exact H]. Qed.

Lemma eval_mono_c : forall n n' G G' t env env' args args', n <= n' -> ILLazyTerm.gtle ILLazyMono.tle G G' ->
  ILLazyTerm.tles ILLazyMono.tle env env' -> ILLazyTerm.tles ILLazyMono.tle args args' ->
  ILLazyMono.tle (eval F mr n G t env args) (eval F mr n' G' t env' args').
Proof. intros. apply eval_mono; auto; apply tles_iff; assumption. Qed.

Lemma tlink_mono_c : forall k M M', M <= M' ->
  ILLazyTerm.gtle ILLazyMono.tle (tlink F mr gcode k M) (tlink F mr gcode k M').
Proof. intros. apply tlink_mono. assumption. Qed.

Theorem eval_halts_c : forall T, Acc (fun u v => cred (mr_rd mr) glob F v u) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr n (tlink F mr gcode k M) t [] <> Tbot /\
    hh (tlink F mr gcode k M) k (whnf F mr n (tlink F mr gcode k M) t []).
Proof.
  exact (eval_halts F dA mr gcode glob ng gcode_ok gbelow (eval_sound F dA F mr glob (fun t u Hr => Hr)) tlink_ok_c ILLazyMono.tle
           tle_inv_c tle_intro_c tle_tdec eval_mono_c tlink_mono_c).
Qed.

Theorem halts_env_c : forall T, Acc (fun u v => cred (mr_rd mr) glob F v u) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf F dA F mr glob) (E M) /\ envh (hh (tlink F mr gcode k M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M n, h <= M -> h <= n ->
      eval F mr n (tlink F mr gcode k M) t (E M) [] <> Tbot /\
      hh (tlink F mr gcode k M) k (eval F mr n (tlink F mr gcode k M) t (E M) []) /\
      force_val (eval F mr n (tlink F mr gcode k M) t (E M) []) <> Tbot /\
      hh (tlink F mr gcode k M) k (force_val (eval F mr n (tlink F mr gcode k M) t (E M) [])).
Proof.
  intros T HT k t E M0 es Hm. apply (halts_env F dA mr gcode glob ng gcode_ok gbelow (eval_sound F dA F mr glob (fun t u Hr => Hr)) tlink_ok_c
           ILLazyMono.tle tle_inv_c tle_intro_c tle_tdec eval_mono_c tlink_mono_c T HT k t E M0 es).
  intros. apply tles_iff. apply Hm; assumption.
Qed.

End Inst.
