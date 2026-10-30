(* Distributed under the terms of the MIT license. *)
(** * ILLazyGext.v — the evaluator does not see non-δ slots past the table (WP-U7f3h)

    An atom without slot that the machine does not unfold is a free
    variable: [eval] reads it as the neutral [Taccu (TAid g) nil]
    ([ILLazyMachine.eval]'s [Iatom] clause), exactly the slot the linker
    gives a non-δ atom inside the table ([tlink_slot]).  Hence a table
    extended by non-δ slots only ([gext]) is invisible to the evaluator:
    the eleven functions of the block, and their adequacy [ok_*]
    ([ILLazyOk]), are EQUAL at [G] and at [G'] ([gext_all], [ok_gext_all];
    one induction on the fuel; the suspensions a run issues capture the
    table, the equality goes under their [fun _ =>] since the captured
    call does not mention the binder).

    Instances: [tlink … ng M] and [tlink … k M] when [[ng, k)] is non-δ
    ([tlink_gext]), so [eval_gext], [whnf_gext], [ok_eval_gext]; and the
    domain theorems of [ILLazyTermOk] proved at a table of size [k] carry
    over to the prefix table [tlink … ng M] ([eval_domain_gext],
    [eval_env_domain_gext]: U7f3i runs them at [k := ngi + #|Γ|], where
    every atom of a driver value lies). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode ILLazyInv ILLazyOk ILLazyTree ILLazyTermBase.
From IL2 Require ILLazyMono ILLazyTerm ILLazyTermInst ILLazyTermOk.
From MetaRocq.Lazy Require Import PartialLazy PartialLazyFuel.
From MetaRocq.Lazy Require ValueCall.
Import ListNotations.

Set Default Goal Selector "!".

Import ValueCall (evcall, Eeval, ecall, Cev, eresult, ebot).

Local Arguments Thunk.force : simpl never.
Local Arguments Thunk.delay : simpl never.
(* one step at a time: a function of the block unfolds only at a successor fuel *)
Local Arguments eval _ _ _ _ !_ _ _ _ _.
Local Arguments evargs _ _ _ _ !_ _ _ _.
Local Arguments evfields _ _ _ _ !_ _ _ _ _ _.
Local Arguments mkthunk _ _ _ _ !_ _ _ _.
Local Arguments mkthunks _ _ _ _ !_ _ _ _.
Local Arguments bind_ctx _ _ _ _ !_ _ _ _ _ _.
Local Arguments apply _ _ _ _ !_ _ _ _.
Local Arguments grab _ _ _ _ !_ _ _ _ _ _ _.
Local Arguments bind_nest _ _ _ _ !_ _ _ _ _ _ _ _.
Local Arguments enter_fix _ _ _ _ !_ _ _ _ _ _ _ _.
Local Arguments grabrec _ _ _ _ !_ _ _ _ _ _.

Section Gext.
Variables (F : flags) (mr : mreadings).

(** [G'] extends [G] by non-δ slots holding their neutral. *)
Definition gext (G G' : gtab) : Prop :=
  forall g, gget G g = gget G' g \/
            (gget G g = None /\ f_delta F g = false /\ gget G' g = Some (Taccu (TAid g) nil)).

Definition X_eval n := forall G G' t env args, gext G G' -> eval F mr gr_none hk_none n G t env args = eval F mr gr_none hk_none n G' t env args.
Definition X_evargs n := forall G G' l env, gext G G' -> evargs F mr gr_none hk_none n G l env = evargs F mr gr_none hk_none n G' l env.
Definition X_evfields n := forall G G' t k env acc, gext G G' ->
  evfields F mr gr_none hk_none n G t k env acc = evfields F mr gr_none hk_none n G' t k env acc.
Definition X_mkthunk n := forall G G' p e, gext G G' -> mkthunk F mr gr_none hk_none n G p e = mkthunk F mr gr_none hk_none n G' p e.
Definition X_mkthunks n := forall G G' ps e, gext G G' -> mkthunks F mr gr_none hk_none n G ps e = mkthunks F mr gr_none hk_none n G' ps e.
Definition X_bind_ctx n := forall G G' mask parv cx rf, gext G G' ->
  bind_ctx F mr gr_none hk_none n G mask parv cx rf = bind_ctx F mr gr_none hk_none n G' mask parv cx rf.
Definition X_apply n := forall G G' v args, gext G G' -> apply F mr gr_none hk_none n G v args = apply F mr gr_none hk_none n G' v args.
Definition X_grab n := forall G G' fn t rho all skip, gext G G' ->
  grab F mr gr_none hk_none n G fn t rho all skip = grab F mr gr_none hk_none n G' fn t rho all skip.
Definition X_bind_nest n := forall G G' fn t env rest all skip, gext G G' ->
  bind_nest F mr gr_none hk_none n G fn t env rest all skip = bind_nest F mr gr_none hk_none n G' fn t env rest all skip.
Definition X_enter_fix n := forall G G' fn mfix rho i all skip, gext G G' ->
  enter_fix F mr gr_none hk_none n G fn mfix rho i all skip = enter_fix F mr gr_none hk_none n G' fn mfix rho i all skip.
Definition X_grabrec n := forall G G' fn d rho all, gext G G' ->
  grabrec F mr gr_none hk_none n G fn d rho all = grabrec F mr gr_none hk_none n G' fn d rho all.

Definition X_all n := X_eval n /\ X_evargs n /\ X_evfields n /\ X_mkthunk n /\ X_mkthunks n /\
  X_bind_ctx n /\ X_apply n /\ X_grab n /\ X_bind_nest n /\ X_enter_fix n /\ X_grabrec n.

(** Destruct a stuck scrutinee that does not mention the smaller table
    (those are first rewritten to the bigger one). *)
Local Ltac stuck G :=
  match goal with
  | |- context [match ?x with _ => _ end] =>
      lazymatch x with context [G] => fail | _ => destruct x end
  end.

(** The atom clause: the slot, or the neutral the extension holds. *)
Local Ltac atom Hg G :=
  match goal with
  | |- context [gget G ?g] =>
      let E := fresh "E" in let E1 := fresh "E" in let E2 := fresh "E" in let Ed := fresh "Ed" in
      destruct (Hg g) as [E|(E1 & Ed & E2)]; [rewrite E | rewrite E1, E2, Ed]
  end.


Lemma X_zero : X_all 0.
Proof.
  repeat split; red; intros; machine_step;
    first [ reflexivity | match goal with
                          | |- context [match ?x with _ => _ end] => destruct x; reflexivity
                          end ].
Qed.

Lemma X_step : forall n, X_all n -> X_all (S n).
Proof.
  intros n (IHe & IHa & IHf & IHt & IHts & IHb & IHap & IHg & IHbn & IHef & IHgr).
  repeat split; intros G G'; intros * Hg;
    pose proof (fun t env args => IHe G G' t env args Hg) as Ee;
    pose proof (fun l env => IHa G G' l env Hg) as Ea;
    pose proof (fun t k env acc => IHf G G' t k env acc Hg) as Ef;
    pose proof (fun p e => IHt G G' p e Hg) as Et;
    pose proof (fun ps e => IHts G G' ps e Hg) as Ets;
    pose proof (fun mask parv cx rf => IHb G G' mask parv cx rf Hg) as Eb;
    pose proof (fun v args => IHap G G' v args Hg) as Eap;
    pose proof (fun fn t rho all skip => IHg G G' fn t rho all skip Hg) as Eg;
    pose proof (fun fn t env rest all skip => IHbn G G' fn t env rest all skip Hg) as Ebn;
    pose proof (fun fn mfix rho i all skip => IHef G G' fn mfix rho i all skip Hg) as Eef;
    pose proof (fun fn d rho all => IHgr G G' fn d rho all Hg) as Egr;
    machine_step;
    (* the atom clause: the slot, or the neutral the extension holds *)
    repeat first [ reflexivity
                 | progress rewrite ?Ee, ?Ea, ?Ef, ?Et, ?Ets, ?Eb, ?Eap, ?Eg, ?Ebn, ?Eef, ?Egr
                 | progress cbn beta match zeta
                 | progress machine_step
                 | atom Hg G
                 | stuck G ].
Qed.

Theorem gext_all : forall n, X_all n.
Proof. induction n as [|n IH]; [exact X_zero|exact (X_step n IH)]. Qed.

Theorem eval_gext_tab : forall n G G' t env args, gext G G' -> eval F mr gr_none hk_none n G t env args = eval F mr gr_none hk_none n G' t env args.
Proof. intros n. exact (proj1 (gext_all n)). Qed.

Theorem apply_gext_tab : forall n G G' v args, gext G G' -> apply F mr gr_none hk_none n G v args = apply F mr gr_none hk_none n G' v args.
Proof. intros n. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (gext_all n)))))))). Qed.

(** ** The adequacy *)

Definition O_all n :=
  (forall G G' t env args, gext G G' -> ok_eval F mr gr_none hk_none hok_none n G t env args = ok_eval F mr gr_none hk_none hok_none n G' t env args) /\
  (forall G G' l env, gext G G' -> ok_evargs F mr gr_none hk_none hok_none n G l env = ok_evargs F mr gr_none hk_none hok_none n G' l env) /\
  (forall G G' t k env acc, gext G G' -> ok_evfields F mr gr_none hk_none hok_none n G t k env acc = ok_evfields F mr gr_none hk_none hok_none n G' t k env acc) /\
  (forall G G' p e, gext G G' -> ok_mkthunk F mr gr_none hk_none hok_none n G p e = ok_mkthunk F mr gr_none hk_none hok_none n G' p e) /\
  (forall G G' ps e, gext G G' -> ok_mkthunks F mr gr_none hk_none hok_none n G ps e = ok_mkthunks F mr gr_none hk_none hok_none n G' ps e) /\
  (forall G G' mask parv cx rf, gext G G' -> ok_bind_ctx F mr gr_none hk_none hok_none n G mask parv cx rf = ok_bind_ctx F mr gr_none hk_none hok_none n G' mask parv cx rf) /\
  (forall G G' v args, gext G G' -> ok_apply F mr gr_none hk_none hok_none n G v args = ok_apply F mr gr_none hk_none hok_none n G' v args) /\
  (forall G G' fn t rho all skip, gext G G' -> ok_grab F mr gr_none hk_none hok_none n G fn t rho all skip = ok_grab F mr gr_none hk_none hok_none n G' fn t rho all skip) /\
  (forall G G' fn t env rest all skip, gext G G' ->
     ok_bind_nest F mr gr_none hk_none hok_none n G fn t env rest all skip = ok_bind_nest F mr gr_none hk_none hok_none n G' fn t env rest all skip) /\
  (forall G G' fn mfix rho i all skip, gext G G' ->
     ok_enter_fix F mr gr_none hk_none hok_none n G fn mfix rho i all skip = ok_enter_fix F mr gr_none hk_none hok_none n G' fn mfix rho i all skip) /\
  (forall G G' fn d rho all, gext G G' -> ok_grabrec F mr gr_none hk_none hok_none n G fn d rho all = ok_grabrec F mr gr_none hk_none hok_none n G' fn d rho all).

Lemma O_zero : O_all 0.
Proof.
  repeat split; intros; cbn;
    first [ reflexivity | match goal with
                          | |- context [match ?x with _ => _ end] => destruct x; reflexivity
                          end ].
Qed.

Lemma O_step : forall n, O_all n -> O_all (S n).
Proof.
  intros n (IHe & IHa & IHf & IHt & IHts & IHb & IHap & IHg & IHbn & IHef & IHgr).
  destruct (gext_all n) as (Xe & Xa & Xf & Xt & Xts & Xb & Xap & Xg & Xbn & Xef & Xgr).
  repeat split; intros G G'; intros * Hg;
    pose proof (fun t env args => IHe G G' t env args Hg) as Ee;
    pose proof (fun l env => IHa G G' l env Hg) as Ea;
    pose proof (fun t k env acc => IHf G G' t k env acc Hg) as Ef;
    pose proof (fun p e => IHt G G' p e Hg) as Et;
    pose proof (fun ps e => IHts G G' ps e Hg) as Ets;
    pose proof (fun mask parv cx rf => IHb G G' mask parv cx rf Hg) as Eb;
    pose proof (fun v args => IHap G G' v args Hg) as Eap;
    pose proof (fun fn t rho all skip => IHg G G' fn t rho all skip Hg) as Eg;
    pose proof (fun fn t env rest all skip => IHbn G G' fn t env rest all skip Hg) as Ebn;
    pose proof (fun fn mfix rho i all skip => IHef G G' fn mfix rho i all skip Hg) as Eef;
    pose proof (fun fn d rho all => IHgr G G' fn d rho all Hg) as Egr;
    pose proof (fun t env args => Xe G G' t env args Hg) as Ze;
    pose proof (fun l env => Xa G G' l env Hg) as Za;
    pose proof (fun t k env acc => Xf G G' t k env acc Hg) as Zf;
    pose proof (fun p e => Xt G G' p e Hg) as Zt;
    pose proof (fun ps e => Xts G G' ps e Hg) as Zts;
    pose proof (fun mask parv cx rf => Xb G G' mask parv cx rf Hg) as Zb;
    pose proof (fun v args => Xap G G' v args Hg) as Zap;
    pose proof (fun fn t rho all skip => Xg G G' fn t rho all skip Hg) as Zg;
    pose proof (fun fn t env rest all skip => Xbn G G' fn t env rest all skip Hg) as Zbn;
    pose proof (fun fn mfix rho i all skip => Xef G G' fn mfix rho i all skip Hg) as Zef;
    pose proof (fun fn d rho all => Xgr G G' fn d rho all Hg) as Zgr;
    simpl;
    repeat first [ reflexivity
                 | progress rewrite ?Ee, ?Ea, ?Ef, ?Et, ?Ets, ?Eb, ?Eap, ?Eg, ?Ebn, ?Eef, ?Egr,
                                    ?Ze, ?Za, ?Zf, ?Zt, ?Zts, ?Zb, ?Zap, ?Zg, ?Zbn, ?Zef, ?Zgr
                 | progress cbn beta match zeta
                 | atom Hg G
                 | stuck G ].
Qed.

Theorem ok_gext_all : forall n, O_all n.
Proof. induction n as [|n IH]; [exact O_zero|exact (O_step n IH)]. Qed.

Theorem ok_eval_gext_tab : forall n G G' t env args, gext G G' ->
  ok_eval F mr gr_none hk_none hok_none n G t env args = ok_eval F mr gr_none hk_none hok_none n G' t env args.
Proof. intros n. exact (proj1 (ok_gext_all n)). Qed.

Theorem ok_apply_gext_tab : forall n G G' v args, gext G G' ->
  ok_apply F mr gr_none hk_none hok_none n G v args = ok_apply F mr gr_none hk_none hok_none n G' v args.
Proof. intros n. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ok_gext_all n)))))))). Qed.

(** ** The linked tables *)

Variable gcode : gidx -> il.

Lemma tlink_gext : forall ng k M, ng <= k -> (forall g, ng <= gidx_to_nat g < k -> f_delta F g = false) ->
  gext (tlink F mr gr_none hk_none gcode ng M) (tlink F mr gr_none hk_none gcode k M).
Proof.
  intros ng k M Hk Hd g. rewrite !gget_tlink.
  destruct (Nat.ltb_spec (gidx_to_nat g) ng), (Nat.ltb_spec (gidx_to_nat g) k); try (left; reflexivity); try lia.
  right. assert (Ed : f_delta F g = false) by (apply Hd; lia).
  split; [reflexivity|]. split; [exact Ed|]. unfold tlink_slot. rewrite Ed. reflexivity.
Qed.

(** §2.8 (1): the evaluator at the table of size [ng] is the evaluator at
    any larger table whose extra atoms are non-δ. *)
Theorem eval_gext : forall ng k M n t env args, ng <= k -> (forall g, ng <= gidx_to_nat g < k -> f_delta F g = false) ->
  eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode ng M) t env args = eval F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t env args.
Proof. intros. apply eval_gext_tab, tlink_gext; assumption. Qed.

Corollary whnf_gext : forall ng k M n t env, ng <= k -> (forall g, ng <= gidx_to_nat g < k -> f_delta F g = false) ->
  whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode ng M) t env = whnf F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) t env.
Proof. intros. unfold whnf. f_equal. apply eval_gext; assumption. Qed.

Corollary apply_gext : forall ng k M n v args, ng <= k -> (forall g, ng <= gidx_to_nat g < k -> f_delta F g = false) ->
  apply F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode ng M) v args = apply F mr gr_none hk_none n (tlink F mr gr_none hk_none gcode k M) v args.
Proof. intros. apply apply_gext_tab, tlink_gext; assumption. Qed.

Corollary ok_eval_gext : forall ng k M n t env args, ng <= k -> (forall g, ng <= gidx_to_nat g < k -> f_delta F g = false) ->
  ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode ng M) t env args = ok_eval F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) t env args.
Proof. intros. apply ok_eval_gext_tab, tlink_gext; assumption. Qed.

Corollary ok_apply_gext : forall ng k M n v args, ng <= k -> (forall g, ng <= gidx_to_nat g < k -> f_delta F g = false) ->
  ok_apply F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode ng M) v args = ok_apply F mr gr_none hk_none hok_none n (tlink F mr gr_none hk_none gcode k M) v args.
Proof. intros. apply ok_apply_gext_tab, tlink_gext; assumption. Qed.

End Gext.

(** ** The domain theorems at a prefix table *)

Section DomainGext.
Variable f : forall c : ecall, lorec ecall eresult (eresult c).
Hypothesis hf : ev_agrees f.
Variables (F : flags) (dA : gidx -> bool) (mr : mreadings) (gcode glob : gidx -> il) (ng : nat).
Hypothesis gcode_ok : forall g, f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true.
Hypothesis gbelow : glob_below F glob.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.

(** [ILLazyTermOk.eval_domain] with the table of size [k] seen through
    the prefix [nt] (the atoms in [[nt, k)] non-δ). *)
Theorem eval_domain_gext : forall T, Acc (fun u v => cred (mr_rd mr) glob F v u) T ->
  forall nt k t, nt <= k -> (forall g, nt <= gidx_to_nat g < k -> f_delta F g = false) ->
  dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode nt M) t [] [])).
Proof.
  intros T HT nt k t Hk Hd Ed Hcl Hfx Hac.
  destruct (ILLazyTermInst.eval_halts_ok_c F dA mr gcode glob ng gcode_ok gbelow HdA T HT k t Ed Hcl Hfx Hac) as [h Hh].
  exists h. intros M HM. apply (ILLazyTermOk.ok_ev_domain f hf F mr M). cbn [ILLazyTermOk.ok_fuelled].
  rewrite (ok_eval_gext F mr gcode nt k M M t [] [] Hk Hd). exact (proj2 (proj2 (Hh M M HM HM))).
Qed.

Theorem eval_domain_gext_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob F) T ->
  forall nt k t, nt <= k -> (forall g, nt <= gidx_to_nat g < k -> f_delta F g = false) ->
  dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode nt M) t [] [])).
Proof.
  intros T HT nt k t Hk Hd Ed Hcl Hfx Hac.
  destruct (ILLazyTermInst.eval_halts_ok_c_h F dA mr gcode glob ng gcode_ok gbelow HdA T HT k t Ed Hcl Hfx Hac) as [h Hh].
  exists h. intros M HM. apply (ILLazyTermOk.ok_ev_domain f hf F mr M). cbn [ILLazyTermOk.ok_fuelled].
  rewrite (ok_eval_gext F mr gcode nt k M M t [] [] Hk Hd). exact (proj2 (proj2 (Hh M M HM HM))).
Qed.

(** [ILLazyTermOk.eval_env_domain] likewise: the hypotheses at the table
    of size [k], the domain at the prefix [nt]. *)
Theorem eval_env_domain_gext : forall T, Acc (fun u v => cred (mr_rd mr) glob F v u) T ->
  forall nt k t (E : nat -> list tvalue) M0 es, nt <= k -> (forall g, nt <= gidx_to_nat g < k -> f_delta F g = false) ->
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf F dA F mr glob) (E M) /\
                          ILLazyTerm.envh (ILLazyTerm.hh (tlink F mr gr_none hk_none gcode k M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode nt M) t (E M) [])).
Proof.
  intros T HT nt k t E M0 es Hk Hd Hm Ho Hdec ET Hcl Hfx Hac.
  destruct (ILLazyTermInst.halts_env_ok_c F dA mr gcode glob ng gcode_ok gbelow HdA T HT k t E M0 es Hm Ho Hdec ET Hcl Hfx Hac)
    as [h Hh].
  exists h. intros M HM. apply (ILLazyTermOk.ok_ev_domain f hf F mr M). cbn [ILLazyTermOk.ok_fuelled].
  rewrite (ok_eval_gext F mr gcode nt k M M t (E M) [] Hk Hd). exact (proj2 (proj2 (proj2 (proj2 (Hh M M HM HM))))).
Qed.

Theorem eval_env_domain_gext_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob F) T ->
  forall nt k t (E : nat -> list tvalue) M0 es, nt <= k -> (forall g, nt <= gidx_to_nat g < k -> f_delta F g = false) ->
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf_nb F dA F mr glob) (E M) /\
                          ILLazyTerm.envh (ILLazyTerm.hh (tlink F mr gr_none hk_none gcode k M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode nt M) t (E M) [])).
Proof.
  intros T HT nt k t E M0 es Hk Hd Hm Ho Hdec ET Hcl Hfx Hac.
  destruct (ILLazyTermInst.halts_env_ok_c_h F dA mr gcode glob ng gcode_ok gbelow HdA T HT k t E M0 es Hm Ho Hdec ET Hcl Hfx Hac)
    as [h Hh].
  exists h. intros M HM. apply (ILLazyTermOk.ok_ev_domain f hf F mr M). cbn [ILLazyTermOk.ok_fuelled].
  rewrite (ok_eval_gext F mr gcode nt k M M t (E M) [] Hk Hd). exact (proj2 (proj2 (proj2 (proj2 (Hh M M HM HM))))).
Qed.

End DomainGext.

(** §2.9 (G-mix): [ILLazyTermOk.eval_env_domain_mix] and
    [ILLazyTermOk.apply_domain_mix] at a prefix table: the hypotheses at
    the table of size [k] (and the thunk table [Gt]), the domain at the
    prefix [nt] (U7f3i′: [nt := lp_ng], the size of [pp_G P]). *)
Section DomainMixGext.
Variable f : forall c : ecall, lorec ecall eresult (eresult c).
Hypothesis hf : ev_agrees f.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (gcode glob : gidx -> il) (ng : nat).
Variable Gt : nat -> gtab.
Hypothesis gcode_ok : forall g, f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true.
Hypothesis gbelow : glob_below F glob.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.
Hypothesis HFt_d : forall g, f_delta F g = true -> f_delta Ft g = true.
Hypothesis HFt_c : forall t u, cred (mr_rd mr) glob F t u -> cred (mr_rd mr) glob Ft t u.
(** W3-HALT H1: the [_h] theorems' form of [HFt_c]. *)
Hypothesis HFt_n : forall t u, cred_nb (mr_rd mr) glob F t u -> cred_nb (mr_rd mr) glob Ft t u.
Hypothesis Gt_slots : exists h0, forall M, h0 <= M -> forall g og p e th, gget (Gt M) g = Some (Tthunk (og, p, e) th) ->
  Thunk.force th <> Tbot /\ forall k, gidx_to_nat g < k -> ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (Thunk.force th).

Theorem eval_env_domain_mix_gext : forall T, Acc (fun u v => cred (mr_rd mr) glob Ft v u) T ->
  forall nt k t (E : nat -> list tvalue) M0 es, nt <= k -> (forall g, nt <= gidx_to_nat g < k -> f_delta F g = false) ->
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf F dA Ft mr glob) (E M) /\
                          ILLazyTerm.envh (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode nt M) t (E M) [])).
Proof.
  intros T HT nt k t E M0 es Hk Hd Hm Ho Hdec ET Hcl Hfx Hac.
  destruct (ILLazyTermInst.halts_env_ok_mix F dA Ft mr gcode glob ng Gt gcode_ok gbelow HdA HFt_d HFt_c Gt_slots
              T HT k t E M0 es Hm Ho Hdec ET Hcl Hfx Hac) as [h Hh].
  exists h. intros M HM. apply (ILLazyTermOk.ok_ev_domain f hf F mr M). cbn [ILLazyTermOk.ok_fuelled].
  rewrite (ok_eval_gext F mr gcode nt k M M t (E M) [] Hk Hd). exact (proj2 (proj2 (proj2 (proj2 (Hh M M HM HM))))).
Qed.

Theorem eval_env_domain_mix_gext_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob Ft) T ->
  forall nt k t (E : nat -> list tvalue) M0 es, nt <= k -> (forall g, nt <= gidx_to_nat g < k -> f_delta F g = false) ->
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf_nb F dA Ft mr glob) (E M) /\
                          ILLazyTerm.envh (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode nt M) t (E M) [])).
Proof.
  intros T HT nt k t E M0 es Hk Hd Hm Ho Hdec ET Hcl Hfx Hac.
  destruct (ILLazyTermInst.halts_env_ok_mix_h F dA Ft mr gcode glob ng Gt gcode_ok gbelow HdA HFt_d HFt_n Gt_slots
              T HT k t E M0 es Hm Ho Hdec ET Hcl Hfx Hac) as [h Hh].
  exists h. intros M HM. apply (ILLazyTermOk.ok_ev_domain f hf F mr M). cbn [ILLazyTermOk.ok_fuelled].
  rewrite (ok_eval_gext F mr gcode nt k M M t (E M) [] Hk Hd). exact (proj2 (proj2 (proj2 (proj2 (Hh M M HM HM))))).
Qed.

Theorem apply_domain_mix_gext : forall T, Acc (fun u v => cred (mr_rd mr) glob Ft v u) T ->
  forall nt k (V : nat -> tvalue) (A : nat -> list tvalue) M0 u as_, nt <= k ->
    (forall g, nt <= gidx_to_nat g < k -> f_delta F g = false) ->
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tle (V M) (V M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> twf F dA Ft mr glob (V M) /\ ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (V M) /\
                          Forall (twf F dA Ft mr glob) (A M) /\ Forall (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdec (V M0) u -> tdecs (A M0) as_ -> mkIApps u as_ = T ->
    exists h, forall M, h <= M -> domain f (Cev F mr (ValueCall.Eapply (tlink F mr gr_none hk_none gcode nt M) (V M) (A M))).
Proof.
  intros T HT nt k V A M0 u as_ Hk Hd Hm Ho HdV HdA' ET.
  destruct (ILLazyTermInst.halts_apply_ok_mix F dA Ft mr gcode glob ng Gt gcode_ok gbelow HdA HFt_d HFt_c Gt_slots
              T HT k V A M0 u as_ Hm Ho HdV HdA' ET) as [h Hh].
  exists h. intros M HM. apply (ILLazyTermOk.ok_ev_domain f hf F mr M). cbn [ILLazyTermOk.ok_fuelled].
  rewrite (ok_apply_gext F mr gcode nt k M M (V M) (A M) Hk Hd). exact (proj2 (proj2 (Hh M M HM HM))).
Qed.

Theorem apply_domain_mix_gext_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob Ft) T ->
  forall nt k (V : nat -> tvalue) (A : nat -> list tvalue) M0 u as_, nt <= k ->
    (forall g, nt <= gidx_to_nat g < k -> f_delta F g = false) ->
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tle (V M) (V M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> twf_nb F dA Ft mr glob (V M) /\ ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (V M) /\
                          Forall (twf_nb F dA Ft mr glob) (A M) /\ Forall (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdec (V M0) u -> tdecs (A M0) as_ -> mkIApps u as_ = T ->
    exists h, forall M, h <= M -> domain f (Cev F mr (ValueCall.Eapply (tlink F mr gr_none hk_none gcode nt M) (V M) (A M))).
Proof.
  intros T HT nt k V A M0 u as_ Hk Hd Hm Ho HdV HdA' ET.
  destruct (ILLazyTermInst.halts_apply_ok_mix_h F dA Ft mr gcode glob ng Gt gcode_ok gbelow HdA HFt_d HFt_n Gt_slots
              T HT k V A M0 u as_ Hm Ho HdV HdA' ET) as [h Hh].
  exists h. intros M HM. apply (ILLazyTermOk.ok_ev_domain f hf F mr M). cbn [ILLazyTermOk.ok_fuelled].
  rewrite (ok_apply_gext F mr gcode nt k M M (V M) (A M) Hk Hd). exact (proj2 (proj2 (Hh M M HM HM))).
Qed.

(** U7x: [eval_env_domain_mix_gext] with an argument family
    ([ILLazyTermInst.halts_eval_args_ok_mix]). *)
Theorem eval_args_domain_mix_gext : forall T, Acc (fun u v => cred (mr_rd mr) glob Ft v u) T ->
  forall nt k t (E A : nat -> list tvalue) M0 es as_, nt <= k -> (forall g, nt <= gidx_to_nat g < k -> f_delta F g = false) ->
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> Forall (twf F dA Ft mr glob) (E M) /\
                          ILLazyTerm.envh (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M) /\
                          Forall (twf F dA Ft mr glob) (A M) /\ Forall (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdecs (E M0) es -> tdecs (A M0) as_ -> mkIApps (dsubst es 0 t) as_ = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode nt M) t (E M) (A M))).
Proof.
  intros T HT nt k t E A M0 es as_ Hk Hd Hm Ho HdE HdA' ET Hcl Hfx Hac.
  destruct (ILLazyTermInst.halts_eval_args_ok_mix F dA Ft mr gcode glob ng Gt gcode_ok gbelow HdA HFt_d HFt_c Gt_slots
              T HT k t E A M0 es as_ Hm Ho HdE HdA' ET Hcl Hfx Hac) as [h Hh].
  exists h. intros M HM. apply (ILLazyTermOk.ok_ev_domain f hf F mr M). cbn [ILLazyTermOk.ok_fuelled].
  rewrite (ok_eval_gext F mr gcode nt k M M t (E M) (A M) Hk Hd). exact (proj2 (proj2 (proj2 (proj2 (Hh M M HM HM))))).
Qed.

Theorem eval_args_domain_mix_gext_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob Ft) T ->
  forall nt k t (E A : nat -> list tvalue) M0 es as_, nt <= k -> (forall g, nt <= gidx_to_nat g < k -> f_delta F g = false) ->
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> Forall (twf_nb F dA Ft mr glob) (E M) /\
                          ILLazyTerm.envh (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M) /\
                          Forall (twf_nb F dA Ft mr glob) (A M) /\ Forall (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdecs (E M0) es -> tdecs (A M0) as_ -> mkIApps (dsubst es 0 t) as_ = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode nt M) t (E M) (A M))).
Proof.
  intros T HT nt k t E A M0 es as_ Hk Hd Hm Ho HdE HdA' ET Hcl Hfx Hac.
  destruct (ILLazyTermInst.halts_eval_args_ok_mix_h F dA Ft mr gcode glob ng Gt gcode_ok gbelow HdA HFt_d HFt_n Gt_slots
              T HT k t E A M0 es as_ Hm Ho HdE HdA' ET Hcl Hfx Hac) as [h Hh].
  exists h. intros M HM. apply (ILLazyTermOk.ok_ev_domain f hf F mr M). cbn [ILLazyTermOk.ok_fuelled].
  rewrite (ok_eval_gext F mr gcode nt k M M t (E M) (A M) Hk Hd). exact (proj2 (proj2 (proj2 (proj2 (Hh M M HM HM))))).
Qed.

End DomainMixGext.
