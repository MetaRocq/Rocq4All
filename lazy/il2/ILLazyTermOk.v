(* Distributed under the terms of the MIT license. *)
(** * ILLazyTermOk.v — the fuel-free evaluator is defined on strongly normalising configurations (WP-U7f2)

    - [ok_depth_ev]: for any body [f] whose [Cev] clauses are
      [ILLazyTree.ev_body] ([ev_agrees f]), [PartialLazyFuel]'s [ok] on an
      evaluator call is [ILLazyOk]'s fuelled [ok_*] (every issued
      suspension counts), at every depth and for every interpretation of
      the [LTop] calls (the evaluator makes none).
    - [ok_ev_domain]: an adequate fuelled run gives the call's [domain]
      ((D1), [PartialLazyFuel.ok_domain]).
    - [eval_domain], [eval_env_domain]: the evaluator call on a
      configuration whose decoding is strongly normalising for [cred]
      (what [LazyReflect.sn_cred_code] gives from [EngineSpec.SN Σ] on a
      typed term), over the linked table [tlink F mr gcode k M] at any
      large enough load fuel [M], is in the domain of every body agreeing
      with [ev_body] — every sub-call, suspended ones included,
      terminates ([ILLazyTerm.halts_env_ok]: the halting induction
      carries the run's adequacy; the branch let-ins it cannot reach are
      not suspended, WP-U7f2b).
    - ARCH-A (packet M merged the former [ILKTermOk] copy): the bridge for
      the machine with readings and hook data, [kok_depth_ev]: [ok] on a
      call [Ckev F mr gr kd c] is the fuelled [ok_*] at the hooks [hk_of f
      top kd] and the hooks' adequacy [hok_of topok top kd] — the depth
      interpretation and the [ok] of the hook calls [Ckhook kd q] at the
      same depth; [kok_ev_domain] (D1).  The statements above are its
      instance at [gr_none] and no hook data ([Cev]). *)

From Stdlib Require Import List.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine ILLazyDecode ILLazyInv ILLazyOk ILLazyTree.
From IL2 Require ILLazyMono ILLazyTerm ILLazyTermInst.
From MetaRocq.Lazy Require Import PartialLazy PartialLazyFuel.
From MetaRocq.Lazy Require ValueCall.
Import ListNotations.

Set Default Goal Selector "!".

Import ValueCall (evcall, Eeval, Eevargs, Eevfields, Emkthunk, Emkthunks, Ebind_ctx, Eapply, Egrab,
  Ebind_nest, Eenter_fix, Egrabrec, Egeval, evresult, ecall, Cev, Ckev, Ckhook, hkdesc, HKguard, HKwhnf, eresult, ebot, evbot).

(** ** 1. The bridge for the machine with readings and hook data (ARCH-A) *)

Definition kok_fuelled (F : flags) (mr : mreadings) (gr : grules) (hk : hooks) (hok : hooks_ok) (n : nat) (c : evcall) : Prop :=
  match c with
  | Eeval G t env args => ok_eval F mr gr hk hok n G t env args
  | Eevargs G l env => ok_evargs F mr gr hk hok n G l env
  | Eevfields G t k env acc => ok_evfields F mr gr hk hok n G t k env acc
  | Emkthunk G p e => ok_mkthunk F mr gr hk hok n G p e
  | Emkthunks G ps e => ok_mkthunks F mr gr hk hok n G ps e
  | Ebind_ctx G mask parv cx rf => ok_bind_ctx F mr gr hk hok n G mask parv cx rf
  | Eapply G v args => ok_apply F mr gr hk hok n G v args
  | Egrab G fn t rho all skip => ok_grab F mr gr hk hok n G fn t rho all skip
  | Ebind_nest G fn t env rest all skip => ok_bind_nest F mr gr hk hok n G fn t env rest all skip
  | Eenter_fix G fn mfix rho i all skip => ok_enter_fix F mr gr hk hok n G fn mfix rho i all skip
  | Egrabrec G fn d rho all => ok_grabrec F mr gr hk hok n G fn d rho all
  | Egeval G gcode g => ok_eval F mr gr hk hok (pred n) G (gcode g) nil nil
  end.

Section Bridge.
Variable f : forall c : ecall, lorec ecall eresult (eresult c).
Hypothesis hf : kev_agrees f.

(** The hook calls' adequacy at each depth. *)
Definition hok_of (topok : ecall -> Prop) (top : forall x, eresult x) (kd : option hkdesc) : hooks_ok :=
  {| hok_guard := fun n G ci pars pr sc brs env => ok_depth f ebot topok top n (Ckhook kd (HKguard G ci pars pr sc brs env));
     hok_whnf  := fun n G v => ok_depth f ebot topok top n (Ckhook kd (HKwhnf G v)) |}.

Local Ltac stuck :=
  match goal with
  | |- context [match ?x with _ => _ end] => destruct x
  end.

(** Packet M: the agreement at one instance is enough. *)
Theorem kok_depth_ev_at F mr gr kd (hfa : forall c, f (Ckev F mr gr kd c) = kev_body F mr gr kd c) topok top n c :
  ok_depth f ebot topok top n (Ckev F mr gr kd c) <->
  kok_fuelled F mr gr (hk_of f top kd) (hok_of topok top kd) n c.
Proof.
  revert c. induction n as [|n IH]; intros c.
  - destruct c; cbn; tauto.
  - cbn [ok_depth]. rewrite hfa.
    destruct c as [G t env args|G l env|G t k env acc|G p e|G ps e|G mask parv cx rf|G v args
                  |G fn t rho all skip|G fn t env rest all skip|G fn mfix rho i all skip|G fn d rho all|G gcode g];
      [destruct t| | | | | | | | | | |];
      simpl;
      repeat first [ progress (rewrite ?(kev_depth_eq_at f F mr gr kd hfa); run_fold) | progress simpl
                   | progress unfold kev_case_tail | stuck ];
      rewrite ?IH; cbn [kok_fuelled]; tauto.
Qed.

Theorem kok_depth_ev F mr gr kd topok top n c :
  ok_depth f ebot topok top n (Ckev F mr gr kd c) <->
  kok_fuelled F mr gr (hk_of f top kd) (hok_of topok top kd) n c.
Proof. apply kok_depth_ev_at. intros c'. apply hf. Qed.

Corollary kok_ev_domain F mr gr kd n c :
  kok_fuelled F mr gr (hk_of f (f_top f ebot 0 0) kd) (hok_of (ok_top f ebot 0 0) (f_top f ebot 0 0) kd) n c ->
  domain f (Ckev F mr gr kd c).
Proof. intros H. apply (ok_domain f ebot 0 n). unfold ok. apply kok_depth_ev. exact H. Qed.

End Bridge.

(** ** 2. Without readings (packet M): the engines' instance [Cev] *)

(** The fuelled adequacy, indexed by the call. *)
Abbreviation ok_fuelled F mr := (kok_fuelled F mr gr_none hk_none hok_none).

Lemma kok_fuelled_none_hk F mr hk hk' hok hok' n c :
  kok_fuelled F mr gr_none hk hok n c = kok_fuelled F mr gr_none hk' hok' n c.
Proof.
  destruct (ok_none_hk_all F mr hk hk' hok hok' n) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
  destruct c; cbn [kok_fuelled]; auto using ok_eval_none_hk.
Qed.

Section Bridge.
Variable f : forall c : ecall, lorec ecall eresult (eresult c).
Hypothesis hf : ev_agrees f.

Theorem ok_depth_ev F mr topok top n c :
  ok_depth f ebot topok top n (Cev F mr c) <-> ok_fuelled F mr n c.
Proof.
  rewrite (kok_depth_ev_at f F mr gr_none None (hf F mr) topok top n c).
  rewrite (kok_fuelled_none_hk F mr _ hk_none _ hok_none). reflexivity.
Qed.

Corollary ok_ev_domain F mr n c : ok_fuelled F mr n c -> domain f (Cev F mr c).
Proof. intros H. apply (ok_domain f ebot 0 n). unfold ok. apply ok_depth_ev. exact H. Qed.

Section Domain.
Variables (F : flags) (dA : gidx -> bool) (mr : mreadings) (gcode glob : gidx -> il) (ng : nat).
Hypothesis gcode_ok : forall g, f_delta F g = true -> strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true.
Hypothesis gbelow : glob_below F glob.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.

(** A closed code with strongly normalising decoding. *)
Theorem eval_domain : forall T, Acc (fun u v => cred (mr_rd mr) glob F v u) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode k M) t [] [])).
Proof.
  intros T HT k t Ed Hcl Hfx Hac.
  destruct (ILLazyTermInst.eval_halts_ok_c F dA mr gcode glob ng gcode_ok gbelow HdA T HT k t Ed Hcl Hfx Hac) as [h Hh].
  exists h. intros M HM. apply (ok_ev_domain F mr M). exact (proj2 (proj2 (Hh M M HM HM))).
Qed.

Theorem eval_domain_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob F) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
  exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode k M) t [] [])).
Proof.
  intros T HT k t Ed Hcl Hfx Hac.
  destruct (ILLazyTermInst.eval_halts_ok_c_h F dA mr gcode glob ng gcode_ok gbelow HdA T HT k t Ed Hcl Hfx Hac) as [h Hh].
  exists h. intros M HM. apply (ok_ev_domain F mr M). exact (proj2 (proj2 (Hh M M HM HM))).
Qed.

(** A code in a good environment family (the form of the readback's
    re-runs and of the ops' runs on values of earlier runs). *)
Theorem eval_env_domain : forall T, Acc (fun u v => cred (mr_rd mr) glob F v u) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf F dA F mr glob) (E M) /\
                          ILLazyTerm.envh (ILLazyTerm.hh (tlink F mr gr_none hk_none gcode k M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode k M) t (E M) [])).
Proof.
  intros T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac.
  destruct (ILLazyTermInst.halts_env_ok_c F dA mr gcode glob ng gcode_ok gbelow HdA T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac)
    as [h Hh].
  exists h. intros M HM. apply (ok_ev_domain F mr M). exact (proj2 (proj2 (proj2 (proj2 (Hh M M HM HM))))).
Qed.

Theorem eval_env_domain_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob F) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf_nb F dA F mr glob) (E M) /\
                          ILLazyTerm.envh (ILLazyTerm.hh (tlink F mr gr_none hk_none gcode k M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode k M) t (E M) [])).
Proof.
  intros T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac.
  destruct (ILLazyTermInst.halts_env_ok_c_h F dA mr gcode glob ng gcode_ok gbelow HdA T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac)
    as [h Hh].
  exists h. intros M HM. apply (ok_ev_domain F mr M). exact (proj2 (proj2 (proj2 (proj2 (Hh M M HM HM))))).
Qed.

End Domain.

(** §2.9 (G-mix): the domain from [ILLazyTermInst]'s G-mix theorems: the
    machine at [F], the values' thunks at [Ft], goodness over the machine
    table and the thunk table [Gt]. *)
Section DomainMix.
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

Theorem eval_env_domain_mix : forall T, Acc (fun u v => cred (mr_rd mr) glob Ft v u) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf F dA Ft mr glob) (E M) /\
                          ILLazyTerm.envh (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode k M) t (E M) [])).
Proof.
  intros T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac.
  destruct (ILLazyTermInst.halts_env_ok_mix F dA Ft mr gcode glob ng Gt gcode_ok gbelow HdA HFt_d HFt_c Gt_slots
              T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac) as [h Hh].
  exists h. intros M HM. apply (ok_ev_domain F mr M). exact (proj2 (proj2 (proj2 (proj2 (Hh M M HM HM))))).
Qed.

Theorem eval_env_domain_mix_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob Ft) T ->
  forall k t (E : nat -> list tvalue) M0 es,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tles (E M) (E M')) ->
    (forall M, M0 <= M -> Forall (twf_nb F dA Ft mr glob) (E M) /\
                          ILLazyTerm.envh (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (fvs 0 t) (E M)) ->
    tdecs (E M0) es -> dsubst es 0 t = T ->
    iclosed (length es) t = true -> ifix_ok t = true -> Forall (fun g => gidx_to_nat g < k) (atoms_of t) ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eeval (tlink F mr gr_none hk_none gcode k M) t (E M) [])).
Proof.
  intros T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac.
  destruct (ILLazyTermInst.halts_env_ok_mix_h F dA Ft mr gcode glob ng Gt gcode_ok gbelow HdA HFt_d HFt_n Gt_slots
              T HT k t E M0 es Hm Ho Hd ET Hcl Hfx Hac) as [h Hh].
  exists h. intros M HM. apply (ok_ev_domain F mr M). exact (proj2 (proj2 (proj2 (proj2 (Hh M M HM HM))))).
Qed.

(** A good value applied to good arguments ([Eapply]: [Capply], the
    frames [FApp]/[FFix] of [Cplug]). *)
Theorem apply_domain_mix : forall T, Acc (fun u v => cred (mr_rd mr) glob Ft v u) T ->
  forall k (V : nat -> tvalue) (A : nat -> list tvalue) M0 u as_,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tle (V M) (V M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> twf F dA Ft mr glob (V M) /\ ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (V M) /\
                          Forall (twf F dA Ft mr glob) (A M) /\ Forall (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdec (V M0) u -> tdecs (A M0) as_ -> mkIApps u as_ = T ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eapply (tlink F mr gr_none hk_none gcode k M) (V M) (A M))).
Proof.
  intros T HT k V A M0 u as_ Hm Ho Hd Ha ET.
  destruct (ILLazyTermInst.halts_apply_ok_mix F dA Ft mr gcode glob ng Gt gcode_ok gbelow HdA HFt_d HFt_c Gt_slots
              T HT k V A M0 u as_ Hm Ho Hd Ha ET) as [h Hh].
  exists h. intros M HM. apply (ok_ev_domain F mr M). exact (proj2 (proj2 (Hh M M HM HM))).
Qed.

Theorem apply_domain_mix_h : forall T, Acc (ILLazyOrd.olt_nb (mr_rd mr) glob Ft) T ->
  forall k (V : nat -> tvalue) (A : nat -> list tvalue) M0 u as_,
    (forall M M', M0 <= M -> M <= M' -> ILLazyMono.tle (V M) (V M') /\ ILLazyMono.tles (A M) (A M')) ->
    (forall M, M0 <= M -> twf_nb F dA Ft mr glob (V M) /\ ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k (V M) /\
                          Forall (twf_nb F dA Ft mr glob) (A M) /\ Forall (ILLazyTerm.hh2 (tlink F mr gr_none hk_none gcode k M) (Gt M) k) (A M)) ->
    tdec (V M0) u -> tdecs (A M0) as_ -> mkIApps u as_ = T ->
    exists h, forall M, h <= M -> domain f (Cev F mr (Eapply (tlink F mr gr_none hk_none gcode k M) (V M) (A M))).
Proof.
  intros T HT k V A M0 u as_ Hm Ho Hd Ha ET.
  destruct (ILLazyTermInst.halts_apply_ok_mix_h F dA Ft mr gcode glob ng Gt gcode_ok gbelow HdA HFt_d HFt_n Gt_slots
              T HT k V A M0 u as_ Hm Ho Hd Ha ET) as [h Hh].
  exists h. intros M HM. apply (ok_ev_domain F mr M). exact (proj2 (proj2 (Hh M M HM HM))).
Qed.

End DomainMix.

End Bridge.
