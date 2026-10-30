(* Distributed under the terms of the MIT license. *)
(** * VGUnfold1D.v — the clauses of [unfold1] for the fuel-free lazy engine's reading (WP-U7e)

    The fuel-free lazy engine's [Cunfold1] call reads, at depth [n], as
    [VGTree.vunfold1_d n] (WP-U7c shift 2: the loop [vul] of
    [VGUnfold1.vunfold1] keeps its inner fuel fixed while it peels its own
    counter; the tree's loop is one call per iteration, one depth unit
    each: the DIAGONAL [vul_d k] runs [vunf (S k)] and [vwhnfc k]).  The
    four [VALUE_ENGINE] clauses of [unfold1] hold for that reading, by the
    proofs of [VGUnfold1]'s, with the diagonal fuels:
    - [vul_d_holds], [vunfold1_d_holds]: [VGUnfold1.vul_holds] /
      [unfold1c_holds] with [vunf (S k)] and [vwhnfc k];
    - [vunfold1_d_rigid]: a decline of [vunfold1_d (S k)] is a decline of
      [vunf (S k)], hence of [VGUnfold1.vunfold1 (S k)]: [unfold1c_rigid];
    - [vunfold1_d_mono]: [VGUnfold1.unfold1c_mono]'s proof, the target the
      diagonal reading at the larger fuel ([vul_dd_mono], from
      [VGTree.vul_d_mono]'s case analysis).
    [ValueLazyD.LazyValueMD] is [ValueLazy.LazyValueM] with these clauses. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontFacts LazyFrontOk LazyReadback LazyReadbackFacts
  LazyEngineProofs ValueUnfold VGUnfold1 VGTree.
From MetaRocq.Lazy Require Import ValueOrigin ValueRep Red1aMeta VGInstance VGOps VGWhnf.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import VGTree.

(** ** Fuel: the diagonal reading at a larger fuel, from a [tle]-bigger start *)

Lemma vul_dd_mono : forall k k' P a a2 v', k <= k' -> ILLazyMachine.is_bot a = false ->
  ILLazyMono.tle a a2 -> vul_d k P a = Some v' ->
  exists v'', vul_d k' P a2 = Some v'' /\
    ILLazyMono.tle v' v''.
Proof.
  induction k as [|k IH]; intros k' P a a2 v' Hk Eb Hle E; [discriminate|].
  destruct k' as [|k']; [lia|].
  pose proof E as E0. cbn [vul_d] in E. cbn [vul_d].
  assert (Hdpm : forall x x2, ILLazyMono.tle x x2 -> ILLazyMachine.is_bot x = false ->
     ILLazyMono.tle (ValueUnfold.vdp (vul_d k P x)) (ValueUnfold.vdp (vul_d k' P x2))).
  { intros x x2 Hx Ebx. destruct (vul_d k P x) as [y|] eqn:Ey; [|constructor].
    destruct (IH k' P x x2 y ltac:(lia) Ebx Hx Ey) as (y2 & Ey2 & Hy). rewrite Ey2. exact Hy. }
  pose proof (VGUnfold1.vskip_mono P _ _ Hdpm) as Hdpm'. clear Hdpm. rename Hdpm' into Hdpm.
  set (dp := VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x))) in *.
  set (dp2 := VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k' P x))) in *.
  change (forall x x2, ILLazyMono.tle x x2 -> ILLazyMachine.is_bot x = false -> ILLazyMono.tle (dp x) (dp2 x2)) in Hdpm.
  destruct (VGUnfold1.vunf dp (S k) P a) as [w|] eqn:Eu.
  - destruct (ValueUnfold.unf_mono_tle _ _ _ dp dp2 Hdpm _ _ (S k) (S k') _ _ a a2 w ltac:(lia) (ValueUnfold.gtle_refl _) (ValueUnfold.gtle_refl _) Hle Eu)
      as (w2 & Eu2 & Hlw). unfold VGUnfold1.vunf. rewrite Eu2.
    destruct (ILLazyMachine.is_bot w) eqn:Ebw; [discriminate|]. rewrite (ILLazyMono.tle_is_bot _ _ Hlw Ebw).
    exact (IH k' P w w2 v' ltac:(lia) Ebw Hlw E).
  - pose proof (vul_d_decline_exit k P a v' Eb Eu E0) as Ex.
    assert (Eu2 : VGUnfold1.vunf dp2 (S k') P a2 = None).
    { unfold VGUnfold1.vunf in Eu |- *. exact (VGUnfold1.unf_none_spine _ _ _ _ _ dp dp2 (S k) (S k') _ _ a a2 Ex Hle Eu). }
    rewrite Eu2.
    destruct (VGWhnf.vwhnfc k P a) as [w'|] eqn:Ew; [|discriminate].
    destruct (VGUnfold1.vwhnfc_tle k k' P a a2 w' ltac:(lia) Eb (VGUnfold1.unf_not_thunk _ (S k) P a Eu) Ex Hle Ew)
      as (w'2 & Ew2 & Hlw).
    rewrite Ew2.
    destruct (VGUnfold1.vunf dp (S k) P w') as [w2|] eqn:Eu3.
    + destruct (ValueUnfold.unf_mono_tle _ _ _ dp dp2 Hdpm _ _ (S k) (S k') _ _ w' w'2 w2 ltac:(lia) (ValueUnfold.gtle_refl _) (ValueUnfold.gtle_refl _) Hlw Eu3)
        as (w3 & Eu4 & Hlw2). unfold VGUnfold1.vunf. rewrite Eu4.
      destruct (ILLazyMachine.is_bot w2) eqn:Ebw; [discriminate|]. rewrite (ILLazyMono.tle_is_bot _ _ Hlw2 Ebw).
      exact (IH k' P w2 w3 v' ltac:(lia) Ebw Hlw2 E).
    + destruct (VGUnfold1.vexit_ok P w') eqn:Ev; [|discriminate]. injection E as <-.
      pose proof (VGUnfold1.vexit_ok_spec P w' Ev) as Hx'.
      assert (Eu4 : VGUnfold1.vunf dp2 (S k') P w'2 = None).
      { unfold VGUnfold1.vunf in Eu3 |- *. exact (VGUnfold1.unf_none_spine _ _ _ _ _ dp dp2 (S k) (S k') _ _ w' w'2 Hx' Hlw Eu3). }
      rewrite Eu4, (proj2 (VGUnfold1.vexit_ok_iff P w'2) (VGUnfold1.vexit_tle P w' w'2 Hx' Hlw)).
      exists w'2. split; [reflexivity|exact Hlw].
Qed.

Theorem vunfold1_d_mono : forall n n' P d v r,
  n <= n' -> vunfold1_d n P v = Some r ->
  exists r', vunfold1_d n' P v = Some r' /\
    match r, r' with
    | None, None => True
    | Some v', Some v'' => forall u, vdec P d v' = Some u -> vdec P d v'' = Some u
    | _, _ => False
    end.
Proof.
  intros n n' P d v r Hn E. destruct n as [|k]; [discriminate|]. destruct n' as [|k']; [lia|].
  cbn [vunfold1_d] in E |- *.
  assert (Hdpm : forall x x2, ILLazyMono.tle x x2 -> ILLazyMachine.is_bot x = false ->
     ILLazyMono.tle (vdeep_d k P x) (vdeep_d k' P x2)).
  { unfold vdeep_d. apply VGUnfold1.vskip_mono.
    intros x x2 Hx Ebx. destruct (vul_d k P x) as [y|] eqn:Ey; [|constructor].
    destruct (vul_dd_mono k k' P x x2 y ltac:(lia) Ebx Hx Ey) as (y2 & Ey2 & Hy). rewrite Ey2. exact Hy. }
  destruct (VGUnfold1.vunf (vdeep_d k P) (S k) P v) as [w|] eqn:Eu.
  - destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|].
    destruct (vul_d k P w) as [v'|] eqn:Ew; [|discriminate]. injection E as <-.
    destruct (ValueUnfold.unf_mono _ _ _ _ _ Hdpm _ _ (S k) (S k') _ _ v w ltac:(lia) (ValueUnfold.gtle_refl _) (ValueUnfold.gtle_refl _) Eu)
      as (w2 & Eu2 & Hle).
    unfold VGUnfold1.vunf at 1. rewrite Eu2, (ILLazyMono.tle_is_bot _ _ Hle Eb).
    destruct (vul_dd_mono k k' P w w2 v' ltac:(lia) Eb Hle Ew) as (v'' & Ew2 & Hv).
    rewrite Ew2. eexists; split; [reflexivity|].
    intros u Hd. unfold vdec, vdecode in *. destruct (LazyReadback.trbw v') as [y|] eqn:Ev'; [|discriminate].
    rewrite (LazyReadbackFacts.trbw_mono v' v'' y Ev' Hv). exact Hd.
  - injection E as <-. exists None. split; [|exact I].
    rewrite (VGUnfold1.vunf_none_any _ (vdeep_d k' P) (S k) (S k') P v Eu). reflexivity.
Qed.

Lemma vunfold1_d_none n P v : vunfold1_d n P v = Some None -> exists k, n = S k /\ VGUnfold1.vunf (vdeep_d k P) (S k) P v = None.
Proof.
  destruct n as [|k]; [discriminate|]. cbn [vunfold1_d]. intros E. exists k. split; [reflexivity|].
  destruct (VGUnfold1.vunf (vdeep_d k P) (S k) P v) as [w|]; [|reflexivity].
  destruct (ILLazyMachine.is_bot w); [discriminate|]. destruct (vul_d k P w); discriminate.
Qed.

(** ** NF-PERF D: the diagonal loop is sound, so is its deep step *)

Lemma vul_d_sound_nb P : LazyEngine.reduce_front (vp_fuel P) (vp_decls P) (vp_ctx P) (vp_goal P) = Some (vp_P P) ->
  forall k y Y y', ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) y -> ILLazyDecode.tdec y Y -> vul_d k P y = Some y' ->
  ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) y' /\ exists U, ILLazyDecode.tdec y' U /\ ILRed.ired_nb (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) Y U.
Proof.
  intros Er. induction k as [|k IH]; intros y Y y' Hy HY E; cbn [vul_d] in E; [discriminate|].
  assert (Hdp : VGUnfold1.dp_snd_nb P (fun x => ValueUnfold.vdp (vul_d k P x))).
  { intros x X Hx HX Hne. cbn beta in *. unfold ValueUnfold.vdp in *.
    destruct (vul_d k P x) as [x'|] eqn:Ex; [|contradiction]. exact (IH x X x' Hx HX Ex). }
  apply VGUnfold1.vskip_snd_nb in Hdp.
  destruct (VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x))) (S k) P y) as [w|] eqn:Eu.
  - destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|].
    destruct (VGUnfold1.vunf_sound_nb _ P (S k) y Y w Er Hdp Hy HY Eu (ILLazySound.is_bot_false _ Eb)) as (Hw & U & HU & HYU).
    destruct (IH w U y' Hw HU E) as (Hy' & U' & HU' & HUU').
    split; [exact Hy'|]. exists U'. split; [exact HU'|]. eapply ILRed.ired_nb_trans; eassumption.
  - destruct (vwhnfc k P y) as [w'|] eqn:Ew; [|discriminate].
    unfold vwhnfc, vwhnf', vwhnf in Ew.
    destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val y)) eqn:Eb0; [discriminate|]. injection Ew as <-.
    destruct (ILLazySound.force_val_sound_nb _ _ _ _ _ y Hy (ILLazySound.is_bot_false _ Eb0)) as (Hw1 & _ & Hd1).
    destruct (Hd1 Y HY) as (U1 & HU1 & HYU1). rewrite (f_mr P Er) in HYU1.
    destruct (VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x))) (S k) P (ILLazyMachine.force_val y)) as [w2|] eqn:Eu2.
    + destruct (ILLazyMachine.is_bot w2) eqn:Eb; [discriminate|].
      destruct (VGUnfold1.vunf_sound_nb _ P (S k) _ U1 w2 Er Hdp Hw1 HU1 Eu2 (ILLazySound.is_bot_false _ Eb)) as (Hw2 & U2 & HU2 & HU12).
      destruct (IH w2 U2 y' Hw2 HU2 E) as (Hy' & U' & HU' & HUU').
      split; [exact Hy'|]. exists U'. split; [exact HU'|].
      eapply ILRed.ired_nb_trans; [exact HYU1|]. eapply ILRed.ired_nb_trans; eassumption.
    + destruct (VGUnfold1.vexit_ok P (ILLazyMachine.force_val y)); [|discriminate]. injection E as <-.
      split; [exact Hw1|]. exists U1. split; assumption.
Qed.

Lemma vdeep_d_sound_nb P k : LazyEngine.reduce_front (vp_fuel P) (vp_decls P) (vp_ctx P) (vp_goal P) = Some (vp_P P) -> VGUnfold1.dp_snd_nb P (vdeep_d k P).
Proof.
  intros Er. unfold vdeep_d. apply VGUnfold1.vskip_snd_nb.
  intros y Y Hy HY Hne. cbn beta in *. unfold ValueUnfold.vdp in *.
  destruct (vul_d k P y) as [y'|] eqn:E; [|contradiction]. exact (vul_d_sound_nb P Er k y Y y' Hy HY E).
Qed.

(** ** The clauses *)

Section Clauses.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).

Lemma vul_d_vty : forall k P Γ y r B y', vctx_ok declarations P Γ -> wf_local Σ Γ ->
  vtwf P y -> ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ y r B -> vul_d k P y = Some y' ->
  vtwf P y' /\
  ∥ ∑ r', ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ y' r' B × cumulSpec0 typing Σ Γ Conv r r' B ∥.
Proof.
  pose proof HS as (wfΣ & hInj & translated).
  induction k as [|k IH]; intros P Γ y r B y' Hc wΓ Hy h E; cbn [vul_d] in E; [discriminate|].
  pose proof (proj1 (proj2 Hc)) as Er.
  assert (Hdpv : VGTypedUnfold.dp_vty (Σ := Σ) P Γ (fun x => ValueUnfold.vdp (vul_d k P x))).
  { intros x rx Bx Hx hx Hne. cbn beta in *. unfold ValueUnfold.vdp in *.
    destruct (vul_d k P x) as [x'|] eqn:Ex; [|contradiction]. exact (IH P Γ x rx Bx x' Hc wΓ Hx hx Ex). }
  apply (VGUnfold1.vskip_vty HS) in Hdpv.
  pose proof (vdeep_d_sound_nb P k Er) as Hdps. unfold vdeep_d in Hdps.
  destruct (VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x))) (S k) P y) as [w|] eqn:Eu.
  - destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|].
    destruct (VGUnfold1.vunf_vty HS _ (S k) P Γ y r B w Hc wΓ Hdpv Hdps Hy h Eu (ILLazySound.is_bot_false _ Eb)) as (Hw & [(r1 & h1 & c1)]).
    destruct (IH P Γ w r1 B y' Hc wΓ Hw h1 E) as (Hy' & [(r2 & h2 & c2)]).
    split; [exact Hy'|]. constructor. exists r2. split; [exact h2|]. exact (ValueTypedSubst.conv_trans wfΣ c1 c2).
  - destruct (vwhnfc k P y) as [w'|] eqn:Ew; [|discriminate].
    unfold vwhnfc, vwhnf', vwhnf in Ew.
    destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val y)) eqn:Eb0; [discriminate|]. injection Ew as <-.
    pose proof (ILLazySound.is_bot_false _ Eb0) as Hne0.
    destruct (ILLazySound.force_val_sound_nb _ _ _ _ _ y Hy Hne0) as (Hw1 & _ & _).
    destruct (vty_force_at HS P Γ y r B Hc wΓ h Hne0) as [(r1 & h1 & c1)].
    destruct (VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x))) (S k) P (ILLazyMachine.force_val y)) as [w2|] eqn:Eu2.
    + destruct (ILLazyMachine.is_bot w2) eqn:Eb; [discriminate|].
      destruct (VGUnfold1.vunf_vty HS _ (S k) P Γ _ r1 B w2 Hc wΓ Hdpv Hdps Hw1 h1 Eu2 (ILLazySound.is_bot_false _ Eb)) as (Hw2 & [(r2 & h2 & c2)]).
      destruct (IH P Γ w2 r2 B y' Hc wΓ Hw2 h2 E) as (Hy' & [(r3 & h3 & c3)]).
      split; [exact Hy'|]. constructor. exists r3. split; [exact h3|].
      exact (ValueTypedSubst.conv_trans wfΣ c1 (ValueTypedSubst.conv_trans wfΣ c2 c3)).
    + destruct (VGUnfold1.vexit_ok P (ILLazyMachine.force_val y)); [|discriminate]. injection E as <-.
      split; [exact Hw1|]. constructor. exists r1. split; [exact h1|exact c1].
Qed.

Lemma vdeep_d_vty k P Γ : vctx_ok declarations P Γ -> wf_local Σ Γ -> VGTypedUnfold.dp_vty (Σ := Σ) P Γ (vdeep_d k P).
Proof.
  intros Hc wΓ. unfold vdeep_d. apply (VGUnfold1.vskip_vty HS).
  intros y r B Hy h Hne. cbn beta in *. unfold ValueUnfold.vdp in *.
  destruct (vul_d k P y) as [y'|] eqn:E; [|contradiction]. exact (vul_d_vty k P Γ y r B y' Hc wΓ Hy h E).
Qed.

Lemma vul_d_holds : forall k P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t -> vul_d k P v = Some v' ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A ×
      ((EngineSpec.whnf_s Σ Γ u + vflex_head Σ Γ u) × (vcofix_head Σ Γ u -> False)) ∥.
Proof.
  pose proof HS as (wfΣ & hInj & translated).
  induction k as [|k IH]; intros P Γ t A v v' ht Hh E; cbn [vul_d] in E; [discriminate|].
  pose proof (typing_wf_local ht) as wΓ. pose proof (proj1 Hh) as Hc.
  pose proof (vdeep_d_vty k P Γ Hc wΓ) as Hdpv. pose proof (vdeep_d_sound_nb P k (proj1 (proj2 Hc))) as Hdps.
  unfold vdeep_d in Hdpv, Hdps.
  destruct (VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x))) (S k) P v) as [w|] eqn:Eu.
  - destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|].
    destruct (VGUnfold1.vunf_holds HS _ (S k) P Γ t A v w Hdpv Hdps ht Hh Eu Eb) as [(u1 & Hh1 & c1)].
    pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c1)) as hu1.
    destruct (IH P Γ u1 A w v' hu1 Hh1 E) as [(u2 & Hh2 & c2 & Hnf)].
    constructor. exists u2. split; [exact Hh2|]. split; [exact (VGUnfold1.conv_trans3 HS ht c1 c2)|exact Hnf].
  - destruct (vwhnfc k P v) as [w'|] eqn:Ew; [|discriminate].
    destruct (whnfc_holds HS k P Γ t A v w' ht Hh Ew) as [_ [(u1 & Hh1 & c1 & Hnf1)]].
    pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c1)) as hu1.
    destruct (VGUnfold1.vunf (VGUnfold1.vskip P (fun x => ValueUnfold.vdp (vul_d k P x))) (S k) P w') as [w2|] eqn:Eu2.
    + destruct (ILLazyMachine.is_bot w2) eqn:Eb; [discriminate|].
      destruct (VGUnfold1.vunf_holds HS _ (S k) P Γ u1 A w' w2 Hdpv Hdps hu1 Hh1 Eu2 Eb) as [(u2 & Hh2 & c2)].
      pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c2)) as hu2.
      destruct (IH P Γ u2 A w2 v' hu2 Hh2 E) as [(u3 & Hh3 & c3 & Hnf)].
      constructor. exists u3. split; [exact Hh3|]. split; [|exact Hnf].
      exact (VGUnfold1.conv_trans3 HS ht c1 (VGUnfold1.conv_trans3 HS hu1 c2 c3)).
    + destruct (VGUnfold1.vexit_ok P w'); [|discriminate]. injection E as <-.
      constructor. exists u1. split; [exact Hh1|]. split; [exact c1|exact Hnf1].
Qed.

Theorem vunfold1_d_holds : forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t -> vunfold1_d n P v = Some (Some v') ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A ×
      ((EngineSpec.whnf_s Σ Γ u + vflex_head Σ Γ u) × (vcofix_head Σ Γ u -> False)) ∥.
Proof.
  intros n P Γ t A v v' ht Hh E. pose proof HS as (wfΣ & hInj & translated).
  destruct n as [|k]; [discriminate|]. cbn [vunfold1_d] in E.
  pose proof (typing_wf_local ht) as wΓ. pose proof (proj1 Hh) as Hc.
  destruct (VGUnfold1.vunf (vdeep_d k P) (S k) P v) as [w|] eqn:Eu; [|discriminate].
  destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|].
  destruct (vul_d k P w) as [w'|] eqn:Ew; [|discriminate]. injection E as <-.
  destruct (VGUnfold1.vunf_holds HS _ (S k) P Γ t A v w (vdeep_d_vty k P Γ Hc wΓ) (vdeep_d_sound_nb P k (proj1 (proj2 Hc))) ht Hh Eu Eb) as [(u1 & Hh1 & c1)].
  pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c1)) as hu1.
  destruct (vul_d_holds k P Γ u1 A w w' hu1 Hh1 Ew) as [(u2 & Hh2 & c2 & Hnf)].
  constructor. exists u2. split; [exact Hh2|]. split; [exact (VGUnfold1.conv_trans3 HS ht c1 c2)|exact Hnf].
Qed.

Theorem vunfold1_d_rigid : forall n m P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc m P v = Some v -> vunfold1_d n P v = Some None ->
  ∥ EngineSpec.whnf_s Σ Γ t × (vflex7 Σ Γ t -> False) ∥.
Proof.
  intros n m P Γ t A v ht Hh Ev E.
  destruct (vunfold1_d_none n P v E) as (k & -> & Eu).
  assert (E' : VGUnfold1.vunfold1 (S k) P v = Some None)
    by (unfold VGUnfold1.vunfold1; rewrite (VGUnfold1.vunf_none_any _ (VGUnfold1.vdeep (S k) (S k) P) (S k) (S k) P v Eu); reflexivity).
  exact (VGUnfold1.unfold1c_rigid HS (S k) m P Γ t A v ht Hh Ev E').
Qed.

End Clauses.
