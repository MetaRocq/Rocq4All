(* Distributed under the terms of the MIT license. *)
(** * ValueTreeVerdict.v — accepted children are sound (WP-U7f3c phase 2, the approved transfer route)
    Gate [lazy/gates/WP-U7f3c.md], "Phase 2, domain induction".

    The domain induction ([ValueTreeDomain]) needs, after a child call
    answers [Some true], that the answer is sound ([H_vtypes_spec],
    [H_vcompare_spec]).  For the lazy instance this file proves them by
    transfer, as [ValueTreeLazy.template_direct_verdict_pw_lazy] does at
    the root:
    1. the bridges: a witness ([VGReduct.rwit]) gives a held term
       ([holds_of_rwit], via [VGReduct.rwit_couple] and the closure
       typing), and [ctx_rel] gives the driver's [ValueDriverSound.vctx_ok]
       ([vctx_of_rel]);
    2. the transfer: the graph value is the fuel run at large fuel
       ([PartialLazyFuel.graph_fuel_exact]), which is the fuelled block's
       function ([ValueDriverTreeEq.TLD.S1/S0.driver_sim], ops agreeing by
       [ValueTreeLazy.lazy_ops_agree]) at a program [Q'] that differs from
       [Q] in its load fuel only ([refuel]);
    3. the fuelled verdicts ([ValueDriverVerdict.vsound_all] at
       [ValueLazyD.LazyValueMD], both guards). *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.SafeChecker Require TemplateConversion.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Thunk ILRed ILLazyMachine.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine.
From MetaRocq.Lazy Require Import PartialLazy ValueCall VGTree ValueDriverTree ValueTreeEngine.
From MetaRocq.Lazy Require Import ValueSpec VGInstance VGReduct ValueRep.
From MetaRocq.Lazy Require ValueOrigin PartialLazyFuel ValueDriverTreeEq ValueDriverSound ValueDriverVerdict ValueLazyD
  ValueTreeLazy ValueTreeDomain ValueTreeEager ValueTree ValueEager ValueInstance.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity.

Set Default Goal Selector "!".
Import ListNotations.

(** ** 1. The bridges *)

Section Bridge.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.
Local Abbreviation wit := (rwit (Σ := Σ) (declarations := declarations)).
Local Abbreviation holds := (vholds Σ declarations).

(** A witness [r] of [v] at a type [T] gives a held term [u] convertible to [r] at [T]
    ([ValueTreeDomain.holds_of_rwit]), typed at [T]. *)
Corollary holds_of_rwit_at {Q Γ v r T} : wit Q Γ v r -> typing Σ Γ r T ->
  exists u, holds Q Γ v u /\ ∥ typing Σ Γ u T ∥ /\ ∥ cumulSpec0 typing Σ Γ Conv r u T ∥.
Proof.
  intros hw ht. pose proof HS as (wfΣ & hInj & _). destruct (ValueTreeDomain.holds_of_rwit HS hNorm hw ht) as (u & hu & [c]).
  exists u. split; [exact hu|]. split; constructor; [exact (snd (cumul_typing wfΣ _ _ _ _ _ c))|exact c].
Qed.

(** [ctx_rel] gives the fuelled driver's context invariant
    ([ValueDriverSound.vctx_ok] at [LazyValueMD], unfolded). *)
Lemma vctx_of_rel {Q Γv Γ} : ValueTreeDomain.ctx_rel (Σ := Σ) (declarations := declarations) Q (wit Q) Γv Γ ->
  ValueLazyD.LazyValueMD.ctx_ok declarations Q Γ /\ #|Γv| = #|Γ| /\
  (forall i v decl, nth_error Γv i = Some v -> nth_error Γ i = Some decl ->
    ∥ ∑ U s, @ValueLazyD.LazyValueMD.holds cf _ Σ declarations Q Γ v U ×
      cumulSpec0 typing Σ Γ Conv (lift0 (S i) decl.(decl_type)) U (tSort s) ∥).
Proof.
  intros (hl & hc & [wfΓ] & hw). pose proof HS as (wfΣ & hInj & _).
  split; [exact hc|]. split; [exact hl|]. intros i v decl e1 e2.
  destruct (hw i v decl e1 e2) as (T & s & hv & [c]).
  pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c)) as hT.
  destruct (holds_of_rwit_at hv hT) as (u & hu & _ & [c']).
  constructor. exists u, s. rewrite ValueLazyD.LazyValueMD.holds_def. split; [exact hu|].
  eapply cumul_Trans; [exact (wf_local_closed_context wfΓ)|exact c|exact c'].
Qed.

End Bridge.

(** ** 2. The transfer *)

(** [Q] at every large load fuel: programs [Q'] that differ from [Q] in
    the load fuel only (the stripped program is the same) and are front
    ends' answers at that fuel.  At the root it is the loaded program of
    every large fuel ([ValueTreeLazy.lazy_load_some], [VGInstance.vload_inv]):
    the tree's load answers ONE stripped program, the fuelled load's at
    every large fuel. *)
Definition refuel (Q : vprog) : Prop :=
  forall N0, exists Q', N0 <= vp_fuel Q' /\ strip_lazy Q' = strip_lazy Q /\
    LazyEngine.reduce_front (vp_fuel Q') (vp_decls Q') (vp_ctx Q') (vp_goal Q') = Some (vp_P Q').

Section Refuel.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Local Abbreviation wit := (rwit (Σ := Σ) (declarations := declarations)).
Variables (Q Q' : vprog) (E : strip_lazy Q' = strip_lazy Q)
  (R : LazyEngine.reduce_front (vp_fuel Q') (vp_decls Q') (vp_ctx Q') (vp_goal Q') = Some (vp_P Q')).

Lemma refuel_fields : vp_P Q' = vp_P Q /\ vp_decls Q' = vp_decls Q /\ vp_ctx Q' = vp_ctx Q /\
  vp_goal Q' = vp_goal Q /\ vp_delta Q' = vp_delta Q.
Proof.
  exact (conj (f_equal pp_P E) (conj (f_equal pp_decls E) (conj (f_equal pp_ctx E)
    (conj (f_equal pp_goal E) (f_equal pp_delta E))))).
Qed.

Lemma refuel_ctx Γ : vctx_ok declarations Q Γ -> vctx_ok declarations Q' Γ.
Proof.
  destruct refuel_fields as (EP & Ed & Ec & Eg & _). intros (h1 & _ & h3).
  split; [rewrite Ed; exact h1|]. split; [exact R|]. rewrite Ec. exact h3.
Qed.

Lemma refuel_wit Γ v r : wit Q Γ v r -> wit Q' Γ v r.
Proof.
  destruct refuel_fields as (EP & Ed & Ec & Eg & Edl). intros (h1 & h2 & h3 & h4 & h5).
  split; [exact (refuel_ctx Γ h1)|]. unfold vF, vtbd, vL. rewrite EP, Ec, Edl, Ed. auto.
Qed.

Lemma refuel_rel Γv Γ : ValueTreeDomain.ctx_rel (Σ := Σ) (declarations := declarations) Q (wit Q) Γv Γ ->
  ValueTreeDomain.ctx_rel (Σ := Σ) (declarations := declarations) Q' (wit Q') Γv Γ.
Proof.
  intros (h1 & h2 & h3 & h4). split; [exact h1|]. split; [exact (refuel_ctx Γ h2)|]. split; [exact h3|].
  intros i v decl e1 e2. destruct (h4 i v decl e1 e2) as (T & s & hw & hc).
  exists T, s. split; [exact (refuel_wit _ _ _ hw)|exact hc].
Qed.

End Refuel.

(** The ROOT discharge of [refuel]: the tree's load answers ONE stripped
    program, the fuelled load's strip at every large fuel
    ([graph_fuel_exact], [ValueTreeLazy.lazy_load_some], [vload_inv]); the
    family [Q_N] is the fuelled loads. *)
Theorem refuel_of_load decls Γ ts P vs : graph ebody (Cload false decls Γ ts) (Some (P, vs)) ->
  exists Q, strip_lazy Q = P /\ vp_delta Q = false /\ refuel Q.
Proof.
  intros h. destruct (PartialLazyFuel.graph_fuel_exact ebody ebot _ _ h) as [N0 HN0].
  assert (L : forall N, N0 <= N -> 3 <= N -> exists Q, strip_lazy Q = P /\ vp_fuel Q = N /\ vp_delta Q = false /\
      LazyEngine.reduce_front (vp_fuel Q) (vp_decls Q) (vp_ctx Q) (vp_goal Q) = Some (vp_P Q)).
  { intros N h1 h3. pose proof (ValueTreeLazy.lazy_load_some N decls Γ ts _ h3 (HN0 N N h1 h1)) as e.
    destruct (ValueDriverTreeEq.LazyValueOperationsD.load N decls Γ ts) as [[Q vs']|] eqn:el; [|discriminate].
    injection e as eP _.
    destruct (vload_inv _ _ _ _ _ _ _ el) as (P0 & R & -> & _).
    exists (mkvprog P0 decls Γ N (goal_of ts) false). split; [exact eP|]. split; [reflexivity|].
    split; [reflexivity|exact R]. }
  destruct (L (Nat.max N0 3) ltac:(lia) ltac:(lia)) as (Q & eQ & _ & dQ & _).
  exists Q. split; [exact eQ|]. split; [exact dQ|].
  intros N1. destruct (L (Nat.max (Nat.max N0 3) N1) ltac:(lia) ltac:(lia)) as (Q' & eQ' & fQ' & _ & R').
  exists Q'. split; [lia|]. split; [congruence|exact R'].
Qed.

Module TLD := ValueDriverTreeEq.TLD.
Module NL := ValueTreeLazy.NL.

(** The graph value of a driver call is the fuelled block's function at a
    refuelled program, both modes. *)
Lemma transfer_fuel {Q} : refuel Q -> forall U oracle m c v, graph ebody (Cdr U oracle m (strip_lazy Q) c) v ->
  exists Q' n, strip_lazy Q' = strip_lazy Q /\
    LazyEngine.reduce_front (vp_fuel Q') (vp_decls Q') (vp_ctx Q') (vp_goal Q') = Some (vp_P Q') /\
    3 <= vp_fuel Q' /\ PartialLazyFuel.f_fuel ebody ebot (vp_fuel Q') n (Cdr U oracle m (strip_lazy Q') c) = v.
Proof.
  intros Hr U oracle m c v h. destruct (PartialLazyFuel.graph_fuel_exact ebody ebot _ _ h) as [N0 HN0].
  destruct (Hr (Nat.max N0 3)) as (Q' & hle & E & R). exists Q', N0.
  split; [exact E|]. split; [exact R|]. split; [lia|]. rewrite E. apply HN0; lia.
Qed.

Section Sim.
Context (Q' : vprog) (H3 : 3 <= vp_fuel Q') (Hd : vp_delta Q' = false)
  (U : TemplateConversion.template_universe_comparison) (oracle : kername + nat -> kername + nat -> bool).
Local Abbreviation N := (vp_fuel Q').

Lemma ag : TLD.ops_agree ebody otree strip_lazy N Q'.
Proof. exact (ValueTreeLazy.lazy_ops_agree N Q' H3 eq_refl Hd). Qed.

Lemma sim1 n : TLD.S1.Rsim strip_lazy U oracle true Q' n (PartialLazyFuel.f_fuel ebody ebot N n).
Proof.
  exact (TLD.S1.driver_sim ebody otree strip_lazy N U oracle true Q' ag (fun _ => eq_refl)
    (TLD.guard1_eq ebody otree strip_lazy N U oracle Q' ag (fun _ => eq_refl)) n).
Qed.

Lemma sim0 n : TLD.S0.Rsim strip_lazy U oracle false Q' n (PartialLazyFuel.f_fuel ebody ebot N n).
Proof.
  exact (TLD.S0.driver_sim ebody otree strip_lazy N U oracle false Q' ag (fun _ => eq_refl)
    (fun n0 Γv A B => TLD.guard0_eq ebody otree strip_lazy N U oracle Q' ag n0 _ Γv A B) n).
Qed.

End Sim.

(** ** 3. The verdicts *)

Section Verdict.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.
Context {hH : LazyHeads Σ}.
Local Abbreviation wit := (rwit (Σ := Σ) (declarations := declarations)).
Local Abbreviation universes := (TemplateConversion.template_universes Σ).

Lemma wfΣ : wf Σ. Proof. destruct HS as (h & _ & _). exact h. Qed.
Lemma hInj : PCUICNormalInjectivity.Property1 Σ. Proof. destruct HS as (_ & h & _). exact h. Qed.
Lemma translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations.
Proof. destruct HS as (_ & _ & h). exact h. Qed.

(** Back from the held terms to the witnesses. *)
Lemma conv_back {Γ rA tA rB tB T TB} : cumulSpec0 typing Σ Γ Conv rA tA T -> cumulSpec0 typing Σ Γ Conv rB tB TB ->
  cumulSpec0 typing Σ Γ Conv tA tB T -> cumulSpec0 typing Σ Γ Conv rA rB T.
Proof.
  intros c1 c2 c3. pose proof (cumul_typing wfΣ _ _ _ _ _ c3) as [_ htB].
  pose proof (cumul_typing wfΣ _ _ _ _ _ c2) as [hrB _].
  pose proof (wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local htB)) as cl.
  eapply cumul_Trans; [exact cl| |exact (ValueOrigin.conv_at wfΣ Γ htB c2 (cumul_Refl typing Σ Γ Conv rB TB hrB))].
  eapply cumul_Trans; [exact cl|exact c1|exact c3].
Qed.

Variables (Q : vprog) (Hr : refuel Q) (Hd : vp_delta Q = false).

Lemma refuel_delta {Q'} : strip_lazy Q' = strip_lazy Q -> vp_delta Q' = false.
Proof. intros E. pose proof (f_equal pp_delta E) as e. cbn in e. rewrite e. exact Hd. Qed.

Theorem vtypes_lazy oracle : ValueTreeDomain.H_vtypes_spec (Σ := Σ) (declarations := declarations) Q (wit Q) universes oracle.
Proof.
  intros m Γv Γ A B rA rB T hc hA hB hT h.
  destruct (transfer_fuel Hr _ oracle m _ _ h) as (Q' & n & E & R & H3 & Ef).
  pose proof (refuel_delta E) as Hd'.
  pose proof (refuel_wit Q Q' E R _ _ _ hA) as hA'. pose proof (refuel_wit Q Q' E R _ _ _ hB) as hB'.
  pose proof (vctx_of_rel HS hNorm (refuel_rel Q Q' E R _ _ hc)) as hv.
  destruct (rwit_typed hB') as [(TB & hTB)].
  destruct (holds_of_rwit_at HS hNorm hA' hT) as (tA & hhA & [htA] & [cA]).
  destruct (holds_of_rwit_at HS hNorm hB' hTB) as (tB & hhB & [htB] & [cB]).
  rewrite <- ValueLazyD.LazyValueMD.holds_def in hhA, hhB.
  enough (C : ∥ cumulSpec0 typing Σ Γ Conv tA tB T ∥) by (destruct C as [C]; constructor; exact (conv_back cA cB C)).
  destruct m.
  - rewrite (TLD.S1.s_types _ _ _ _ _ _ _ (sim1 Q' H3 Hd' universes oracle n)) in Ef.
    exact (NL.V.vs_types _ _ _ (NL.V.vsound_all wfΣ hInj hNorm translated oracle Q' n)
      Γ Γv tA tB T TB A B hv htA htB hhA hhB Ef).
  - rewrite (TLD.S0.s_types _ _ _ _ _ _ _ (sim0 Q' H3 Hd' universes oracle n)) in Ef.
    exact (NL.VC.GS.V0.vs_types _ _ _ (NL.VC.GS.V0.vsound_all wfΣ hInj hNorm translated oracle Q' n)
      Γ Γv tA tB T TB A B hv htA htB hhA hhB Ef).
Qed.

Theorem vcompare_lazy oracle : ValueTreeDomain.H_vcompare_spec (Σ := Σ) (declarations := declarations) Q (wit Q) universes oracle.
Proof.
  intros m Γv Γ vA s v1 v2 rA s' r1 r2 hc hA hAs hs h1 h2 ht1 ht2 h.
  destruct (transfer_fuel Hr _ oracle m _ _ h) as (Q' & n & E & R & H3 & Ef).
  pose proof (refuel_delta E) as Hd'.
  pose proof (refuel_wit Q Q' E R _ _ _ hA) as hA'.
  pose proof (refuel_wit Q Q' E R _ _ _ h1) as h1'. pose proof (refuel_wit Q Q' E R _ _ _ h2) as h2'.
  pose proof (vctx_of_rel HS hNorm (refuel_rel Q Q' E R _ _ hc)) as hv.
  destruct (holds_of_rwit_at HS hNorm hA' hAs) as (tA & hhA & [htA] & [cA]).
  destruct (holds_of_rwit_at HS hNorm h1' ht1) as (t1 & hh1 & [ht1'] & [c1]).
  destruct (holds_of_rwit_at HS hNorm h2' ht2) as (t2 & hh2 & [ht2'] & [c2]).
  pose proof (type_Cumul _ _ _ _ _ _ ht1' htA cA) as ht1A. pose proof (type_Cumul _ _ _ _ _ _ ht2' htA cA) as ht2A.
  rewrite <- ValueLazyD.LazyValueMD.holds_def in hhA, hh1, hh2.
  enough (C : ∥ cumulSpec0 typing Σ Γ Conv t1 t2 tA ∥).
  { destruct C as [C]. constructor. refine (conv_back c1 c2 _).
    exact (ValueOrigin.conv_at wfΣ Γ ht1' (cumul_Refl typing Σ Γ Conv t1 tA ht1A) C). }
  destruct m.
  - rewrite (TLD.S1.s_compare _ _ _ _ _ _ _ (sim1 Q' H3 Hd' universes oracle n)) in Ef.
    exact (NL.V.vs_compare _ _ _ (NL.V.vsound_all wfΣ hInj hNorm translated oracle Q' n)
      Γ Γv tA s' s t1 t2 vA v1 v2 hv htA hs ht1A ht2A hhA hh1 hh2 Ef).
  - rewrite (TLD.S0.s_compare _ _ _ _ _ _ _ (sim0 Q' H3 Hd' universes oracle n)) in Ef.
    exact (NL.VC.GS.V0.vs_compare _ _ _ (NL.VC.GS.V0.vsound_all wfΣ hInj hNorm translated oracle Q' n)
      Γ Γv tA s' s t1 t2 vA v1 v2 hv htA hs ht1A ht2A hhA hh1 hh2 Ef).
Qed.

End Verdict.

(** ** 4. The eager instance ([vp_delta = true]): [Q := ValueTree.to_vg P]

    The same transfer for the eager engine: an eager program is a
    [VGInstance] program at δ on ([ValueTree.to_vg]); its witnesses are
    [rwit] at [to_vg P] ([ValueReduct.EagerValueReduct.wit]), its held terms
    are [VGInstance.vholds] at [to_vg P] ([ValueEager.EagerValueM.holds_def],
    by computation), and the fuelled block is [ValueTreeEager]'s ([TE],
    [eager_ops_agree]).  [erefuel] is [refuel] for eager programs (the
    root discharges it from the eager load as [refuel_of_load] does from
    the lazy one). *)

Module TE := ValueTreeEager.TE.
Module NE := ValueTreeEager.NE.

Definition erefuel (P : ValueInstance.vprog) : Prop :=
  forall N0, exists P', N0 <= ValueInstance.vp_fuel P' /\ strip_eager P' = strip_eager P /\
    LazyEngine.reduce_front (ValueInstance.vp_fuel P') (ValueInstance.vp_decls P') (ValueInstance.vp_ctx P')
      (ValueInstance.vp_goal P') = Some (ValueInstance.vp_P P').

Lemma transfer_fuel_eager {P} : erefuel P -> forall U oracle m c v,
  graph ebody (Cdr U oracle m (strip_eager P) c) v ->
  exists P' n, strip_eager P' = strip_eager P /\
    LazyEngine.reduce_front (ValueInstance.vp_fuel P') (ValueInstance.vp_decls P') (ValueInstance.vp_ctx P')
      (ValueInstance.vp_goal P') = Some (ValueInstance.vp_P P') /\
    3 <= ValueInstance.vp_fuel P' /\
    PartialLazyFuel.f_fuel ebody ebot (ValueInstance.vp_fuel P') n (Cdr U oracle m (strip_eager P') c) = v.
Proof.
  intros Hr U oracle m c v h. destruct (PartialLazyFuel.graph_fuel_exact ebody ebot _ _ h) as [N0 HN0].
  destruct (Hr (Nat.max N0 3)) as (P' & hle & E & R). exists P', N0.
  split; [exact E|]. split; [exact R|]. split; [lia|]. rewrite E. apply HN0; lia.
Qed.

(** The root discharge of [erefuel] (as [refuel_of_load]). *)
Theorem erefuel_of_load decls Γ ts P vs : graph ebody (Cload true decls Γ ts) (Some (P, vs)) ->
  exists Pe, strip_eager Pe = P /\ erefuel Pe.
Proof.
  intros h. destruct (PartialLazyFuel.graph_fuel_exact ebody ebot _ _ h) as [N0 HN0].
  assert (L : forall N, N0 <= N -> 3 <= N -> exists Pe, strip_eager Pe = P /\ ValueInstance.vp_fuel Pe = N /\
      LazyEngine.reduce_front (ValueInstance.vp_fuel Pe) (ValueInstance.vp_decls Pe) (ValueInstance.vp_ctx Pe)
        (ValueInstance.vp_goal Pe) = Some (ValueInstance.vp_P Pe)).
  { intros N h1 h3. pose proof (ValueTreeEager.eager_load_some N decls Γ ts _ h3 (HN0 N N h1 h1)) as e.
    destruct (ValueEager.EagerValueOperations.load N decls Γ ts) as [[Pe vs']|] eqn:el; [|discriminate].
    injection e as eP _.
    destruct (ValueInstance.vload_inv _ _ _ _ _ _ el) as (P0 & R & -> & _).
    exists (ValueInstance.mkvprog P0 decls Γ N (goal_of ts)). split; [exact eP|]. split; [reflexivity|exact R]. }
  destruct (L (Nat.max N0 3) ltac:(lia) ltac:(lia)) as (Pe & eP & _ & _).
  exists Pe. split; [exact eP|].
  intros N1. destruct (L (Nat.max (Nat.max N0 3) N1) ltac:(lia) ltac:(lia)) as (P' & eP' & fP' & R').
  exists P'. split; [lia|]. split; [congruence|exact R'].
Qed.

Section SimE.
Context (P' : ValueInstance.vprog) (H3 : 3 <= ValueInstance.vp_fuel P')
  (U : TemplateConversion.template_universe_comparison) (oracle : kername + nat -> kername + nat -> bool).
Local Abbreviation N := (ValueInstance.vp_fuel P').

Lemma age : TE.ops_agree ebody otree strip_eager N P'.
Proof. exact (ValueTreeEager.eager_ops_agree N P' H3 eq_refl). Qed.

Lemma sim1e n : TE.S1.Rsim strip_eager U oracle true P' n (PartialLazyFuel.f_fuel ebody ebot N n).
Proof.
  exact (TE.S1.driver_sim ebody otree strip_eager N U oracle true P' age (fun _ => eq_refl)
    (TE.guard1_eq ebody otree strip_eager N U oracle P' age (fun _ => eq_refl)) n).
Qed.

Lemma sim0e n : TE.S0.Rsim strip_eager U oracle false P' n (PartialLazyFuel.f_fuel ebody ebot N n).
Proof.
  exact (TE.S0.driver_sim ebody otree strip_eager N U oracle false P' age (fun _ => eq_refl)
    (fun n0 Γv A B => TE.guard0_eq ebody otree strip_eager N U oracle P' age n0 _ Γv A B) n).
Qed.

End SimE.

Section VerdictE.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.
Context {hH : LazyHeads Σ}.
Local Abbreviation wit := (rwit (Σ := Σ) (declarations := declarations)).
Local Abbreviation universes := (TemplateConversion.template_universes Σ).

Variables (Pe : ValueInstance.vprog) (Hr : erefuel Pe).
Local Abbreviation Q := (ValueTree.to_vg Pe).

Lemma erefuel_strip {P'} : strip_eager P' = strip_eager Pe -> strip_lazy (ValueTree.to_vg P') = strip_lazy Q.
Proof. exact (fun e => e). Qed.

(** [ctx_rel] at [to_vg P'] gives the eager driver's context invariant. *)
Lemma vctx_of_rel_e {P' Γv Γ} : ValueTreeDomain.ctx_rel (Σ := Σ) (declarations := declarations) (ValueTree.to_vg P') (wit (ValueTree.to_vg P')) Γv Γ ->
  ValueEager.EagerValueM.ctx_ok declarations P' Γ /\ #|Γv| = #|Γ| /\
  (forall i v decl, nth_error Γv i = Some v -> nth_error Γ i = Some decl ->
    ∥ ∑ U s, @ValueEager.EagerValueM.holds cf _ Σ declarations P' Γ v U ×
      cumulSpec0 typing Σ Γ Conv (lift0 (S i) decl.(decl_type)) U (tSort s) ∥).
Proof.
  intros hr. destruct (vctx_of_rel HS hNorm hr) as (hc & hl & hw).
  split; [exact hc|]. split; [exact hl|]. intros i v decl e1 e2.
  destruct (hw i v decl e1 e2) as [(U0 & s & hh & c)].
  rewrite ValueLazyD.LazyValueMD.holds_def in hh.
  constructor. exists U0, s. rewrite ValueEager.EagerValueM.holds_def. exact (hh, c).
Qed.

Theorem vtypes_eager oracle : ValueTreeDomain.H_vtypes_spec (Σ := Σ) (declarations := declarations) Q (wit Q) universes oracle.
Proof.
  intros m Γv Γ A B rA rB T hc hA hB hT h.
  destruct (transfer_fuel_eager Hr _ oracle m _ _ h) as (P' & n & E & R & H3 & Ef).
  pose proof (refuel_wit Q (ValueTree.to_vg P') (erefuel_strip E) R _ _ _ hA) as hA'.
  pose proof (refuel_wit Q (ValueTree.to_vg P') (erefuel_strip E) R _ _ _ hB) as hB'.
  pose proof (vctx_of_rel_e (refuel_rel Q (ValueTree.to_vg P') (erefuel_strip E) R _ _ hc)) as hv.
  destruct (rwit_typed hB') as [(TB & hTB)].
  destruct (holds_of_rwit_at HS hNorm hA' hT) as (tA & hhA & [htA] & [cA]).
  destruct (holds_of_rwit_at HS hNorm hB' hTB) as (tB & hhB & [htB] & [cB]).
  change (VGInstance.vholds Σ declarations (ValueTree.to_vg P') Γ A tA) with (ValueInstance.vholds Σ declarations P' Γ A tA) in hhA.
  change (VGInstance.vholds Σ declarations (ValueTree.to_vg P') Γ B tB) with (ValueInstance.vholds Σ declarations P' Γ B tB) in hhB.
  rewrite <- ValueEager.EagerValueM.holds_def in hhA, hhB.
  enough (C : ∥ cumulSpec0 typing Σ Γ Conv tA tB T ∥) by (destruct C as [C]; constructor; exact (conv_back HS cA cB C)).
  destruct m.
  - rewrite (TE.S1.s_types _ _ _ _ _ _ _ (sim1e P' H3 universes oracle n)) in Ef.
    exact (NE.V.vs_types _ _ _ (NE.V.vsound_all (wfΣ HS) (hInj HS) hNorm (translated HS) oracle P' n)
      Γ Γv tA tB T TB A B hv htA htB hhA hhB Ef).
  - rewrite (TE.S0.s_types _ _ _ _ _ _ _ (sim0e P' H3 universes oracle n)) in Ef.
    exact (NE.VC.GS.V0.vs_types _ _ _ (NE.VC.GS.V0.vsound_all (wfΣ HS) (hInj HS) hNorm (translated HS) oracle P' n)
      Γ Γv tA tB T TB A B hv htA htB hhA hhB Ef).
Qed.

Theorem vcompare_eager oracle : ValueTreeDomain.H_vcompare_spec (Σ := Σ) (declarations := declarations) Q (wit Q) universes oracle.
Proof.
  intros m Γv Γ vA s v1 v2 rA s' r1 r2 hc hA hAs hs h1 h2 ht1 ht2 h.
  destruct (transfer_fuel_eager Hr _ oracle m _ _ h) as (P' & n & E & R & H3 & Ef).
  pose proof (refuel_wit Q (ValueTree.to_vg P') (erefuel_strip E) R _ _ _ hA) as hA'.
  pose proof (refuel_wit Q (ValueTree.to_vg P') (erefuel_strip E) R _ _ _ h1) as h1'.
  pose proof (refuel_wit Q (ValueTree.to_vg P') (erefuel_strip E) R _ _ _ h2) as h2'.
  pose proof (vctx_of_rel_e (refuel_rel Q (ValueTree.to_vg P') (erefuel_strip E) R _ _ hc)) as hv.
  destruct (holds_of_rwit_at HS hNorm hA' hAs) as (tA & hhA & [htA] & [cA]).
  destruct (holds_of_rwit_at HS hNorm h1' ht1) as (t1 & hh1 & [ht1'] & [c1]).
  destruct (holds_of_rwit_at HS hNorm h2' ht2) as (t2 & hh2 & [ht2'] & [c2]).
  pose proof (type_Cumul _ _ _ _ _ _ ht1' htA cA) as ht1A. pose proof (type_Cumul _ _ _ _ _ _ ht2' htA cA) as ht2A.
  change (VGInstance.vholds Σ declarations (ValueTree.to_vg P') Γ vA tA) with (ValueInstance.vholds Σ declarations P' Γ vA tA) in hhA.
  change (VGInstance.vholds Σ declarations (ValueTree.to_vg P') Γ v1 t1) with (ValueInstance.vholds Σ declarations P' Γ v1 t1) in hh1.
  change (VGInstance.vholds Σ declarations (ValueTree.to_vg P') Γ v2 t2) with (ValueInstance.vholds Σ declarations P' Γ v2 t2) in hh2.
  rewrite <- ValueEager.EagerValueM.holds_def in hhA, hh1, hh2.
  enough (C : ∥ cumulSpec0 typing Σ Γ Conv t1 t2 tA ∥).
  { destruct C as [C]. constructor. refine (conv_back HS c1 c2 _).
    exact (ValueOrigin.conv_at (wfΣ HS) Γ ht1' (cumul_Refl typing Σ Γ Conv t1 tA ht1A) C). }
  destruct m.
  - rewrite (TE.S1.s_compare _ _ _ _ _ _ _ (sim1e P' H3 universes oracle n)) in Ef.
    exact (NE.V.vs_compare _ _ _ (NE.V.vsound_all (wfΣ HS) (hInj HS) hNorm (translated HS) oracle P' n)
      Γ Γv tA s' s t1 t2 vA v1 v2 hv htA hs ht1A ht2A hhA hh1 hh2 Ef).
  - rewrite (TE.S0.s_compare _ _ _ _ _ _ _ (sim0e P' H3 universes oracle n)) in Ef.
    exact (NE.VC.GS.V0.vs_compare _ _ _ (NE.VC.GS.V0.vsound_all (wfΣ HS) (hInj HS) hNorm (translated HS) oracle P' n)
      Γ Γv tA s' s t1 t2 vA v1 v2 hv htA hs ht1A ht2A hhA hh1 hh2 Ef).
Qed.

End VerdictE.
