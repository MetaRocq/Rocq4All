(* Distributed under the terms of the MIT license. *)
(** * VGLoadTotal.v — flag-generic copy of ValueLoadTotal.v: [load_total] for the instance's [whnf] with the
    cofixpoint step ([VGWhnf.vwhnfc]), at either δ

    [VGSteps.load_total] gives, from some fuel on, the loading and the
    forcing of every goal.  The loop of [vwhnfc] then runs, at the
    program's fuel, a chain of cofixpoint steps.  The chain does not depend
    on the fuel: every forced value's readback is the code of a reduct of
    the previous term ([rep_of_ired_a]), and a readback, once defined, is
    the same at every bigger fuel ([eval_mono], [trbw_mono]).  So well-founded
    induction on [SN] (transitive closure: a step is a reduction followed
    by one [red1a] step, [tcredex_red1t]) bounds, at once, the halting
    heights of the thunks forced along the chain ([eval_halts_c] on
    [sn_cred_code], as [ValueSteps.load_total]) and the chain's length. *)

From Stdlib Require Import List Arith Lia Relations Transitive_Closure.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono
  ILLazyTerm ILLazyTermInst.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontOk LazyReflect LazyReadback LazyReadbackFacts LazyReadbackTrans
  LazyFrontFacts LazyFrontEnv LazyFrontTotal LazyEngineProofs LazyEngine LazyEngineTyped ValueDepth.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization ValueRep ValueOrigin
  Red1aMeta ValueCofix VGInstance VGOps.
From MetaRocq.Lazy Require VGView.
From MetaRocq.Lazy Require Import VGWhnf VGSteps.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ILLazyMachine.

(** The forcing of a thunk is monotone in the fuel of its creation. *)
Lemma force_mono F a b P0 c : a <= b -> ILLazyMono.tle (force_val (vthunk F a P0 c)) (force_val (vthunk F b P0 c)).
Proof.
  intros H. unfold vthunk. cbn [force_val]. rewrite !Thunk.Thunk.force_delay. unfold whnf.
  apply ILLazyMono.tle_force_val, ILLazyMono.eval_mono; [exact H|exact (gtle_link F a b P0 H)|constructor|constructor].
Qed.

Section Chain.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis sn : EngineSpec.SN Σ.
Local Abbreviation lvl := (LazyFront.front_level declarations).
Variables (delta : bool) (Γ : context) (g : Ast.term) (P0 : LazyFront.lazy_prog) (n1 : nat).
Hypothesis wfΓ : wf_local Σ Γ.
Hypothesis Hfront : forall n, n1 <= n -> LazyEngine.reduce_front n declarations (trans_local Γ) g = Some P0.

Local Notation Pn n := (mkvprog P0 declarations (trans_local Γ) n g delta).
(** The machine flags, the same at every fuel. *)
Local Abbreviation Fm := (if delta then LazyFront.lp_F P0 else nodelta (LazyFront.lp_F P0)).
Local Abbreviation LL := (vL (Pn n1) #|Γ|).
Local Abbreviation cn u := (ValueOrigin.canon (decls := declarations) (vtbd (Pn n1) #|Γ|) (trans u)).
Local Abbreviation ng := (LazyFront.lp_ng P0).
Local Abbreviation ngi := (LazyFront.lp_ngi P0).

Lemma ctx_n n : n1 <= n -> vctx_ok declarations (Pn n) Γ.
Proof.
  intros H. split; [reflexivity|]. split; [exact (Hfront n H)|]. exists Γ, []. split; [reflexivity|]. split; [reflexivity|constructor].
Qed.

(** The atoms of the strict code of a typed term are global slots. *)
Lemma canon_atoms u A : typing Σ Γ u A -> Forall LL (LazyFront.leaves_at lvl declarations 0 (trans u)) ->
  Forall (fun x => GIdx.gidx_to_nat x < ng) (IL.atoms_of (cn u)).
Proof.
  intros hu HL. pose proof (ctx_n n1 (le_n _)) as Hc.
  destruct (tables_facts HS (Pn n1) Γ Hc wfΓ) as (HB & _).
  destruct (typed_frag HS (Pn n1) Γ u A Hc hu) as [_ Hf].
  pose proof (f_ng (Pn n1) (Hfront n1 (le_n _))) as Hng. cbn [vp_P] in Hng.
  assert (Hk : #|Γ| - #|trans_local Γ| = 0) by (unfold trans_local; rewrite length_map; lia).
  assert (HLO : Forall (LazyFrontTotal.LOK (vtbd (Pn n1) #|Γ|) (fun x => GIdx.gidx_to_nat x < ng)) (LazyFront.leaves_at lvl declarations 0 (trans u))).
  { apply Forall_forall. intros l Hl. pose proof (proj1 (Forall_forall _ _) HL l Hl) as Hl'.
    pose proof (HB l Hl') as Hnb.
    unfold vL in Hl'. unfold vtbd. cbn [vp_ctx vp_P] in Hl' |- *. rewrite Hk in Hl' |- *.
    destruct l as [a| | | | |]; cbn [LazyFrontTotal.LOK]; auto.
    destruct a as [j| | | | |]; cbn [ValueDepth.L_at ValueDepth.tb_at LazyFront.tb_atom] in Hl' |- *;
      try (apply Hng; exact Hl').
    destruct Hl' as [Hl'|[_ Hl']]; [lia|]. apply Hng. exact Hl'. }
  destruct (LazyFrontTotal.code_ok declarations (vtbd (Pn n1) #|Γ|) (fun x => GIdx.gidx_to_nat x < ng) lvl LazyFront.strict_policy (trans u) 0 HLO Hf)
    as (_ & _ & Ha).
  apply Forall_forall. exact Ha.
Qed.

(** The strict code of a typed term halts from some fuel on. *)
Lemma halt u A : typing Σ Γ u A -> Forall LL (LazyFront.leaves_at lvl declarations 0 (trans u)) ->
  exists h, forall n, h <= n ->
    whnf Fm (LazyFront.lp_mr P0) n (vlink Fm n P0) (cn u) [] <> Tbot.
Proof.
  intros hu HL. pose proof HS as (wfΣ & hInj & translated).
  pose proof (ctx_n n1 (le_n _)) as Hc.
  destruct (inst_at HS (Pn n1) Γ Hc wfΓ) as [FO Emr]. cbn [vp_P] in FO, Emr.
  pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  pose proof (LazyReflect.sn_cred_code declarations (trans_local Γ) lvl _ _ _ _ _ FH LazyFront.strict_policy (trans u)
      (Normalization.acc_red1t wfΣ hInj translated sn Γ u A hu)
      (LazyFrontOk.pfrag_rfrag _ _ (LazyEngineTyped.pfrag_trans wfΣ Γ u A hu declarations translated)) HL) as HA.
  rewrite <- Emr in HA.
  destruct (canon_scoped HS (Pn n1) Γ u A Hc hu HL) as [Hcl Hfx].
  pose proof (f_FF (Pn n1) (Hfront n1 (le_n _))) as FF. cbn [vp_P vp_ctx vp_goal vp_decls] in FF.
  (* the machine's flags, below the program's (as [VGSteps.load_total]) *)
  assert (HF' : flags_le Fm (LazyFront.lp_F P0)) by (destruct delta; [apply flags_le_refl|apply nodelta_le]).
  assert (Hgc : forall g, ILRed.f_delta Fm g = true -> IL.strip (LazyFront.lp_gcode P0 g) = LazyFront.lp_glob P0 g /\
                  IL.iscoped (GIdx.gidx_of_nat (LazyFront.lp_ng P0)) 0 (LazyFront.lp_gcode P0 g) = true).
  { intros g0 Hg. exact (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF g0 (proj1 (proj2 (proj2 (proj2 (proj2 HF')))) g0 Hg)). }
  assert (Hgb : ILRed.glob_below Fm (LazyFront.lp_glob P0)).
  { intros g0 Hg. exact (LazyFrontFacts.fo_glob_below _ _ _ _ FF g0 (proj1 (proj2 (proj2 (proj2 (proj2 HF')))) g0 Hg)). }
  assert (HA' : forall T0, Acc (fun u v => ILRed.cred (ILMachine.mr_rd (LazyFront.lp_mr P0)) (LazyFront.lp_glob P0) (LazyFront.lp_F P0) v u) T0 ->
                 Acc (fun u v => ILRed.cred (ILMachine.mr_rd (LazyFront.lp_mr P0)) (LazyFront.lp_glob P0) Fm v u) T0).
  { intros T0 HT0. induction HT0 as [x _ IH]. constructor. intros y Hy. apply IH.
    exact (cred_mono_flags _ _ _ _ HF' _ _ Hy). }
  apply HA' in HA.
  destruct (ILLazyTermInst.eval_halts_c Fm (ILRed.f_delta Fm) (LazyFront.lp_mr P0) (LazyFront.lp_gcode P0)
      (LazyFront.lp_glob P0) (LazyFront.lp_ng P0) Hgc
      Hgb (fun g h => h) _ HA (LazyFront.lp_ng P0) (cn u) eq_refl
      Hcl Hfx (canon_atoms u A hu HL)) as [h Hh].
  exists h. intros n Hn. exact (proj1 (Hh n n Hn Hn)).
Qed.

Lemma force_c n c : force_val (vthunkc (Pn n) c) = whnf Fm (LazyFront.lp_mr P0) n (vlink Fm n P0) c [].
Proof. rewrite vthunkc_eq. unfold vthunk. cbn [force_val vp_fuel vp_P]. rewrite Thunk.Thunk.force_delay. reflexivity. Qed.

(** The readback of a forced strict code: the code of a reduct. *)
Lemma readback_at u A a : typing Σ Γ u A -> Forall LL (LazyFront.leaves_at lvl declarations 0 (trans u)) -> n1 <= a ->
  is_bot (force_val (vthunkc (Pn a) (cn u))) = false ->
  ∥ ∑ u', (LazyReadback.trbw (force_val (vthunkc (Pn a) (cn u))) = Some (cn u')) × reds_a Σ Γ u u' × typing Σ Γ u' A ×
     Forall LL (LazyFront.leaves_at lvl declarations 0 (trans u')) ∥.
Proof.
  intros hu HL Ha Hb. pose proof HS as (wfΣ & hInj & translated).
  pose proof (ctx_n a Ha) as Hc.
  destruct (canon_scoped HS (Pn a) Γ u A Hc hu HL) as [Hcl Hfx].
  destruct (inst_at HS (Pn a) Γ Hc wfΓ) as [FO Emr].
  pose proof (f_FF (Pn a) (Hfront a Ha)) as FF.
  rewrite force_c in Hb |- *.
  pose proof (ILLazySound.is_bot_false _ Hb) as Hne.
  destruct (ILLazySound.whnf_sound _ _ _ _ _ (vF_ired _ _ _) _ _ _ [] (f_vlink (Pn a) (Hfront a Ha) a) (Forall_nil _) Hcl Hfx Hne)
    as (Hw & _ & Hdw).
  destruct (Hdw [] ILLazyDecode.tds_nil) as (U & HdU & HR).
  replace (ILDecode.dsubst [] 0 (ValueOrigin.canon (decls := declarations) (vtbd (Pn a) #|Γ|) (trans u)))
    with (ValueOrigin.canon (decls := declarations) (vtbd (Pn a) #|Γ|) (trans u)) in HR
    by (unfold ILDecode.dsubst; rewrite IL.isubst_nil; symmetry;
        exact (canon_strip (decls := declarations) (vtbd (Pn a) #|Γ|) LazyFront.strict_policy (trans u))).
  rewrite Emr in HR.
  destruct (rep_of_ired_a' wfΣ hInj translated Γ _ _ _ _ _ _ _ FO Emr (vp_delta (Pn a)) hu HL Hw HdU HR)
    as (x & Hx & [(u' & -> & _ & r & hu' & HL' & _)]).
  constructor. exists u'. split; [exact Hx|]. split; [exact r|]. split; [exact hu'|exact HL'].
Qed.

(** Totality from a forced strict code: it halts, and so does the loop. *)
Definition Qf (u : term) : Prop :=
  exists h, forall n, h <= n -> is_bot (force_val (vthunkc (Pn n) (cn u))) = false /\
    forall k, h <= k -> vloop k (Pn n) (force_val (vthunkc (Pn n) (cn u))) <> None.

(** One step of the loop from a value whose readback is the code of [u]. *)
Lemma step_total u A : typing Σ Γ u A -> Forall LL (LazyFront.leaves_at lvl declarations 0 (trans u)) ->
  (forall u1, red1a Σ Γ u u1 -> typing Σ Γ u1 A -> Forall LL (LazyFront.leaves_at lvl declarations 0 (trans u1)) -> Qf u1) ->
  exists h, forall n k w, h <= n -> h <= k -> LazyReadback.trbw w = Some (cn u) -> vloop k (Pn n) w <> None.
Proof.
  intros hu HL IH. pose proof HS as (wfΣ & hInj & translated).
  assert (Ec : forall n, n1 <= n -> credex (LazyFront.lp_tb P0) ngi (cn u) =
     option_map (LazyFront.trans_at declarations (vtbd (Pn n1) #|Γ|) lvl LazyFront.strict_policy 0) (tcredex declarations (trans u)))
    by (intros n Hn; exact (credex_canon HS (Pn n) Γ u A (ctx_n n Hn) hu HL)).
  destruct (tcredex declarations (trans u)) as [T1|] eqn:Et.
  - pose proof (tcredex_red1t declarations (trans_local Γ) _ _ Et) as step.
    destruct (red1t_origin wfΣ hInj translated hu step) as (u1 & Eu1 & r1 & hu1).
    assert (HL1 : Forall LL (LazyFront.leaves_at lvl declarations 0 (trans u1))).
    { rewrite Eu1. exact (tcredex_leaves declarations lvl _ _ _ HL Et). }
    destruct (IH u1 r1 hu1 HL1) as [h2 H2].
    exists (S (Nat.max h2 n1)). intros n k w Hn Hk Hx. destruct k as [|k]; [lia|].
    cbn [vloop]. rewrite vstep_eq. unfold vstep_rb. rewrite Hx. cbn [vp_P]. cbv zeta in Ec, H2 |- *. rewrite (Ec n ltac:(lia)). cbn [option_map].
    assert (Ecode : LazyFront.trans_at declarations (vtbd (Pn n1) #|Γ|) lvl LazyFront.strict_policy 0 T1 = cn u1)
      by (rewrite <- Eu1; reflexivity).
    cbv zeta in Ecode. rewrite Ecode. destruct (H2 n ltac:(lia)) as [Hb Hl].
    cbv zeta. rewrite Hb. apply Hl. lia.
  - exists (S n1). intros n k w Hn Hk Hx. destruct k as [|k]; [lia|].
    cbn [vloop]. rewrite vstep_eq. unfold vstep_rb. rewrite Hx. cbn [vp_P]. cbv zeta in Ec |- *. rewrite (Ec n ltac:(lia)). cbn [option_map]. discriminate.
Qed.

Lemma reds_ct {x y z} : reds_a Σ Γ x y ->
  clos_trans _ (fun a b => ∥ red1a Σ Γ b a ∥) z y -> clos_trans _ (fun a b => ∥ red1a Σ Γ b a ∥) z x.
Proof.
  induction 1 as [|t u w r _ IH]; intros H; [exact H|].
  eapply t_trans; [exact (IH H)|]. apply t_step. constructor. exact r.
Qed.

Lemma loop_total : forall u A, typing Σ Γ u A -> Forall LL (LazyFront.leaves_at lvl declarations 0 (trans u)) -> Qf u.
Proof.
  intros u A hu. pose proof (Acc_clos_trans _ _ _ (sn Γ u A hu)) as acc. revert A hu.
  induction acc as [u _ IH]. intros A hu HL.
  destruct (halt u A hu HL) as [h1 H1].
  assert (Hb : forall n, h1 <= n -> is_bot (force_val (vthunkc (Pn n) (cn u))) = false).
  { intros n Hn. rewrite force_c. apply ILLazyTerm.is_bot_false. exact (H1 n Hn). }
  set (a := Nat.max h1 n1).
  destruct (readback_at u A a hu HL ltac:(lia) (Hb a ltac:(lia))) as [(u' & Hx & r & hu' & HL')].
  destruct (step_total u' A hu' HL'
    (fun u1 r1 hu1 HL1 => IH u1 (reds_ct r (t_step _ _ _ _ (sq r1))) A hu1 HL1)) as [h2 H2].
  exists (Nat.max a h2). intros n Hn. split; [apply Hb; lia|]. intros k Hk.
  apply (H2 n k); [lia|lia|]. apply (LazyReadbackFacts.trbw_mono _ _ _ Hx).
  rewrite !vthunkc_eq. cbn [vp_fuel vp_P vF]. apply force_mono. lia.
Qed.

End Chain.
Section LoadTotal.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.

(** **VL3 for [vwhnfc].** *)
Theorem load_total_c : spec_env (Σ := Σ) (declarations := declarations) -> EngineSpec.SN Σ -> forall delta Γ ts As,
  wf_local Σ Γ -> All2 (fun t A => typing Σ Γ t A) ts As ->
  exists n0, forall n, n0 <= n ->
    exists P vs, vload delta n declarations (trans_local Γ) (map trans ts) = Some (P, vs) /\
      Forall (fun v => exists v', vwhnfc n P v = Some v') vs.
Proof.
  intros HS sn delta Γ ts As wfΓ HT. pose proof HS as (wfΣ & hInj & translated).
  destruct (VGSteps.load_total HS sn delta Γ ts As wfΓ HT) as [m Hm].
  destruct (Hm m (le_n _)) as (Pm & vsm & Em & Hwm).
  destruct (vload_inv _ _ _ _ _ _ _ Em) as (P0 & Er & -> & ->).
  set (g := goal_of (map trans ts)) in *.
  set (Fm := if delta then LazyFront.lp_F P0 else nodelta (LazyFront.lp_F P0)).
  assert (Hfront : forall n, m <= n -> LazyEngine.reduce_front n declarations (trans_local Γ) g = Some P0)
    by (intros n Hn; exact (LazyFrontOk.reduce_front_mono m n _ _ _ P0 Hn Er)).
  pose proof (f_FF (mkvprog P0 declarations (trans_local Γ) m g delta) Er) as FF. cbn [vp_P vp_ctx vp_goal vp_decls] in FF.
  (* every goal: from some fuel on, the loop answers *)
  assert (Hh : Forall (fun t => exists h, forall n, h <= n ->
     exists v', vwhnfc n (mkvprog P0 declarations (trans_local Γ) n g delta) (vthunk Fm n P0 (vcode P0 declarations (trans t))) = Some v') ts).
  { apply (All2_Forall_in _ _ ts As HT). intros t A Ht ht.
    set (vm := vthunk Fm m P0 (vcode P0 declarations (trans t))).
    assert (Ew : exists w0, vwhnf' m (mkvprog P0 declarations (trans_local Γ) m g delta) vm = Some w0).
    { exact (proj1 (Forall_forall _ _) Hwm vm (in_map (fun x => vthunk Fm m P0 (vcode P0 declarations x)) _ _ (in_map trans ts t Ht))). }
    destruct Ew as [w0 Ew].
    pose proof (goal_holds HS delta m Γ g P0 Er t A ht (goal_mem P0 _ ts t FF Ht) (goal_scoped P0 _ ts t FF Ht)) as Hh0.
    destruct (whnf_holds HS m _ Γ t A vm w0 ht Hh0 Ew) as [(u & Hh1 & c & _)].
    pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c)) as hu.
    destruct (held_readback HS _ Γ w0 u A hu Hh1) as [(u0 & x & Hx & -> & _ & _ & hu0 & HL0)].
    destruct (step_total HS delta Γ g P0 m Hfront u0 A hu0 HL0
      (fun u1 _ hu1 HL1 => loop_total HS sn delta Γ g P0 m wfΓ Hfront u1 A hu1 HL1)) as [h2 H2].
    unfold vwhnf', vwhnf in Ew. destruct (is_bot (force_val vm)) eqn:Eb; [discriminate|]. injection Ew as <-.
    exists (Nat.max m h2). intros n Hn.
    pose proof (force_mono Fm m n P0 (vcode P0 declarations (trans t)) ltac:(lia)) as Hle.
    unfold vwhnfc, vwhnf', vwhnf. rewrite (ILLazyMono.tle_is_bot _ _ Hle Eb).
    destruct (vloop (S n) _ _) as [v'|] eqn:El; [eauto|].
    exfalso. refine (H2 n (S n) _ ltac:(lia) ltac:(lia) _ El).
    exact (LazyReadbackFacts.trbw_mono _ _ _ Hx Hle). }
  destruct (heights _ ts Hh) as [h H].
  exists (Nat.max m h). intros n Hn.
  exists (mkvprog P0 declarations (trans_local Γ) n g delta),
    (map (fun t => vthunk Fm n P0 (vcode P0 declarations t)) (map trans ts)).
  split; [rewrite vload_eq; fold g; rewrite (Hfront n ltac:(lia)); reflexivity|].
  rewrite map_map. apply Forall_map. exact (H n ltac:(lia)).
Qed.

End LoadTotal.
