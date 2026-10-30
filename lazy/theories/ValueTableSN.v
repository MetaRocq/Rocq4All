(* Distributed under the terms of the MIT license. *)
(** * ValueTableSN.v — the discharge of [ValueLoadDomain.table_sn] (WP-U7f2c part (3),
      LAZY_URP_NOFUEL.md §2.7 (ii), (v))

    The load's deferred calls evaluate EVERY table atom's δ body (one link
    slot per atom), every goal and every constant type the declaration
    cache suspends, whether the goal reaches them or not.  Their
    [Acc olt_nb] (guard-free, W3-HALT H3a) comes from the strong normalisation of the declaration's OWN universe
    context, transported through instantiation (decision (A')):
    - a constant atom [AConst c u]: its body [b] is typed in
      [(Σ.1, cst_universes cb) ;;; []]; [NormalizationNb.acc_olt_nb_trans_si_SN]
      there gives the code of [(trans b)@[u]] for ANY [u] (no consistency
      is assumed: a projection leaf loads its record at the empty
      instance), at the empty context with the leaves restricted to the
      non-hypothesis ones ([front_hyps_closed]);
    - a hypothesis atom [AHyp j]: its body, lifted, is typed in [Σ ;;; Γ]
      ([All_local_env_nth_error_weaken]); the goal's chain verbatim;
    - a goal: [VGSteps.load_total]'s chain;
    - a constant type [cst_type@[u]] (the cache's only suspensions after
      §2.7 (i)): as a constant body, with the type's typing;
    - (E1: no search to finish; the front end's sweep is a structural walk).
    The hypotheses are SN and [Property1] at EVERY universe context over
    [Σ.1] (§2.7 (iv)). *)

From Stdlib Require Import List Arith Lia PArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICClosedTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningEnvTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode GIdx ILLazyOrd.
From MetaRocq.Lazy Require EngineSpec LazyIndex LazyFront LazyFrontFacts LazyFrontOk LazyFrontEnv LazyReflect
  LazyReadbackTrans LazyEngineImpl LazyEngineTyped LazyFrontWf ValueDepth ValueDeclCache VGDecl VGInject VGInstance
  VGTree VGSteps ValueLoadDomain LazyFrontRaw LazyAstLemmas LazyFrontTotal LazyEngine
  PartialLazy ValueCall ValueTreeEngine NormalizationNb.
From MetaRocq.Lazy Require Import TemplateRed TemplateRedInst OriginSyntactic Normalization.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Module T := Ast.
Module E := Ast.Env.
Import LazyFront.

(** ** 1. The reflection at the empty context, for closed bodies

    [LazyReflect]'s Section hypotheses at the goal's context [Γ] give them
    at the empty context once the hypothesis leaves are dropped: only an
    [AHyp] atom's body reads the context, and the remaining δ bodies (the
    constants') are closed, so their leaves are not hypotheses either. *)

Lemma atom_body_nohyp0 Σ Γ a : (forall j, a <> AHyp j) -> atom_body Σ [] a = atom_body Σ Γ a.
Proof. intros H. destruct a; try reflexivity. exfalso. exact (H j eq_refl). Qed.

Lemma const_nohyp c u : forall j, AConst c u <> AHyp j.
Proof. intros j E. discriminate E. Qed.

Definition nohyp (L : leaf -> Prop) (l : leaf) : Prop := L l /\ forall j, l <> Latom (AHyp j).

Lemma front_hyps_closed Σ (HE : LazyFrontEnv.env_ok Σ) Γ lvl tb rd glob F L :
  LazyReflect.front_hyps Σ Γ lvl tb rd glob F L -> LazyReflect.front_hyps Σ [] lvl tb rd glob F (nohyp L).
Proof.
  intros FH.
  assert (Hn : forall a, nohyp L (Latom a) -> forall j, a <> AHyp j) by (intros a [_ H] j ->; exact (H j eq_refl)).
  split.
  - intros [H _]. exact (LazyReflect.fh_nobad _ _ _ _ _ _ _ _ FH H).
  - intros a Ha. rewrite (atom_body_nohyp0 Σ Γ a (Hn a Ha)). exact (LazyReflect.fh_delta _ _ _ _ _ _ _ _ FH a (proj1 Ha)).
  - intros i b j c [Hi _] [Hj _]. exact (LazyReflect.fh_ind_inj _ _ _ _ _ _ _ _ FH i b j c Hi Hj).
  - intros i k u [H _]. exact (LazyReflect.fh_ctor _ _ _ _ _ _ _ _ FH i k u H).
  - intros p [H _]. exact (LazyReflect.fh_proj _ _ _ _ _ _ _ _ FH p H).
  - intros a v Ha Hv. rewrite (atom_body_nohyp0 Σ Γ a (Hn a Ha)) in Hv.
    exact (LazyReflect.fh_glob _ _ _ _ _ _ _ _ FH a v (proj1 Ha) Hv).
  - intros c u v [H _] Hv. rewrite (atom_body_nohyp0 Σ Γ _ (const_nohyp c u)) in Hv.
    exact (LazyReflect.fh_const_closed _ _ _ _ _ _ _ _ FH c u v H Hv).
  - intros a v Ha Hv. rewrite (atom_body_nohyp0 Σ Γ a (Hn a Ha)) in Hv.
    destruct (LazyReflect.fh_delta_inv _ _ _ _ _ _ _ _ FH a v (proj1 Ha) Hv) as [Hr HL]. split; [exact Hr|].
    assert (Hc : T.closedn 0 v = true).
    { destruct a as [j| |c u|]; cbn in Hv; try discriminate.
      - exfalso. exact (Hn _ Ha j eq_refl).
      - exact (LazyReflect.fh_const_closed _ _ _ _ _ _ _ _ FH c u v (proj1 Ha) Hv). }
    apply Forall_forall. intros l Hl. split; [exact (proj1 (Forall_forall _ _) HL l Hl)|].
    intros j ->. exact (LazyFrontEnv.leaves_closed Σ HE lvl v 0 Hc j Hl).
  - intros ind md id [H _] Hd. exact (LazyReflect.fh_decl _ _ _ _ _ _ _ _ FH ind md id H Hd).
Qed.

Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : forall φ, ∥ Property1 (Σ.1, φ) ∥) (sn : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥)
  {decls : E.global_declarations} (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) decls).

Local Abbreviation lvl := (front_level decls).
Local Abbreviation CRacc P0 T :=
  (Acc (ILLazyOrd.olt_nb (ILMachine.mr_rd (lp_mr P0)) (lp_glob P0) (lp_F P0)) T).

Lemma env_ok_decls : LazyFrontEnv.env_ok decls.
Proof.
  exact (LazyFrontOk.env_front_env_ok _ _ (LazyEngineImpl.front_env wfΣ translated
    (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ translated) [] localenv_nil)).
Qed.

(** Guard-free, at any universe context over [Σ.1] and at any instance
    [u], for a closed term ([NormalizationNb.acc_olt_nb_trans_si_SN]; no
    [consistent_instance_ext] for [u], W3-HALT H3a). *)
Lemma acc_nb_si φ u t A : typing (Σ.1, φ) [] t A ->
  forall lv tb rd glob F L, LazyReflect.front_hyps decls [] lv tb rd glob F L ->
  LazyReflect.rfrag decls (trans t@[u]) = true -> Forall L (leaves_at lv decls 0 (trans t@[u])) ->
  Acc (ILLazyOrd.olt_nb rd glob F) (trans_at decls tb lv strict_policy 0 (trans t@[u])).
Proof.
  intros h lv tb rd glob F L FH Hr HL. destruct (hInj φ) as [hI]. destruct (sn φ) as [s].
  exact (NormalizationNb.acc_olt_nb_trans_si_SN (Σ := (Σ.1, φ)) wfΣ hI translated s u t A h lv tb rd glob F L FH Hr HL).
Qed.

(** At [Σ]'s own universe context, guard-free: [Acc olt_nb] of the code
    ([NormalizationNb.acc_olt_nb_trans_SN], W3-HALT H3a). *)
Lemma acc_nb_self Γ t A : typing Σ Γ t A ->
  forall lv tb rd glob F L, LazyReflect.front_hyps decls (trans_local Γ) lv tb rd glob F L ->
  LazyReflect.rfrag decls (trans t) = true -> Forall L (leaves_at lv decls 0 (trans t)) ->
  Acc (ILLazyOrd.olt_nb rd glob F) (trans_at decls tb lv strict_policy 0 (trans t)).
Proof.
  intros h lv tb rd glob F L FH Hr HL. assert (hI : ∥ Property1 Σ ∥) by (clear - hInj; destruct Σ as [Σ1 φ]; exact (hInj φ)).
  assert (hS : ∥ EngineSpec.SN Σ ∥) by (clear - sn; destruct Σ as [Σ1 φ]; exact (sn φ)).
  destruct hI as [hI]. destruct hS as [s].
  pose proof (NormalizationNb.acc_olt_nb_trans_SN wfΣ hI translated s Γ t A h lv tb rd glob F L FH strict_policy Hr HL) as H.
  rewrite LazyReflect.strip_tr in H. exact H.
Qed.

Lemma acc_nb_self_code Γ t A : typing Σ Γ t A ->
  forall lv tb rd glob F L, LazyReflect.front_hyps decls (trans_local Γ) lv tb rd glob F L ->
  forall π, LazyReflect.rfrag decls (trans t) = true -> Forall L (leaves_at lv decls 0 (trans t)) ->
  Acc (ILLazyOrd.olt_nb rd glob F) (ILDecode.dsubst [] 0 (trans_at decls tb lv π 0 (trans t))).
Proof.
  intros h lv tb rd glob F L FH π Hr HL. assert (hI : ∥ Property1 Σ ∥) by (clear - hInj; destruct Σ as [Σ1 φ]; exact (hInj φ)).
  assert (hS : ∥ EngineSpec.SN Σ ∥) by (clear - sn; destruct Σ as [Σ1 φ]; exact (sn φ)).
  destruct hI as [hI]. destruct hS as [s].
  exact (NormalizationNb.acc_olt_nb_trans_code_SN wfΣ hI translated s Γ t A h lv tb rd glob F L FH π Hr HL).
Qed.

Section Prog.
Variables (Γ : context) (wfΓ : wf_local Σ Γ) (m : nat) (t : T.term) (P0 : lazy_prog).
Hypothesis EF : lazy_front m decls (trans_local Γ) t = Some P0.

Lemma prog_FF : LazyFrontFacts.front_facts decls (trans_local Γ) t P0.
Proof. exact (LazyFrontFacts.lazy_front_facts m decls (trans_local Γ) t P0 EF). Qed.

Lemma prog_FH : LazyReflect.front_hyps decls (trans_local Γ) lvl (lp_tb P0) (lp_rd P0) (lp_glob P0) (lp_F P0)
  (LazyFrontFacts.tbl_mem (lp_lists P0)).
Proof.
  apply (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ (lp_body P0)).
  exact (LazyFrontOk.lazy_front_ok decls (trans_local Γ)
    (LazyEngineImpl.front_env wfΣ translated (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ translated) Γ wfΓ) m t P0 EF).
Qed.

(** (B) Every δ atom of the table: its slot's code is accessible. *)
Theorem delta_sn_nb g : ILRed.f_delta (lp_F P0) g = true -> CRacc P0 (lp_glob P0 g).
Proof.
  intros Hg. pose proof prog_FF as FF. pose proof prog_FH as FH.
  assert (Hlt : GIdx.gidx_to_nat g < lp_ng P0).
  { destruct (Nat.lt_ge_cases (GIdx.gidx_to_nat g) (lp_ng P0)) as [H|H]; [exact H|].
    rewrite (LazyFrontFacts.fo_delta_out _ _ _ _ FF g H) in Hg. discriminate. }
  destruct (LazyFrontFacts.fo_atom_of _ _ _ _ FF g Hlt) as [Hmem Eg].
  set (a := tb_atom_of (lp_tb P0) g) in *. clearbody a.
  pose proof (LazyFrontFacts.fo_delta _ _ _ _ FF a Hmem) as Hd. rewrite Eg, Hg in Hd.
  destruct (atom_body decls (trans_local Γ) a) as [v|] eqn:Hv; [|discriminate].
  rewrite <- Eg, (LazyFrontFacts.fo_glob_atom _ _ _ _ FF a v Hmem Hv).
  destruct (LazyReflect.fh_delta_inv _ _ _ _ _ _ _ _ FH a v Hmem Hv) as [Hr HL].
  pose proof Hv as Hv0.
  destruct a as [j| |c u|]; cbn in Hv; try discriminate.
  - (* a hypothesis: its lifted body is typed in [Σ ;;; Γ] *)
    unfold trans_local in Hv. rewrite nth_error_map in Hv.
    destruct (nth_error Γ j) as [d|] eqn:Ed; cbn in Hv; [|discriminate].
    destruct (decl_body d) as [b|] eqn:Eb; cbn in Hv; [|discriminate]. injection Hv as <-.
    pose proof (PCUICWeakeningTyp.All_local_env_nth_error_weaken wfΣ wfΓ Ed) as Hj.
    destruct Hj as [Hb _]. cbn in Hb. rewrite Eb in Hb. cbn in Hb.
    rewrite (LazyFrontFacts.fo_mr _ _ _ _ FF). rewrite <- tred_trans_lift in Hr, HL |- *.
    exact (acc_nb_self Γ _ _ Hb lvl _ _ _ _ _ FH Hr HL).
  - (* a constant: its body is typed at the constant's own universe context *)
    destruct (lz_lookup decls c) as [[cb'|]|] eqn:El; try discriminate.
    destruct (E.cst_body cb') as [b'|] eqn:Eb'; cbn in Hv; [|discriminate]. injection Hv as <-.
    assert (Hc : tred_constant decls c = Some cb') by (unfold tred_constant; unfold lz_lookup in El; rewrite El; reflexivity).
    destruct (tred_constant_trans translated Hc) as [cb [Hdecl <-]]. cbn in Eb'.
    destruct (cst_body cb) as [b|] eqn:Eb; cbn in Eb'; [|discriminate]. injection Eb' as <-.
    pose proof (PCUICWeakeningEnvTyp.on_declared_constant wfΣ Hdecl) as Hon. destruct Hon as [[Hb _] _].
    cbn in Hb. rewrite Eb in Hb. cbn in Hb.
    rewrite (LazyFrontFacts.fo_mr _ _ _ _ prog_FF), <- tred_trans_subst_instance.
    apply (acc_nb_si _ u b _ Hb lvl _ _ _ _ _ (front_hyps_closed decls env_ok_decls _ _ _ _ _ _ _ FH));
      rewrite tred_trans_subst_instance; [exact Hr|].
    + pose proof (LazyReflect.fh_const_closed _ _ _ _ _ _ _ _ FH c u _ Hmem Hv0) as Hcl.
      apply Forall_forall. intros l Hl. split; [exact (proj1 (Forall_forall _ _) HL l Hl)|].
      intros j ->. exact (LazyFrontEnv.leaves_closed decls env_ok_decls lvl _ 0 Hcl j Hl).
Qed.

(** (C) A constant's type at any instance, the code the declaration cache
    suspends for it when its guard passes. *)
Theorem const_type_sn c u cb' : tred_constant decls c = Some cb' ->
  ValueLoadDomain.dc_guard decls P0 0 (subst_instance u cb'.(E.cst_type)) = true ->
  CRacc P0 (ILDecode.dsubst [] 0 (ValueLoadDomain.dc_code decls P0 0 (subst_instance u cb'.(E.cst_type)))).
Proof.
  intros Hc Hg. pose proof prog_FH as FH.
  destruct (tred_constant_trans translated Hc) as [cb [Hdecl <-]].
  change (E.cst_type (trans_constant_body cb)) with (trans (cst_type cb)) in *.
  pose proof (PCUICWeakeningEnvTyp.on_declared_constant wfΣ Hdecl) as Hon. destruct Hon as [[_ [s [Hs _]]] _].
  cbn in Hs.
  assert (Hcl : T.closedn 0 (subst_instance u (trans (cst_type cb))) = true).
  { rewrite LazyAstLemmas.closedn_subst_instance. apply LazyFrontWf.closedn_trans.
    exact (@subject_closed _ _ _ (Σ.1, cst_universes cb) wfΣ _ _ _ Hs). }
  unfold ValueLoadDomain.dc_code, ILDecode.dsubst. rewrite IL.isubst_nil. rewrite LazyReflect.strip_tr.
  rewrite (ValueDepth.tr_closed_agree decls env_ok_decls _ _ (ValueDepth.tb_at_agree _ _ 0) lvl strict_policy _ 0 Hcl).
  unfold ValueLoadDomain.dc_guard in Hg. apply andb_prop in Hg as [Hm _]. fold lvl in Hm.
  rewrite (LazyFrontFacts.fo_mr _ _ _ _ prog_FF), <- tred_trans_subst_instance.
  apply (acc_nb_si _ u _ _ Hs lvl _ _ _ _ _ (front_hyps_closed decls env_ok_decls _ _ _ _ _ _ _ FH));
    rewrite tred_trans_subst_instance.
  - apply LazyFrontOk.pfrag_rfrag. rewrite LazyFrontRaw.pfrag_si.
    exact (LazyEngineTyped.pfrag_typed wfΣ translated _ [] _ _ Hs).
  - apply Forall_forall. intros l Hl. rewrite forallb_forall in Hm. specialize (Hm l Hl).
    split; [|exact (ValueDeclCache.memb0_NH _ _ Hm)].
    pose proof (VGInject.memb_at_sound P0 0 l (VGDecl.memb0_at P0 0 l Hm)) as H.
    destruct l as [[j| | |]| | | | |]; cbn in H |- *; try exact H. discriminate Hm.
Qed.

(** The atoms of that code are table slots. *)
Theorem const_type_atoms c u cb' : tred_constant decls c = Some cb' ->
  ValueLoadDomain.dc_guard decls P0 0 (subst_instance u cb'.(E.cst_type)) = true ->
  Forall (fun g => GIdx.gidx_to_nat g < lp_ng P0)
    (IL.atoms_of (ValueLoadDomain.dc_code decls P0 0 (subst_instance u cb'.(E.cst_type)))).
Proof.
  intros Hc Hg. pose proof prog_FF as FF.
  destruct (tred_constant_trans translated Hc) as [cb [Hdecl <-]].
  change (E.cst_type (trans_constant_body cb)) with (trans (cst_type cb)) in *.
  pose proof (PCUICWeakeningEnvTyp.on_declared_constant wfΣ Hdecl) as Hon. destruct Hon as [[_ [s [Hs _]]] _].
  cbn in Hs.
  set (T0 := subst_instance u (trans (cst_type cb))) in *.
  assert (Hcl : T.closedn 0 T0 = true).
  { unfold T0. rewrite LazyAstLemmas.closedn_subst_instance. apply LazyFrontWf.closedn_trans.
    exact (@subject_closed _ _ _ (Σ.1, cst_universes cb) wfΣ _ _ _ Hs). }
  assert (pf : LazyFrontOk.pfrag decls T0 = true).
  { unfold T0. rewrite LazyFrontRaw.pfrag_si. exact (LazyEngineTyped.pfrag_typed wfΣ translated _ [] _ _ Hs). }
  unfold ValueLoadDomain.dc_code.
  rewrite (ValueDepth.tr_closed_agree decls env_ok_decls _ _ (ValueDepth.tb_at_agree _ _ 0) lvl strict_policy _ 0 Hcl).
  unfold ValueLoadDomain.dc_guard in Hg. apply andb_prop in Hg as [Hm _]. fold lvl in Hm.
  assert (HLO : Forall (LazyFrontTotal.LOK (lp_tb P0) (fun g => GIdx.gidx_to_nat g < lp_ng P0)) (leaves_at lvl decls 0 T0)).
  { apply Forall_forall. intros l Hl. rewrite forallb_forall in Hm. specialize (Hm l Hl).
    pose proof (VGInject.memb_at_sound P0 0 l (VGDecl.memb0_at P0 0 l Hm)) as Hmem.
    destruct l as [[j| | |]| | | | |]; cbn in Hmem |- *; try exact I; try discriminate Hm;
      exact (LazyFrontFacts.fo_atom_lt _ _ _ _ FF _ Hmem). }
  pose proof (LazyFrontTotal.code_ok decls (lp_tb P0) (fun g => GIdx.gidx_to_nat g < lp_ng P0) lvl strict_policy
            T0 0 HLO ((LazyFrontEnv.syn_fixok decls env_ok_decls lvl T0 (LazyFrontOk.pfrag_tsyn _ _ pf)
                             (LazyFrontEnv.below_top decls T0)))) as H.
  apply Forall_forall. exact (proj2 (proj2 H)).
Qed.

End Prog.

(** (G) The goals. *)
Theorem goals_sn Γ (wfΓ : wf_local Σ Γ) m P0 ts As :
  lazy_front m decls (trans_local Γ) (VGInstance.goal_of (map trans ts)) = Some P0 ->
  All2 (fun t A => typing Σ Γ t A) ts As ->
  forall x, In x (map trans ts) -> CRacc P0 (ILDecode.dsubst [] 0 (VGInstance.vcode P0 decls x)).
Proof.
  intros EF HT x Hx. apply in_map_iff in Hx as (y & <- & Hy).
  pose proof (prog_FF _ _ _ _ EF) as FF. pose proof (prog_FH _ wfΓ _ _ _ EF) as FH.
  assert (Hty : exists A, ∥ typing Σ Γ y A ∥).
  { clear - HT Hy. induction HT as [|t A ts As ht _ IH]; [destruct Hy|].
    destruct Hy as [<-|Hy]; [exists A; exact (sq ht)|exact (IH Hy)]. }
  destruct Hty as [A [hy]].
  pose proof (acc_nb_self_code Γ y A hy lvl _ _ _ _ _ FH lazy_policy
    (LazyFrontOk.pfrag_rfrag _ _ (LazyEngineTyped.pfrag_agree wfΣ Γ y A hy decls translated))
    (VGSteps.goal_mem (declarations := decls) P0 _ ts y FF Hy)) as HA.
  rewrite <- (LazyFrontFacts.fo_mr _ _ _ _ FF) in HA. exact HA.
Qed.

(** ** 3. The assembly *)

Theorem table_sn_typed delta Γ ts As : wf_local Σ Γ -> All2 (fun t A => typing Σ Γ t A) ts As ->
  ValueLoadDomain.table_sn delta decls (trans_local Γ) (map trans ts).
Proof.
  intros wfΓ HT.
  set (t := VGInstance.goal_of (map trans ts)).
  set (m := 0).
  unfold ValueLoadDomain.table_sn. cbv zeta. intros Hok.
  set (P0 := ValueLoadDomain.load_prog decls (trans_local Γ) (map trans ts)) in *.
  assert (EF : lazy_front m decls (trans_local Γ) t = Some P0).
  { unfold lazy_front. change (mk_lazy_prog decls (trans_local Γ) lazy_policy t) with P0. rewrite Hok. reflexivity. }
  split; [|split].
  - intros g Hg. exact (delta_sn_nb Γ wfΓ m t P0 EF g Hg).
  - exact (goals_sn Γ wfΓ m P0 ts As EF HT).
  - intros h q k T0 _ _ Hkt Hg.
    unfold ValueLoadDomain.dcq_terms in Hkt.
    destruct q as [hd|hd|hd|hd|hd]; try contradiction; destruct hd as [r|g]; try contradiction.
    all: try (destruct (tb_ctor_of _ _) as [[? ?] ?]; contradiction).
    destruct (tb_atom_of _ g) as [j|s|c u|i u]; cbn in Hkt; try contradiction.
    destruct (TemplateConversion.template_lookup decls c) as [[cb|]|] eqn:El; cbn in Hkt; try contradiction.
    destruct Hkt as [Ekt|[]]. injection Ekt as <- <-.
    assert (Hc : tred_constant decls c = Some cb)
      by (unfold tred_constant; rewrite LazyEngineTyped.tred_lookup_template, El; reflexivity).
    split; [exact (const_type_sn Γ wfΓ m t P0 EF c u cb Hc Hg)|exact (const_type_atoms Γ m t P0 EF c u cb Hc Hg)].
Qed.

Corollary load_domain_typed delta Γ ts As : wf_local Σ Γ -> All2 (fun t A => typing Σ Γ t A) ts As ->
  PartialLazy.domain ValueTreeEngine.ebody (ValueCall.Cload delta decls (trans_local Γ) (map trans ts)).
Proof. intros wfΓ HT. exact (ValueLoadDomain.load_domain_sn _ _ _ _ (table_sn_typed delta Γ ts As wfΓ HT)). Qed.

End Typed.
