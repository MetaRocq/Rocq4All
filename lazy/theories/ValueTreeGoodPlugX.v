(* Distributed under the terms of the MIT license. *)
(** * ValueTreeGoodPlugX.v — packet P′ (LAZY_URP_NOFUEL §2.10.5): [H_plug] on [xframes_of]
    for [gwit].  Gate [lazy/gates/WP-urp-u7pp.md].

    The Iface's [H_plug_spec] (§2.10.2: [xframes_of] + [endpoint_ok], let-agnostic) with
    [wit := gwit Q].  Frame by frame as [ValueTreeGoodPlug.plug_good], on the frames read on
    witnesses: application and fixpoint frames by [ap_frame_g], projection frames by
    [proj_frame_g] (leaves of the node from the endpoint's), and case frames by the new
    [case_frame_gX]: the frame's code ([case_code_wit]) is re-run on the READBACK of its
    environment ([plug_frame_t]), an [ired]-reduct of its decoding ([trbw_sound]), so the
    decoded answer is an [ired]-reduct of [canon (tCase ci p x0 brs)] and [rwit_ired] applies
    — the kernel's [Zcase] re-running [mkCase] on any head, let-bound fields or not.  No
    [case_letfree], no [vframe_ok], no Template decoding of the frame.  The domain part is
    [ev_good] on the re-run code with the scoping/SN facts of [ValueTreeGoodView.RD]. *)
From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv GIdx ILLazySound ILLazyTerm ILLazyTree.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontFacts LazyReflect LazyReadback LazyReadbackFacts LazyEngineProofs.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueRep VGInstance VGOps VGView VGSteps VGPlugHolds VGReduct
  VGReductPlug ValueTreeDomain.
From MetaRocq.Lazy Require ValueTyped ValueTypedSubst ValueTypedPlug ValueTypedReadback ValueTypedRowsEval ValueTypedViewInv.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require PartialLazy PartialLazyFuel ValueCall ValueTreeEngine ValueTreeOps ValueTreeVerdict
  ValueTreeOpsDomain ValueTreeGood ValueTreeGoodInject ValueTreeGoodView ValueTreeGoodPlug VGWhnf VGInject LazyEngine.
From MetaRocq.Lazy Require Import VGTree.
From MetaRocq.Lazy Require Export TdecDet.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICAnnotatedSpine.
From MetaRocq.SafeChecker Require PCUICConversionCongruence TemplateConversionSimulations.

Set Default Goal Selector "!".

(** ** 1. Scoping of a substituted code, backwards *)

Section ClosedInv.
Import IL.

Lemma iclosed_isubst_inv : forall t s k, iclosed k (isubst s k t) = true -> iclosed (length s + k) t = true.
Proof.
  induction t using il_ind'; intros s k Hcl; cbn in *.
  - destruct (Nat.leb_spec k n).
    + destruct (nth_error s (n - k)) eqn:E.
      * apply Nat.ltb_lt. assert (n - k < length s) by (apply nth_error_Some; congruence). lia.
      * apply nth_error_None in E. cbn in Hcl. apply Nat.ltb_lt in Hcl. lia.
    + apply Nat.ltb_lt. lia.
  - reflexivity.
  - apply andb_prop in Hcl as [H1 H2]. rewrite (IHt1 _ _ H1). apply IHt2 in H2.
    replace (S (length s + k)) with (length s + S k) by lia. exact H2.
  - apply andb_prop in Hcl as [H1 H2]. rewrite (IHt1 _ _ H1). apply IHt2 in H2.
    replace (S (length s + k)) with (length s + S k) by lia. exact H2.
  - apply andb_prop in Hcl as [Hcl H3]. apply andb_prop in Hcl as [H1 H2].
    rewrite (IHt1 _ _ H1), (IHt2 _ _ H2). apply IHt3 in H3.
    replace (S (length s + k)) with (length s + S k) by lia. exact H3.
  - apply andb_prop in Hcl as [H1 H2]. rewrite (IHt1 _ _ H1), (IHt2 _ _ H2). reflexivity.
  - reflexivity.
  - rename H into Hpars, H0 into Hbrs.
    apply andb_prop in Hcl as [Hcl Hb]. apply andb_prop in Hcl as [Hcl Hc]. apply andb_prop in Hcl as [Hp Hr].
    rewrite length_map in Hb.
    assert (E1 : iclosed (length (ci_pnames ci) + (length s + k)) t1 = true).
    { apply IHt1 in Hr. replace (length (ci_pnames ci) + (length s + k)) with (length s + (length (ci_pnames ci) + k)) by lia.
      exact Hr. }
    rewrite E1, (IHt2 _ _ Hc), !Bool.andb_true_r.
    rewrite forallb_forall in Hp, Hb. rewrite Forall_forall in Hpars, Hbrs.
    apply andb_true_intro; split.
    + apply forallb_forall. intros x Hx. apply (Hpars x Hx). apply Hp. apply in_map. exact Hx.
    + apply forallb_forall. intros [ctx b] Hy.
      specialize (Hb _ (in_map (fun br => (fst br, isubst s (length (fst br) + k) (snd br))) _ _ Hy)).
      specialize (Hbrs _ Hy). cbn in *. apply andb_prop in Hb as [Hb1 Hb2].
      rewrite Hb1. cbn. apply (proj2 Hbrs) in Hb2.
      replace (length ctx + (length s + k)) with (length s + (length ctx + k)) by lia. exact Hb2.
  - eauto.
  - rename H into Hm. rewrite forallb_forall in Hcl |- *. rewrite Forall_forall in Hm. intros [[[na ty] ra] b] Hy.
    specialize (Hcl _ (in_map (fun d => let '(na, ty, ra, b) := d in
                          (na, isubst s k ty, ra, isubst s (length mfix + k) b)) _ _ Hy)).
    specialize (Hm _ Hy). cbn in *. rewrite length_map in Hcl. apply andb_prop in Hcl as [H1 H2]. destruct Hm as [Hty Hbd].
    rewrite (Hty _ _ H1). apply Hbd in H2.
    replace (length mfix + (length s + k)) with (length s + (length mfix + k)) by lia. exact H2.
  - eauto.
  - eauto.
Qed.

Lemma iclosed_dsubst_inv es k t : iclosed k (ILDecode.dsubst es k t) = true -> iclosed (length es + k) t = true.
Proof. unfold ILDecode.dsubst. intros H. rewrite <- iclosed_strip. exact (iclosed_isubst_inv _ _ _ H). Qed.

(** A closed stuck match is the decoding of a scoped switch code. *)
Lemma switch_closed_of es ci pars pr tv brs : iclosed 0 (ILDecode.switch_term es ci pars pr tv brs) = true ->
  ILDecode.switch_closed (length es) ci pars pr brs = true.
Proof.
  intros H. rewrite ILLazyDecode.switch_term_dsubst in H. unfold ILDecode.switch_closed.
  rewrite <- (Nat.add_0_r (length es)). apply iclosed_dsubst_inv.
  revert H. unfold ILDecode.dsubst. cbn [strip isubst]. rewrite ILDecode.iclosed_case_scr.
  intros H. apply andb_prop in H as [H _]. exact H.
Qed.

End ClosedInv.

(** ** 1b. Readback of a match ([tdec_det], [tdecs_det]: [TdecDet]) *)

Section CaseScrut.
Import ILLazyMachine ILLazyDecode.

(** A readback of a match is a [tCase] whose scrutinee is the scrutinee's readback, its other
    fields independent of the scrutinee. *)
Lemma il_to_tterm_case_scrut tb d ci pars pr c1 c2 brs : exists K1 K2 K3,
  LazyReadback.il_to_tterm tb d (IL.Icase ci pars pr c1 brs) = Ast.tCase K1 K2 (LazyReadback.il_to_tterm tb d c1) K3 /\
  LazyReadback.il_to_tterm tb d (IL.Icase ci pars pr c2 brs) = Ast.tCase K1 K2 (LazyReadback.il_to_tterm tb d c2) K3.
Proof.
  cbn [LazyReadback.il_to_tterm]. unfold LazyReadback.case_term.
  destruct (LazyFront.tb_inst_of tb (IL.ci_inst_i ci)) as [u [m|]]; eauto.
Qed.

End CaseScrut.

(** ** 2. The case frame on its code ([rplug_case'] and its domain) *)

Section PlugX.
Import ILLazyMachine.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hInjA : forall φ, ∥ Property1 (Σ.1, φ) ∥.
Hypothesis snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Variable Q : vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.

Local Abbreviation F0 := (vF Q).
Local Abbreviation mr := (LazyFront.lp_mr (vp_P Q)).
Local Abbreviation glob := (LazyFront.lp_glob (vp_P Q)).
Local Abbreviation ng := (LazyFront.lp_ng (vp_P Q)).
Local Abbreviation PQ := (ValueCall.strip_lazy Q).
Local Abbreviation gw := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation rw := (rwit (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation canonQ Γ t := (ValueOrigin.canon (decls := declarations) (vtbd Q #|Γ|) (trans t)).
Local Abbreviation kΓ Γ := (ng + #|Γ|).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation LV Γ t := (Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans t))).
Local Abbreviation Dm := (PartialLazy.domain ValueTreeEngine.ebody).
Local Abbreviation CD := (PartialLazy.comp_domain ValueTreeEngine.ebody).
Local Abbreviation R := (PartialLazy.orec_returns ValueTreeEngine.ebody).
Local Abbreviation ev := ILLazyTree.ev_body.
Local Abbreviation twf0 := (ILLazyInv.twf (vF Q) (ILRed.f_delta (vF Q)) (LazyFront.lp_F (vp_P Q)) mr glob).
Local Abbreviation IR0 := (ILRed.ired (ILMachine.mr_rd mr) glob (vF Q)).

(** [VGReduct.rwit_retype] by the same route (since GF-1 both are guard-free; kept as a name for urp-w3vx):
    the witness's decoding [tdec v (canon r)] and its typing's [tdec v (tsd r')]
    ([ValueTyped.vty_tdec]) are one ([tdec_det]); [canon_back] on both sides gives
    [trans r = trans r'], the erasure coherence the conversion, [vty_retype] the type. *)
Lemma rwit_retype_tc {Γ v r B} : rw Γ v r -> typing Σ Γ r B ->
  ∥ ∑ r', ValueTyped.vty Σ (vp_decls Q) (vtbd Q) (vL Q) Γ v r' B × cv (Σ := Σ) Γ r r' ∥.
Proof.
  intros (Hc & Hw & Hd & HL & [((B0 & hr) & (r' & B' & h))]) hB.
  pose proof HS as (wfΣ & hInj & translated). pose proof Hc as (Ed & _).
  pose proof (typing_wf_local hr) as wfΓ.
  destruct (inst_at HS Q Γ Hc wfΓ) as [FO Emr].
  pose proof (hr' := ValueTyped.vty_typing wfΣ hInj h).
  pose proof (HL' := ValueTyped.vty_leaves h). rewrite Ed in HL'.
  pose proof (Ec := tdec_det _ _ _ Hd (ValueTyped.vty_tdec wfΣ h)).
  unfold ValueTyped.tsd in Ec. rewrite Ed in Ec.
  assert (Et : trans r = trans r').
  { rewrite <- (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr HL),
      <- (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr' HL').
    f_equal. exact Ec. }
  destruct (TemplateConversionSplitNeutrals.TemplateConversionShortcutSoundness.template_erasure_reducts_coherent
    wfΣ hInj hNorm Γ r r' r r' B0 B' (ValueTypedSubst.conv_refl hr) (ValueTypedSubst.conv_refl hr') Et) as [c].
  assert (cv1 : cv (Σ := Σ) Γ r r').
  { intros U hU. exact (PCUICNormalSound.conversion_retype wfΣ c hU). }
  constructor. exists r'. split; [|exact cv1].
  apply (ValueTypedRowsEval.vty_retype wfΣ hInj _ _ _ h).
  exact (snd (cumul_typing wfΣ Γ Conv _ _ _ (cv1 B hB))).
Qed.

Lemma trbws_of_twf rho : Forall twf0 rho -> exists us, LazyReadback.trbws rho = Some us.
Proof.
  intros H. apply LazyEngineProofs.trbws_ok. eapply Forall_impl; [exact H|]. intros v Hv.
  exact (LazyEngineProofs.trbw_total _ _ _ _ _ v Hv).
Qed.

(** The readback of a decoded environment: closed reducts of its decodings. *)
Lemma tdecs_trbws : forall rho es, ILLazyDecode.tdecs rho es -> Forall twf0 rho ->
  forall us, LazyReadback.trbws rho = Some us -> Forall2 IR0 es us /\ forallb (IL.iclosed 0) us = true.
Proof.
  induction 1 as [|v vs t ts Hd Hds IH]; intros Hw us E.
  - rewrite LazyReadbackFacts.trbws_nil in E. injection E as <-. split; [constructor|reflexivity].
  - apply Forall_cons_iff in Hw as [Hw Hws]. rewrite LazyReadbackFacts.trbws_cons in E.
    destruct (LazyReadback.trbw v) as [u|] eqn:Eu; [|discriminate].
    destruct (LazyReadback.trbws vs) as [us'|] eqn:Eus; [|discriminate]. injection E as <-.
    destruct (LazyReadbackFacts.trbw_sound _ _ _ _ _ v t u Hw Hd Eu) as [Hr Hc].
    destruct (IH Hws us' eq_refl) as [H1 H2]. split; [constructor; assumption|cbn; rewrite Hc; exact H2].
Qed.

(** A stuck match over reducts of its environment. *)
Lemma ired_switch es us ci pars pr tv brs : Forall2 IR0 es us ->
  IR0 (ILDecode.switch_term es ci pars pr tv brs) (ILDecode.switch_term us ci pars pr tv brs).
Proof.
  intros H. unfold ILDecode.switch_term. apply LazyReadbackFacts.ired_case_parts.
  - induction pars as [|a pars IH]; constructor; [apply LazyReadbackFacts.ired_dsubst; exact H|exact IH].
  - apply LazyReadbackFacts.ired_dsubst; exact H.
  - apply rt_refl.
  - unfold ILDecode.dbrs. induction brs as [|br brs IH]; constructor; [|exact IH].
    split; [reflexivity|]. apply LazyReadbackFacts.ired_dsubst; exact H.
Qed.

(** The closure-typed half of a case frame's re-run on the readback of its environment (the
    decoupled [rwit]'s [vty]), by the typed route: the switch code's typing ([case_code_wit]'s
    triple) instantiated at the readback [σ] of [rho] ([vtys_rb]) is a match [X] whose
    abstracted scrutinee is typed at [X]'s inductive type; the decodings of [rho] are the codes
    of the triple's terms [s] ([vtys_tdecs], [tdec_det]), so [canon_back] reads [X]'s
    parameters and indices back to the node's, up to [csub s σ]; the head is retyped there and
    the re-run typed as [plug_case_d]'s ([code_hole], [ceval_sub0], [vty_whnf_at]). *)
Lemma case_rerun_vty Γ ci p brs pred x0 h C ci_c pars_c pr_c brs_c rho es us n :
  VGSteps.case_code pred = Some (ci_c, pars_c, pr_c, brs_c, rho) ->
  Forall (vtwf Q) rho -> ILLazyDecode.tdecs rho es ->
  (forall x, ILDecode.switch_term es ci_c pars_c pr_c (canonQ Γ x) brs_c = canonQ Γ (tCase ci p x brs)) ->
  ∥ ∑ c Δ s t0 T, ValueTyped.vtys Σ (vp_decls Q) (vtbd Q) (vL Q) Γ rho s Δ
      × ValueTyped.code_at (vp_decls Q) (vtbd Q) (vL Q) Γ #|Δ| (IL.Icase ci_c pars_c pr_c c brs_c) t0
      × typing Σ (Γ ,,, Δ) t0 T ∥ ->
  LazyReadback.trbws rho = Some us ->
  rw Γ h x0 -> typing Σ Γ (tCase ci p x0 brs) C -> LV Γ (tCase ci p x0 brs) ->
  is_bot (whnf F0 mr gr_none hk_none n (vp_G Q) (ILDecode.switch_term us ci_c pars_c pr_c (IL.Irel 0) brs_c) [h]) = false ->
  ∥ ∑ r0 B0, ValueTyped.vty Σ (vp_decls Q) (vtbd Q) (vL Q) Γ
      (whnf F0 mr gr_none hk_none n (vp_G Q) (ILDecode.switch_term us ci_c pars_c pr_c (IL.Irel 0) brs_c) [h]) r0 B0 ∥.
Proof.
  intros _ Hvw Hes Esw [(c' & Δ & s & t0 & T & hs & hc & ht0)] Hus Hh ht HLS Eb.
  pose proof HS as (wfΣ & hInj & translated).
  pose proof Hh as (Hc & Hw & Hd & HL & [((B0 & hx0) & (r1 & B1 & hv1))]).
  pose proof (typing_wf_local ht) as wfΓ.
  destruct (inst_at HS Q Γ Hc wfΓ) as [FO Emr].
  assert (Etsd : forall t, ValueTyped.tsd (vp_decls Q) (vtbd Q) Γ 0 t = canonQ Γ t).
  { intros t. unfold ValueTyped.tsd. rewrite (proj1 Hc). reflexivity. }
  destruct (ValueTypedViewInv.code_case_shape _ _ _ hc) as (ci0 & p0 & c0 & brs0 & ->).
  pose proof (Forall_impl Hvw (vtwf_twf Q)) as Hrho.
  destruct (ValueTypedReadback.vtys_rb wfΣ hInj _ _ _ _ _ hs Hrho us Hus) as [(-> & hcs & hls)].
  set (σ := ValueTypedReadback.rbs hs) in *.
  pose proof (ValueTyped.vtys_length hs) as [_ Els].
  pose proof (ValueTypedSubst.csub_length hcs) as [_ Elσ].
  assert (Ees : es = map (ValueTyped.tsd (vp_decls Q) (vtbd Q) Γ 0) s)
    by exact (tdecs_det _ _ _ Hes (ValueTyped.vtys_tdecs wfΣ hs)).
  (* the switch's term at [s] and at [σ], and its scrutinee's inductive type *)
  set (I0 := tInd ci0.(ci_ind) p0.(puinst) (p0.(pparams) ++ p0.(pindices))).
  destruct (ValueTypedPlug.type_case_abstract wfΣ ht0) as (sAΔ & hIΔ & _ & _).
  destruct (ValueTypedPlug.type_case_abstract wfΣ ht) as (sA0 & hI0 & hx0I & _).
  pose proof (hXs := ValueTypedSubst.csub_typing wfΣ hInj hcs ht0).
  pose proof (hXσ := ValueTypedSubst.csub_typing_r wfΣ hInj hcs ht0).
  pose proof (hIs := ValueTypedSubst.csub_typing wfΣ hInj hcs hIΔ).
  pose proof (cIs := ValueTypedSubst.csub_conv wfΣ hInj hcs _ _ hIΔ).
  pose proof (LXs := ValueTypedReadback.code_lv_inst hc Els (ValueTyped.vtys_leaves hs)).
  pose proof (LXσ := ValueTypedReadback.code_lv_inst hc Elσ hls).
  rewrite (proj1 Hc) in LXs, LXσ.
  (* the two matches read back alike but for their scrutinees *)
  pose proof (E1 := canon_back wfΣ translated Γ _ _ _ _ _ _ FO ht HLS).
  rewrite <- (Esw x0) in E1.
  pose proof (E2 := canon_back wfΣ translated Γ _ _ _ _ _ _ FO hXs LXs).
  rewrite <- Etsd, <- (ValueTyped.code_inst hc Els), ILDecode.dsubst_case, <- Ees in E2.
  destruct (il_to_tterm_case_scrut (vtbd Q #|Γ|) 0 ci_c (map (ILDecode.dsubst es 0) pars_c)
    (ILDecode.dsubst es #|IL.ci_pnames ci_c| pr_c) (canonQ Γ x0) (ILDecode.dsubst es 0 c') (ILDecode.dbrs es brs_c))
    as (K1 & K2 & K3 & e1 & e2).
  unfold ILDecode.switch_term in E1, E2. rewrite e1 in E1. rewrite e2 in E2. clear e1 e2.
  cbn [subst] in E2. cbn [trans] in E1, E2.
  injection E1 as -> -> _ _. injection E2 as eci eu epars _ _ einv _ _.
  assert (EtI : trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) = trans (subst0 s I0)).
  { subst I0. cbn [subst trans]. rewrite eci, eu, !List.map_app, epars, einv. reflexivity. }
  (* the node's inductive type converts to the instance's: the erasure coherence, then [csub] *)
  destruct (TemplateConversionSplitNeutrals.TemplateConversionShortcutSoundness.template_erasure_reducts_coherent
    wfΣ hInj hNorm Γ _ _ _ _ _ _ (ValueTypedSubst.conv_refl hI0) (ValueTypedSubst.conv_refl hIs) EtI) as [cI].
  pose proof (cI' := ValueTypedSubst.conv_trans wfΣ cI (ValueTypedSubst.conv_at wfΣ cIs (ValueTypedSubst.conv_r wfΣ cI))).
  (* the instance at [σ], its scrutinee abstracted *)
  assert (eX : subst0 σ (tCase ci0 p0 c0 brs0) =
    tCase ci0 (map_predicate_k id (subst σ) 0 p0) (subst σ 0 c0) (map_branches_k (subst σ) id 0 brs0))
    by reflexivity.
  pose proof hXσ as hX. rewrite eX in hX.
  destruct (ValueTypedPlug.type_case_abstract wfΣ hX) as (sA & hIσ & _ & Hab).
  assert (EIσ : subst0 σ I0 = tInd ci0.(ci_ind) (map_predicate_k id (subst σ) 0 p0).(puinst)
    ((map_predicate_k id (subst σ) 0 p0).(pparams) ++ (map_predicate_k id (subst σ) 0 p0).(pindices))).
  { subst I0. cbn [subst]. rewrite List.map_app. reflexivity. }
  unfold I0 in EIσ. rewrite EIσ in cI'.
  pose proof (cσ := ValueTypedSubst.conv_sym (ValueTypedSubst.conv_at wfΣ (ValueTypedSubst.conv_sym cI') hIσ)).
  pose proof (hx0σ := type_Cumul _ _ _ _ _ _ hx0I hIσ cσ).
  destruct (rwit_retype_tc Hh hx0σ) as [(r & hv & _)].
  (* the switch's code at [σ], scrutinee abstracted, and its scoping *)
  assert (ECσ : canonQ Γ (subst0 σ (tCase ci0 p0 c0 brs0)) =
    ILDecode.switch_term (map (ValueTyped.tsd (vp_decls Q) (vtbd Q) Γ 0) σ) ci_c pars_c pr_c
      (ILDecode.dsubst (map (ValueTyped.tsd (vp_decls Q) (vtbd Q) Γ 0) σ) 0 c') brs_c).
  { rewrite <- Etsd, <- (ValueTyped.code_inst hc Elσ), ILDecode.dsubst_case. reflexivity. }
  destruct (VGWhnf.canon_scoped HS Q Γ _ _ Hc hXσ LXσ) as [Hcl Hfx]. rewrite ECσ in Hcl, Hfx.
  assert (Hcl1 : IL.iclosed 1 (ILDecode.switch_term (map (ValueTyped.tsd (vp_decls Q) (vtbd Q) Γ 0) σ)
    ci_c pars_c pr_c (IL.Irel 0) brs_c) = true).
  { unfold ILDecode.switch_term in Hcl |- *. rewrite ILDecode.iclosed_case_scr in Hcl |- *.
    apply andb_prop in Hcl as [Hcl _]. rewrite (IL.iclosed_up _ 0 1 ltac:(lia) Hcl). reflexivity. }
  assert (Hfx1 : IL.ifix_ok (ILDecode.switch_term (map (ValueTyped.tsd (vp_decls Q) (vtbd Q) Γ 0) σ)
    ci_c pars_c pr_c (IL.Irel 0) brs_c) = true).
  { unfold ILDecode.switch_term in Hfx |- *. rewrite ILLazySound.ifix_ok_case_scr in Hfx |- *.
    apply andb_prop in Hfx as [Hfx _]. rewrite Hfx. reflexivity. }
  (* the typed re-run, as [plug_case_d] *)
  set (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort sA |}).
  destruct (Hab na eq_refl) as (Bc & hB).
  pose proof (ValueTypedPlug.vtys_one na sA hv) as hs1.
  pose proof (LXσ' := ValueTypedReadback.code_lv_inst hc Elσ hls). rewrite eX in LXσ'.
  pose proof (ValueTypedPlug.code_hole (decls := vp_decls Q) (tbd := vtbd Q) (Ld := vL Q) Γ _
    (ex_intro _ ci0 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl)))) LXσ') as hcode.
  assert (Ec : match ValueTyped.tsd (vp_decls Q) (vtbd Q) Γ 0 (tCase ci0 (map_predicate_k id (subst σ) 0 p0)
                 (subst σ 0 c0) (map_branches_k (subst σ) id 0 brs0)) with
               | IL.Icase ci pars pr _ brs => IL.Icase ci pars pr (IL.Irel 0) brs | x => x end =
               ILDecode.switch_term (map (ValueTyped.tsd (vp_decls Q) (vtbd Q) Γ 0) σ) ci_c pars_c pr_c (IL.Irel 0) brs_c).
  { rewrite <- eX, Etsd, ECσ. reflexivity. }
  rewrite Ec in hcode.
  pose proof (ValueTypedRowsEval.ceval_sub0 wfΣ hInj _ _ _ hs1 hcode hB) as hce.
  rewrite ValueTypedPlug.subst_set_scrut_hole in hce.
  destruct (vty_whnf_at HS n Q Γ _ [h] _ _ Hc wfΓ (Forall_cons _ Hw (Forall_nil _)) Hcl1 Hfx1 hce
    (ILLazySound.is_bot_false _ Eb)) as [(t' & hw & _)].
  constructor. eexists t', _. exact hw.
Qed.

(** The case frame's chain: a [reds_a] chain to a readback witness of the frame's result, with its
    conversion half.  The engine runs the case over the readbacks [us] of its environment
    ([VGSteps], DEPARTURE §13), while [canonQ Γ (tCase …)] has the decodings [es]; [es_i ↠ us_i]
    are β/fix-ι steps that may sit inside a fixpoint block of a branch, so no non-block chain
    reaches the witness (W3-PLUGX-NB §1).  The chain comes from the full-IL chain [canonQ Γ Sc ↠ U]
    ([tdecs_trbws], [ired_switch], the run's [ired_nb]) through [rwit_ired]; its conversion half is
    [ValueTypedChain.reds_a_cumul].  Both use [GuardRed1Stable] (block-interior steps). *)
Lemma case_frame_rredca Γ ci p brs x0 C ci_c pars_c pr_c brs_c rho es us w U :
  vctx_ok declarations Q Γ -> typing Σ Γ (tCase ci p x0 brs) C -> LV Γ (tCase ci p x0 brs) ->
  Forall (vtwf Q) rho -> ILLazyDecode.tdecs rho es -> LazyReadback.trbws rho = Some us ->
  canonQ Γ (tCase ci p x0 brs) = ILDecode.switch_term es ci_c pars_c pr_c (canonQ Γ x0) brs_c ->
  vtwf Q w -> ∥ ∑ r0 B0, ValueTyped.vty Σ (vp_decls Q) (vtbd Q) (vL Q) Γ w r0 B0 ∥ ->
  ILLazyDecode.tdec w U ->
  ILRed.ired_nb (ILMachine.mr_rd mr) glob (LazyFront.lp_F (vp_P Q))
    (ILDecode.switch_term us ci_c pars_c pr_c (canonQ Γ x0) brs_c) U ->
  exists r', rw Γ w r' /\ ValueTypedChain.rredc (Σ := Σ) Γ (tCase ci p x0 brs) r'.
Proof.
  intros Hc ht HLS Hvw Hes Hus ECS Hw Hv HU HR. pose proof HS as (wfΣ & hInj & _).
  assert (Htw : Forall twf0 rho) by (eapply Forall_impl; [exact Hvw|]; intros v hv; exact (vtwf_twf Q v hv)).
  destruct (tdecs_trbws rho es Hes Htw us Hus) as [Trb _].
  pose proof (ired_switch es us ci_c pars_c pr_c (canonQ Γ x0) brs_c Trb) as HI.
  rewrite <- ECS in HI. apply vF_ired in HI.
  pose proof (HI' := ILRed.ired_trans _ _ _ _ _ _ HI (ILRed.ired_nb_ired _ _ _ _ _ HR)).
  destruct (inst_at HS Q Γ Hc (typing_wf_local ht)) as [_ Emr]. rewrite Emr in HI'.
  destruct (rwit_ired HS Hc ht HLS Hw Hv HU HI') as (r' & Hr' & [ch]).
  exists r'. split; [exact Hr'|]. exact (ValueTypedChain.rredc_of_reds_a wfΣ hInj ch).
Qed.

(** **[rplug_case']** with its domain: a case frame whose predicate carries the switch code
    ([case_code_wit]), on a good witness of the head, in a typed case node with loaded leaves.
    Let-agnostic: nothing about the binder contexts of the branches is read. *)
Lemma case_frame_gX (sn : EngineSpec.SN Σ) Γ ci p brs ci' u pars pinvs pn pred brs' x0 h C :
  case_code_wit (Σ := Σ) (declarations := declarations) Q Γ ci p brs pred ->
  gw Γ h x0 -> typing Σ Γ (tCase ci p x0 brs) C -> LV Γ (tCase ci p x0 brs) ->
  CD (plug_frame_t ev PQ (FCase ci' u pars pinvs pn pred brs') h) /\
  forall w, R (plug_frame_t ev PQ (FCase ci' u pars pinvs pn pred brs') h) w -> is_bot w = false ->
    exists r', gw Γ w r' /\ ValueTypedChain.rredc (Σ := Σ) Γ (tCase ci p x0 brs) r'.
Proof.
  intros (ci_c & pars_c & pr_c & brs_c & rho & es & Ecc & Hrho & Hes & Esw & Hvw & Hty) [Hh Hg] ht HLS.
  pose proof Hh as (Hc & Hw & Hd & HL & _).
  pose proof (typing_wf_local ht) as wf.
  destruct (inst_at HS Q Γ Hc wf) as [FO Emr].
  set (Sc := tCase ci p x0 brs) in *.
  assert (ECS : canonQ Γ Sc = ILDecode.switch_term es ci_c pars_c pr_c (canonQ Γ x0) brs_c) by (symmetry; apply Esw).
  destruct (trbws_of_twf rho Hrho) as [us Hus].
  destruct (tdecs_trbws rho es Hes Hrho us Hus) as [Hir Hucl].
  pose proof (ILLazyDecode.tdecs_length _ _ Hes) as El.
  pose proof (LazyReadbackFacts.trbws_length _ _ Hus) as Elu.
  set (Trb := ILDecode.switch_term us ci_c pars_c pr_c (canonQ Γ x0) brs_c).
  assert (HI0 : IR0 (canonQ Γ Sc) Trb) by (rewrite ECS; apply ired_switch; exact Hir).
  pose proof (ValueTreeGoodView.RD_canon HS Q sn Γ Sc C Hc ht HLS) as HRD.
  destruct (HRD Trb (ValueTreeGoodView.ired_F0 Q _ _ HI0)) as (HA & Hat & Hfx & Hst).
  destruct (VGWhnf.canon_scoped HS Q Γ Sc C Hc ht HLS) as [Hcl _]. rewrite ECS in Hcl.
  pose proof (switch_closed_of _ _ _ _ _ _ Hcl) as Hsc.
  assert (Hx0 : IL.iclosed 0 (canonQ Γ x0) = true).
  { unfold ILDecode.switch_term in Hcl. rewrite ILDecode.iclosed_case_scr in Hcl.
    apply andb_prop in Hcl as [_ Hcl]. exact Hcl. }
  assert (HclT : IL.iclosed 0 Trb = true).
  { apply ILDecode.switch_term_closed; [exact Hucl| |exact Hx0]. rewrite Elu, El. exact Hsc. }
  destruct (rerun_code us ci_c pars_c pr_c brs_c (canonQ Γ x0) #|rho| Elu Hst HclT) as [EC1 EC2]. fold Trb in EC2.
  set (c := ILDecode.switch_term us ci_c pars_c pr_c (IL.Irel 0) brs_c) in *.
  assert (Hcl1 : IL.iclosed 1 c = true).
  { unfold c, Trb, ILDecode.switch_term in HclT |- *. rewrite ILDecode.iclosed_case_scr in HclT |- *.
    apply andb_prop in HclT as [HclT _]. rewrite (IL.iclosed_up _ 0 1 ltac:(lia) HclT). reflexivity. }
  assert (Hfx1 : IL.ifix_ok c = true).
  { unfold c, Trb, ILDecode.switch_term in Hfx |- *. rewrite ILLazySound.ifix_ok_case_scr in Hfx |- *.
    apply andb_prop in Hfx as [Hfx _]. rewrite Hfx. reflexivity. }
  assert (Hat1 : Forall (fun g => GIdx.gidx_to_nat g < kΓ Γ) (IL.atoms_of c)).
  { unfold ILLazyTermBase.acode in Hat. rewrite <- EC2 in Hat.
    apply Forall_forall. intros g Hgi. apply (proj1 (Forall_forall _ _) Hat).
    unfold ILDecode.dsubst. apply ValueTreeGoodInject.atoms_of_isubst_r. rewrite IL.atoms_of_strip. exact Hgi. }
  assert (He : ILLazyTerm.envh (ValueTreeGood.good Q (kΓ Γ)) (IL.fvs 0 c) [h]).
  { intros i v _ Hv. destruct i as [|i]; [injection Hv as <-; exact Hg|destruct i; discriminate]. }
  assert (HA1 : Acc (fun u v => ILRed.cred (ILMachine.mr_rd mr) glob (LazyFront.lp_F (vp_P Q)) v u)
                 (ILDecode.dsubst [canonQ Γ x0] 0 c)) by (rewrite EC2; exact HA).
  destruct (ValueTreeGood.ev_good HS hInjA snA Q Hrf Γ (kΓ Γ) c [h] [canonQ Γ x0] Hc wf ltac:(lia)
              (Forall_cons _ (vtwf_twf _ _ Hw) (Forall_nil _)) He (ILLazyDecode.tds_cons _ _ _ _ Hd ILLazyDecode.tds_nil) HA1
              Hcl1 Hfx1 Hat1) as [HD Hr].
  assert (Et : plug_frame_t ev PQ (FCase ci' u pars pinvs pn pred brs') h =
               PartialLazy.orec_bind (ev F0 mr (ValueCall.Eeval (vp_G Q) c [h] [])) (fun w => PartialLazy.o_ret (force_val w))).
  { cbn [plug_frame_t]. rewrite Ecc, Hus, EC1. reflexivity. }
  rewrite Et. split.
  { apply ValueTreeOpsDomain.comp_domain_bind; [exact (proj1 (ValueTreeOpsDomain.ev_domain _ _ _) HD)|intros; exact I]. }
  intros w Hw1 Eb. destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hw1) as (w0 & Hw0 & Hk).
  apply PartialLazy.orec_returns_ret_inv in Hk. subst w.
  apply ValueTreeGood.returns_ev in Hw0. destruct (Hr w0 Hw0) as (_ & _ & _ & Hgw).
  destruct (ValueTreeGood.ev_graph_fuel _ _ _ w0 Hw0) as [n0 Hn0]. specialize (Hn0 n0 (le_n _)).
  ILLazyTree.run_fold_in Hn0.
  assert (Ewh : whnf F0 mr gr_none hk_none n0 (vp_G Q) c [h] = force_val w0) by (unfold whnf; rewrite <- Hn0; reflexivity).
  rewrite <- Ewh in Eb, Hgw |- *.
  destruct (ILLazySound.whnf_sound_nb _ _ _ _ _ (vF_ired_nb Q _ _) n0 (vp_G Q) c [h]
    (f_vG Q (proj1 (proj2 Hc))) (Forall_cons _ Hw (Forall_nil _)) Hcl1 Hfx1 (ILLazySound.is_bot_false _ Eb))
    as (Hw' & _ & Hd').
  destruct (Hd' [canonQ Γ x0] (ILLazyDecode.tds_cons _ _ _ _ Hd ILLazyDecode.tds_nil)) as (U & HU & HR).
  rewrite EC2 in HR.
  pose proof (case_rerun_vty Γ ci p brs pred x0 h C ci_c pars_c pr_c brs_c rho es us n0 Ecc Hvw Hes Esw Hty Hus Hh ht HLS Eb) as Hv.
  destruct (case_frame_rredca Γ ci p brs x0 C ci_c pars_c pr_c brs_c rho es us _ U Hc ht HLS Hvw Hes Hus ECS Hw' Hv HU HR)
    as (r' & Hr' & rr).
  exists r'. split; [split; [exact Hr'|exact Hgw]|exact rr].
Qed.

(** ** 3. The frames read on good witnesses

    What the plug reads of [xframes_of] at [wit := gwit]: the values of the application and
    fixpoint frames, and of a case frame its declaration and its code ([case_code_wit]); the
    closures of [rcase_of] are not read. *)

Inductive pframes (Γ : context) (x : term) : list (vframe tvalue) -> term -> Prop :=
| pfr_nil : pframes Γ x [] x
| pfr_app vs args K t :
    Forall2 (fun v a => gw Γ v a) vs (map aa_arg args) ->
    pframes Γ (mkApps x args) K t -> pframes Γ x (FApp vs :: K) t
| pfr_proj p u pars s K t :
    pframes Γ (tProj p u pars s x) K t -> pframes Γ x (FProj p :: K) t
| pfr_fix fixapp na sA sB A B f K t :
    gw Γ fixapp f ->
    pframes Γ (tApp na sA sB A B f x) K t -> pframes Γ x (FFix fixapp :: K) t
| pfr_case ci p brs mdecl idecl ci' u pars pinvs pn pred brs' K t :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    case_code_wit (Σ := Σ) (declarations := declarations) Q Γ ci p brs pred ->
    pframes Γ (tCase ci p x brs) K t ->
    pframes Γ x (FCase ci' u pars pinvs pn pred brs' :: K) t.

(** The nodes of a typed stack are typed ([ValueTreeDomain.xframes_typed]). *)
Lemma pframes_typed {Γ x K t T} : pframes Γ x K t -> typing Σ Γ t T -> exists X, ∥ typing Σ Γ x X ∥.
Proof.
  pose proof HS as (wfΣ & _ & _). intros fo. revert T.
  induction fo as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl ci' u pars pinvs pn pred brs' K t hd hc fo ih]; intros T0 tt.
  - exists T0. exact (sq tt).
  - destruct (ih T0 tt) as [X [tX]].
    destruct (TemplateConversionSimulations.TemplateConversionSpine.template_mkApps_components_typed tX) as [[F tF] _].
    exists F. exact (sq tF).
  - destruct (ih T0 tt) as [X [tX]].
    destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) tX) as [md [id [cd [pd [_ [_ [tc _]]]]]]].
    eexists. exact (sq tc).
  - destruct (ih T0 tt) as [X [tX]]. eexists. exact (sq (PCUICAnnotatedSpine.annotated_app_argument tX)).
  - destruct (ih T0 tt) as [X [tX]].
    destruct (PCUICConversionCongruence.case_node_data (sq wfΣ) hd (sq tX)) as [[_ [tc _]]]. eexists. exact (sq tc).
Qed.

(** The nodes of a stack whose endpoint has loaded leaves have loaded leaves
    ([ValueTreeDomain.xframes_leaves]). *)
Lemma pframes_leaves {Γ x K t} : pframes Γ x K t -> LV Γ t -> LV Γ x.
Proof.
  induction 1 as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl ci' u pars pinvs pn pred brs' K t hd hc fo ih]; intros HL; [exact HL| | | |];
    specialize (ih HL); apply Forall_forall; intros l Hl; apply (proj1 (Forall_forall _ _) ih).
  - rewrite trans_mkApps, LazyReflect.lv_mkApps. apply in_app_iff. left. exact Hl.
  - cbn [trans]. rewrite LazyReflect.lv_proj. right; right. exact Hl.
  - cbn [trans]. rewrite LazyReflect.lv_mkApps. apply in_app_iff. right. cbn. rewrite app_nil_r. exact Hl.
  - cbn [trans]. rewrite LazyReflect.lv_case. right; right. rewrite !in_app_iff. auto 6.
Qed.

(** Loaded leaves of a node around a new hole filler. *)
Lemma LV_swap (Γ : context) (N : term -> term) x y :
  (forall l, In l (LazyFront.leaves_at lvl declarations 0 (trans (N y))) ->
     In l (LazyFront.leaves_at lvl declarations 0 (trans (N x))) \/ In l (LazyFront.leaves_at lvl declarations 0 (trans y))) ->
  LV Γ (N x) -> LV Γ y -> LV Γ (N y).
Proof.
  intros Hsw Hx Hy. apply Forall_forall. intros l Hl.
  destruct (Hsw l Hl) as [H|H]; [exact (proj1 (Forall_forall _ _) Hx l H)|exact (proj1 (Forall_forall _ _) Hy l H)].
Qed.

(** [reds_a] under a red1a congruence, and the application spine's head. *)
Lemma reds_a_cong {Γ} (C : term -> term) : (forall a b, EngineSpec.red1a Σ Γ a b -> EngineSpec.red1a Σ Γ (C a) (C b)) ->
  forall a b, reds_a Σ Γ a b -> reds_a Σ Γ (C a) (C b).
Proof. intros HC a b H. induction H as [t|t u w s _ IH]; [apply rs_refl|exact (rs_step _ _ _ (HC _ _ s) IH)]. Qed.

Lemma red1a_mkApps_head_a {Γ} : forall args f f', EngineSpec.red1a Σ Γ f f' -> EngineSpec.red1a Σ Γ (mkApps f args) (mkApps f' args).
Proof.
  induction args as [|a args IH]; intros f f' H; [exact H|]. cbn [mkApps]. apply IH.
  unfold mkApp. exact (EngineSpec.ra_app_l _ _ _ _ _ _ _ _ _ _ H).
Qed.

(** The stack around a reduct of the head, towards a reduct of the endpoint, leaves loaded
    ([ValueTreeDomain.xframes_rred] with the leaves).  On [reds_a]: the case frame's chain
    steps inside blocks ([case_frame_rredca]). *)
Lemma pframes_rred {Γ x K t} : pframes Γ x K t -> LV Γ t ->
  forall y, ∥ reds_a Σ Γ x y ∥ -> LV Γ y -> exists t', pframes Γ y K t' /\ ∥ reds_a Σ Γ t t' ∥ /\ LV Γ t'.
Proof.
  intros fo HLt. pose proof (pframes_leaves fo HLt) as HLx. revert HLx.
  induction fo as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl ci' u pars pinvs pn pred brs' K t hd hc fo ih]; intros HLx z [rr] HLz.
  - exists z. split; [constructor|split; [exact (sq rr)|exact HLz]].
  - destruct (ih HLt (pframes_leaves fo HLt) (mkApps z args)
      (sq (reds_a_cong (fun y => mkApps y args) (red1a_mkApps_head_a args) _ _ rr)))
      as (t' & fo' & rt & HL').
    { apply (LV_swap Γ (fun y => mkApps y args) x z); [|exact (pframes_leaves fo HLt)|exact HLz].
      intros l. rewrite !trans_mkApps, !LazyReflect.lv_mkApps, !in_app_iff. tauto. }
    exists t'. split; [econstructor; eassumption|split; assumption].
  - destruct (ih HLt (pframes_leaves fo HLt) (tProj p u pars s z)
      (sq (reds_a_cong (fun y => tProj p u pars s y) (fun a b r => EngineSpec.ra_proj_c _ _ _ _ _ _ _ _ r) _ _ rr)))
      as (t' & fo' & rt & HL').
    { apply (LV_swap Γ (fun y => tProj p u pars s y) x z); [|exact (pframes_leaves fo HLt)|exact HLz].
      intros l. cbn [trans]. rewrite !LazyReflect.lv_proj. cbn [In]. tauto. }
    exists t'. split; [econstructor; eassumption|split; assumption].
  - destruct (ih HLt (pframes_leaves fo HLt) (tApp na sA sB A B f z)
      (sq (reds_a_cong (fun y => tApp na sA sB A B f y) (fun a b r => EngineSpec.ra_app_r _ _ _ _ _ _ _ _ _ _ r) _ _ rr)))
      as (t' & fo' & rt & HL').
    { apply (LV_swap Γ (fun y => tApp na sA sB A B f y) x z); [|exact (pframes_leaves fo HLt)|exact HLz].
      intros l. cbn [trans]. rewrite !LazyReflect.lv_mkApps. cbn. rewrite !app_nil_r, !in_app_iff. tauto. }
    exists t'. split; [econstructor; eassumption|split; assumption].
  - destruct (ih HLt (pframes_leaves fo HLt) (tCase ci p z brs)
      (sq (reds_a_cong (fun y => tCase ci p y brs) (fun a b r => EngineSpec.ra_case_scr _ _ _ _ _ _ _ r) _ _ rr)))
      as (t' & fo' & rt & HL').
    { apply (LV_swap Γ (fun y => tCase ci p y brs) x z); [|exact (pframes_leaves fo HLt)|exact HLz].
      intros l. cbn [trans]. apply lv_case_swap. }
    exists t'. split; [econstructor; eassumption|split; assumption].
Qed.

(** ** 4. The plug, frame by frame *)

Lemma gw_rw_all Γ vs ts : Forall2 (fun v a => gw Γ v a) vs ts -> Forall2 (fun v a => rw Γ v a) vs ts.
Proof. intros H. induction H; constructor; [exact (proj1 H)|exact IHForall2]. Qed.

Lemma gw_good_all2 Γ vs ts : Forall2 (fun v a => gw Γ v a) vs ts -> Forall (ValueTreeGood.good Q (kΓ Γ)) vs.
Proof. intros H. induction H; constructor; [exact (proj2 H)|exact IHForall2]. Qed.

(** A frame's result with an [rred] chain (non-block, [VGReduct.rred_rredc]) as an [rredc]. *)
Lemma frame_rredc Γ y X :
  CD X /\ (forall w, R X w -> is_bot w = false -> exists r1, gw Γ w r1 /\ rred (Σ := Σ) Γ y r1) ->
  CD X /\ (forall w, R X w -> is_bot w = false -> exists r1, gw Γ w r1 /\ ValueTypedChain.rredc (Σ := Σ) Γ y r1).
Proof.
  pose proof HS as (wfΣ & hInj & _). intros [HD H]. split; [exact HD|]. intros w Hw Eb.
  destruct (H w Hw Eb) as (r1 & Hr1 & rr). exists r1. split; [exact Hr1|exact (VGReduct.rred_rredc wfΣ hInj rr)].
Qed.

Lemma plug_goodX (sn : EngineSpec.SN Σ) Γ : forall K x t, pframes Γ x K t -> forall A h,
  typing Σ Γ t A -> LV Γ t -> gw Γ h x ->
  ValueTreeOpsDomain.plug_dom PQ K h /\
  forall v', R (plug_body ev PQ K h) (Some v') -> exists r', gw Γ v' r' /\ ValueTypedChain.rredc (Σ := Σ) Γ t r'.
Proof.
  pose proof HS as (wfΣ & hInj & _).
  induction K as [|Fr K IH]; intros x t D A h ht HLt Hh.
  - assert (Et : x = t) by (inversion D; reflexivity). subst t.
    split; [exact I|]. intros v' Hr. cbn [plug_body] in Hr. apply PartialLazy.orec_returns_ret_inv in Hr.
    injection Hr as <-. exists x. split; [exact Hh|apply ValueTypedChain.rredc_refl].
  - assert (step : forall y, pframes Γ y K t ->
              CD (plug_frame_t ev PQ Fr h) /\
             (forall w, R (plug_frame_t ev PQ Fr h) w -> is_bot w = false -> exists r1, gw Γ w r1 /\ ValueTypedChain.rredc (Σ := Σ) Γ y r1) ->
              ValueTreeOpsDomain.plug_dom PQ (Fr :: K) h /\
             forall v', R (plug_body ev PQ (Fr :: K) h) (Some v') -> exists r', gw Γ v' r' /\ ValueTypedChain.rredc (Σ := Σ) Γ t r').
    { intros y D' [HD Hres].
      assert (Hnext : forall w, R (plug_frame_t ev PQ Fr h) w -> is_bot w = false ->
                ValueTreeOpsDomain.plug_dom PQ K w /\
               forall v', R (plug_body ev PQ K w) (Some v') -> exists r', gw Γ v' r' /\ ValueTypedChain.rredc (Σ := Σ) Γ t r').
      { intros w Hw Eb. destruct (Hres w Hw Eb) as (r1 & Hr1 & R1).
        pose proof (proj1 Hr1) as (_ & _ & _ & HL1 & _).
        destruct (pframes_rred D' HLt r1 (ValueTypedChain.rredc_reds_a R1) HL1) as (t' & D'' & [R'] & HL').
        pose proof (R'c := ValueTypedChain.rredc_of_reds_a wfΣ hInj R').
        destruct (ValueTypedChain.rredc_conv R'c ht) as [[ht' _]].
        destruct (IH r1 t' D'' A w ht' HL' Hr1) as [Hd2 Hr2]. split; [exact Hd2|].
        intros v' Hv'. destruct (Hr2 v' Hv') as (r' & Hr' & R2).
        exists r'. split; [exact Hr'|exact (ValueTypedChain.rredc_trans wfΣ R'c R2)]. }
      split.
      - cbn [ValueTreeOpsDomain.plug_dom]. split; [exact HD|]. intros w Hw Eb. exact (proj1 (Hnext w Hw Eb)).
      - intros v' Hr. cbn [plug_body] in Hr.
        destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hr) as (w & Hw & Hk).
        destruct (is_bot w) eqn:Eb.
        + apply PartialLazy.orec_returns_ret_inv in Hk. discriminate.
        + exact (proj2 (Hnext w Hw Eb) v' Hk). }
    clear IH. remember (Fr :: K) as KK eqn:EK. revert ht HLt step.
    destruct D as [|vs args K0 t0 Hvs D'|p u pars s K0 t0 D'|fixapp na sA sB A0 B0 f K0 t0 Hf D'
      |ci p brs mdecl idecl ci' u pars pinvs pn pred brs' K0 t0 Hdecl Hcw D']; intros ht HLt step;
      [discriminate EK|..]; injection EK as <- <-.
    + destruct (pframes_typed D' ht) as (C & [hC]).
      apply (step _ D'). change (plug_frame_t ev PQ (FApp vs) h) with (ev F0 mr (ValueCall.Eapply (vp_G Q) h vs)).
      apply frame_rredc. exact (ValueTreeGoodPlug.ap_frame_g HS hInjA snA Q Hrf hNorm sn Γ x args C h vs hC (proj1 Hh)
               (ValueTreeGood.gwit_good _ _ _ _ Hh) (gw_rw_all _ _ _ Hvs) (gw_good_all2 _ _ _ Hvs)).
    + destruct (pframes_typed D' ht) as (C & [hC]).
      pose proof (pframes_leaves D' HLt) as HLn. cbn [trans] in HLn. rewrite LazyReflect.lv_proj in HLn.
      apply Forall_cons_iff in HLn as [HLp HLn]. apply Forall_cons_iff in HLn as [HLi _].
      apply (step _ D').
      apply frame_rredc. exact (ValueTreeGoodPlug.proj_frame_g HS hInjA snA Q Hrf hNorm sn Γ p u pars s x h C Hh hC (conj HLp HLi)).
    + destruct (pframes_typed D' ht) as (C & [hC]).
      apply (step _ D'). change (plug_frame_t ev PQ (FFix fixapp) h) with (ev F0 mr (ValueCall.Eapply (vp_G Q) fixapp [h])).
      change (tApp na sA sB A0 B0 f x) with (mkApps f [mk_app_annot na sA sB A0 B0 x]) in hC |- *.
      apply frame_rredc. exact (ValueTreeGoodPlug.ap_frame_g HS hInjA snA Q Hrf hNorm sn Γ f [mk_app_annot na sA sB A0 B0 x] C fixapp [h] hC
               (proj1 Hf) (ValueTreeGood.gwit_good _ _ _ _ Hf)
               (Forall2_cons _ _ (proj1 Hh) (Forall2_nil _)) (Forall_cons _ (ValueTreeGood.gwit_good _ _ _ _ Hh) (Forall_nil _))).
    + destruct (pframes_typed D' ht) as (C & [hC]).
      exact (step _ D' (case_frame_gX sn Γ ci p brs ci' u pars pinvs pn pred brs' x h C Hcw Hh hC (pframes_leaves D' HLt))).
Qed.

(** [H_plug] on the frames read on good witnesses. *)
Theorem H_plug_ok_pf (sn : EngineSpec.SN Σ) Γ x K t h : pframes Γ x K t ->
  endpoint_ok (Σ := Σ) (declarations := declarations) Q Γ t -> gw Γ h x ->
  Dm (ValueCall.Cplug PQ K h) /\
  forall v', PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cplug PQ K h) (Some v') ->
    exists r', gw Γ v' r' /\ ValueTypedChain.rredc (Σ := Σ) Γ t r'.
Proof.
  intros D [(A & [ht]) HLt] Hh. destruct (plug_goodX sn Γ K x t D A h ht HLt Hh) as [Hd Hr].
  split; [exact (proj2 (ValueTreeOpsDomain.plug_domain PQ K h) Hd)|].
  intros v' Hg. unfold PartialLazy.graph in Hg.
  change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Cplug PQ K h)
    (plug_body ev PQ K h) (Some v')) in Hg.
  exact (Hr v' (PartialLazy.orec_graph_returns _ _ _ _ Hg)).
Qed.

End PlugX.

(** ** 5. The Iface's [H_plug_spec] at [wit := gwit Q]

    The Iface ([ValueTreeDomain], generic in [wit] since urp-u7root) read at
    [wit := ValueTreeGood.gwit Q]: the Iface's frames give [pframes]; the closures of
    [rcase_of] are not read by the plug. *)

Lemma gxframes_pframes {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations} (Q : vprog) Γ x K t :
  ValueTreeDomain.xframes_of (Σ := Σ) (declarations := declarations) Q (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q) Γ x K t ->
  pframes (Σ := Σ) (declarations := declarations) Q Γ x K t.
Proof.
  induction 1 as [|x vs args K t hvs fo ih|x p u pars s K t fo ih|x fixapp na sA sB A B f K t hf fo ih
    |x ci p brs mdecl idecl pars pinvs pred brs' K t hd hc fo ih].
  - constructor.
  - econstructor; eassumption.
  - econstructor; eassumption.
  - econstructor; eassumption.
  - destruct hc as (_ & _ & _ & _ & _ & hcw). econstructor; eassumption.
Qed.

(** **[H_plug_ok_g']**: the Iface's [H_plug_spec] at [wit := gwit Q], under the op-side premises. *)
Theorem H_plug_ok_g' {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}
  (HS : spec_env (Σ := Σ) (declarations := declarations))
  (hInjA : forall φ, ∥ Property1 (Σ.1, φ) ∥) (snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥)
  (Q : vprog) (Hrf : ValueTreeVerdict.refuel Q)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (sn : EngineSpec.SN Σ) :
  ValueTreeDomain.H_plug_spec (Σ := Σ) (declarations := declarations) Q (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).
Proof.
  intros Γ x K t h D He Hh.
  exact (H_plug_ok_pf HS hInjA snA Q Hrf hNorm sn Γ x K t h (gxframes_pframes Q Γ x K t D) He Hh).
Qed.
