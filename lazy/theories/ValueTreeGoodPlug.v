(* Distributed under the terms of the MIT license. *)
(** * ValueTreeGoodPlug.v — WP-urp-u7pl: [H_plug] for [gwit]
    (the repaired [ValueTreeDomain.H_plug_spec]: premises [vframe_ok] and
    [frames_wit], here with [wit := gwit]).  Gate [lazy/gates/WP-urp-u7pl.md].

    Frame by frame ([plug_domain]): an application or fixpoint frame is one
    [Eapply] of good values ([ap_good], witness by [apply_red]); a
    projection frame is [ev_good] on [Iproj … (Irel 0)] in [[h]] (Acc from
    [canon_acc] of the projection, as [rplug_proj]); a case frame is
    [ev_good] on the frame's re-run code (from [case_frame_ok]'s
    [switch_term], as [rplug_case]).  The witnesses of the frames' results
    are [VGReductPlug]'s [rplug_proj]/[rplug_case] at the run's fuel;
    the rest of the stack by [rframes_red] and induction. *)
From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv GIdx ILLazySound ILLazyTerm ILLazyTree.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontFacts LazyReflect LazyReadback LazyReadbackFacts.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueRep VGInstance VGOps VGView VGSteps VGPlugHolds VGReduct
  VGReductPlug ValueTreeDomain.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require PartialLazy PartialLazyFuel ValueCall ValueTreeEngine ValueTreeOps ValueTreeVerdict
  ValueTreeOpsDomain ValueTreeGood ValueTreeGoodInject VGWhnf VGInject LazyEngine.
From MetaRocq.Lazy Require Import VGTree.

Set Default Goal Selector "!".

(** ** 1. Transfer between programs with the same stripped program

    [Q2] with [strip_lazy Q2 = strip_lazy Q1] and its own load fact
    ([vctx_ok] at [Q2]'s fuel) has the same witnesses, holds, closures
    and case frames as [Q1]: these read [Q] only through its stripped
    fields and [vctx_ok].  (For [vframe_okR]: the frames' [vframe_ok] at a
    refuelled program, WP-urp-u7v2.) *)

(** The load fact of a program ([vctx_ok]'s fuel-dependent conjunct). *)
Definition vloaded (Q : vprog) : Prop :=
  LazyEngine.reduce_front (vp_fuel Q) (vp_decls Q) (vp_ctx Q) (vp_goal Q) = Some (vp_P Q).

Lemma vctx_loaded decls Q Γ : vctx_ok decls Q Γ -> vloaded Q.
Proof. intros (_ & Er & _). exact Er. Qed.

Section Transfer.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Variables Q1 Q2 : vprog.
Hypothesis Est : ValueCall.strip_lazy Q2 = ValueCall.strip_lazy Q1.
Hypothesis Hl2 : vloaded Q2.

Lemma tr_P : vp_P Q2 = vp_P Q1.
Proof. exact (f_equal ValueCall.pp_P Est). Qed.
Lemma tr_decls : vp_decls Q2 = vp_decls Q1.
Proof. exact (f_equal ValueCall.pp_decls Est). Qed.
Lemma tr_ctx : vp_ctx Q2 = vp_ctx Q1.
Proof. exact (f_equal ValueCall.pp_ctx Est). Qed.
Lemma tr_delta : vp_delta Q2 = vp_delta Q1.
Proof. exact (f_equal ValueCall.pp_delta Est). Qed.
Lemma tr_G : vp_G Q2 = vp_G Q1.
Proof. exact (f_equal ValueCall.pp_G Est). Qed.
Lemma tr_vF : vF Q2 = vF Q1.
Proof. unfold vF. rewrite tr_delta, tr_P. reflexivity. Qed.
Lemma tr_vtbd : vtbd Q2 = vtbd Q1.
Proof. unfold vtbd. rewrite tr_P, tr_ctx. reflexivity. Qed.
Lemma tr_vL : vL Q2 = vL Q1.
Proof. unfold vL. rewrite tr_P, tr_ctx. reflexivity. Qed.
Lemma tr_vdec : vdec Q2 = vdec Q1.
Proof. unfold vdec. rewrite tr_vtbd. reflexivity. Qed.
Lemma tr_vfresh_args : VGInject.vfresh_args Q2 = VGInject.vfresh_args Q1.
Proof. unfold VGInject.vfresh_args, vfresh. rewrite tr_P, tr_ctx. reflexivity. Qed.
Lemma tr_vapply n : VGOps.vapply n Q2 = VGOps.vapply n Q1.
Proof. unfold VGOps.vapply. rewrite tr_vF, tr_P, tr_G. reflexivity. Qed.
Lemma tr_plug_frame n : plug_frame n Q2 = plug_frame n Q1.
Proof. unfold plug_frame. rewrite tr_vF, tr_P, tr_G. reflexivity. Qed.

Lemma tr_ctx_ok d Γ : vctx_ok d Q1 Γ -> vctx_ok d Q2 Γ.
Proof.
  intros (Ed & _ & Γ0 & Δ & E & Et & Ha). split; [rewrite tr_decls; exact Ed|]. split; [exact Hl2|].
  exists Γ0, Δ. rewrite tr_ctx. split; [exact E|split; [exact Et|exact Ha]].
Qed.

Lemma tr_vwit Γ v t : vwit Σ Q1 Γ v t -> vwit Σ Q2 Γ v t.
Proof. unfold vwit. rewrite tr_decls, tr_vtbd, tr_vL. exact id. Qed.

Lemma tr_vholds d Γ v t : vholds Σ d Q1 Γ v t -> vholds Σ d Q2 Γ v t.
Proof.
  intros (Hc & Hw & [Hr] & Hd). split; [exact (tr_ctx_ok d Γ Hc)|]. rewrite tr_vF, tr_P, tr_vdec.
  split; [exact Hw|]. split; [constructor; exact (tr_vwit Γ v t Hr)|exact Hd].
Qed.

Lemma tr_vorigin Γ t A v : VGOps.vorigin (Σ := Σ) (declarations := declarations) Q1 Γ t A v ->
  VGOps.vorigin (Σ := Σ) (declarations := declarations) Q2 Γ t A v.
Proof. intros (u & Hu & c). exists u. split; [exact (tr_vholds declarations Γ v u Hu)|exact c]. Qed.

Lemma tr_rwit Γ v r : rwit (Σ := Σ) (declarations := declarations) Q1 Γ v r -> rwit (Σ := Σ) (declarations := declarations) Q2 Γ v r.
Proof.
  intros (Hc & Hw & Hd & HL & hr). split; [exact (tr_ctx_ok declarations Γ Hc)|].
  unfold rwit. rewrite tr_vF, tr_P, tr_vtbd, tr_vL, tr_decls. split; [exact Hw|split; [exact Hd|split; [exact HL|exact hr]]].
Qed.

End Transfer.

Section Transfer2.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Variables Q1 Q2 : vprog.
Hypothesis Est : ValueCall.strip_lazy Q2 = ValueCall.strip_lazy Q1.
Hypothesis Hl1 : vloaded Q1.
Hypothesis Hl2 : vloaded Q2.

Lemma tr_holds_clos Γ c Δ b : VGInject.vholds_clos Σ declarations Q1 Γ c Δ b -> VGInject.vholds_clos Σ declarations Q2 Γ c Δ b.
Proof.
  intros (H1 & H2 & H3). split; [|split].
  - intros n B v' a w hb E. rewrite (tr_vapply Q1 Q2 Est), (tr_vfresh_args Q1 Q2 Est) in E.
    destruct (H1 n B v' a w hb E) as [o]. constructor. exact (tr_vorigin Q1 Q2 Est Hl2 _ _ _ _ o).
  - intros n vs ts C v' Hvs sl hC E. rewrite (tr_vapply Q1 Q2 Est) in E.
    assert (Hvs1 : Forall2 (fun v t => vholds Σ declarations Q1 Γ v t) vs ts).
    { eapply Forall2_impl; [exact Hvs|]. intros v t H. exact (tr_vholds Q2 Q1 (eq_sym Est) Hl1 _ _ _ _ H). }
    destruct (H2 n vs ts C v' Hvs1 sl hC E) as [o]. constructor. exact (tr_vorigin Q1 Q2 Est Hl2 _ _ _ _ o).
  - rewrite (tr_vtbd Q1 Q2 Est), (tr_vL Q1 Q2 Est). exact H3.
Qed.

Lemma tr_pcase_of Γ ci p brs mdecl idecl pars pinvs pred brs' :
  pcase_of Σ declarations Q1 Γ ci p brs mdecl idecl pars pinvs pred brs' ->
  pcase_of Σ declarations Q2 Γ ci p brs mdecl idecl pars pinvs pred brs'.
Proof.
  intros (Hpars & Hpinvs & Hpred & Hlen & Hbrs).
  split; [|split; [|split; [|split]]].
  - eapply Forall2_impl; [exact Hpars|]. intros v t H. exact (tr_vholds Q1 Q2 Est Hl2 _ _ _ _ H).
  - eapply Forall2_impl; [exact Hpinvs|]. intros v t H. exact (tr_vholds Q1 Q2 Est Hl2 _ _ _ _ H).
  - intros Ha. exact (tr_holds_clos _ _ _ _ (Hpred Ha)).
  - exact Hlen.
  - intros i names b br cdecl E1 E2 E3. destruct (Hbrs i names b br cdecl E1 E2 E3) as [En Hb].
    split; [exact En|]. intros Ha. exact (tr_holds_clos _ _ _ _ (Hb Ha)).
Qed.

End Transfer2.

Section Plug.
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
Local Abbreviation ng := (LazyFront.lp_ng (vp_P Q)).
Local Abbreviation PQ := (ValueCall.strip_lazy Q).
Local Abbreviation gw := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation rw := (rwit (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation canonQ Γ t := (ValueOrigin.canon (decls := declarations) (vtbd Q #|Γ|) (trans t)).
Local Abbreviation kΓ Γ := (ng + #|Γ|).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation Dm := (PartialLazy.domain ValueTreeEngine.ebody).
Local Abbreviation CD := (PartialLazy.comp_domain ValueTreeEngine.ebody).
Local Abbreviation R := (PartialLazy.orec_returns ValueTreeEngine.ebody).
Local Abbreviation ev := ILLazyTree.ev_body.

(** [ValueTreeDomain.frames_wit] at [wit := gwit]. *)
Definition gframes_wit (Γ : context) (K : list (vframe tvalue)) : Prop :=
  Forall (fun F => match F with
                   | FApp vs => Forall (fun v => exists a, gw Γ v a) vs
                   | FFix f => exists a, gw Γ f a
                   | _ => True end) K.

(** A frame good at some program with the same stripped program and its own
    load fact (the [vframe_okR] of WP-urp-u7v2's repair). *)
Definition gframe_okR (Γ : context) (Fr : vframe tvalue) : Prop :=
  exists Q', ValueCall.strip_lazy Q' = ValueCall.strip_lazy Q /\ vloaded Q' /\
    vframe_ok (declarations := declarations) Q' Γ Fr.

Lemma gframe_okR_of Γ Fr : vctx_ok declarations Q Γ -> vframe_ok (declarations := declarations) Q Γ Fr -> gframe_okR Γ Fr.
Proof. intros Hc H. exists Q. split; [reflexivity|split; [exact (vctx_loaded _ _ _ Hc)|exact H]]. Qed.

Lemma gw_good_all Γ vs : Forall (fun v => exists a, gw Γ v a) vs -> Forall (ValueTreeGood.good Q (kΓ Γ)) vs.
Proof.
  intros H. apply Forall_forall. intros v Hv. destruct (proj1 (Forall_forall _ _) H v Hv) as (a & Ha).
  exact (ValueTreeGood.gwit_good _ _ _ _ Ha).
Qed.

(** One [Eapply] of good values on witnesses of an application spine. *)
Lemma ap_frame_g (sn : EngineSpec.SN Σ) Γ f args C v vs : typing Σ Γ (mkApps f args) C -> rw Γ v f ->
  ValueTreeGood.good Q (kΓ Γ) v ->
  Forall2 (fun v a => rw Γ v a) vs (map aa_arg args) -> Forall (ValueTreeGood.good Q (kΓ Γ)) vs ->
  CD (ev F0 mr (ValueCall.Eapply (vp_G Q) v vs)) /\
  forall w, R (ev F0 mr (ValueCall.Eapply (vp_G Q) v vs)) w -> is_bot w = false ->
    exists r', gw Γ w r' /\ rred (Σ := Σ) Γ (mkApps f args) r'.
Proof.
  intros ht Hv Hg Hvs' Hgs.
  pose proof Hv as (Hc & Hw & Hdf & HLf & _). destruct (rwit_args _ _ Hvs') as (Hws & Hds & HLs).
  pose proof (typing_wf_local ht) as wf.
  assert (Hcode : IL.mkIApps (canonQ Γ f) (map (fun x => canonQ Γ x) (map aa_arg args)) = canonQ Γ (mkApps f args)).
  { unfold ValueOrigin.canon. rewrite trans_mkApps, LazyReflect.tr_mkApps, !map_map. reflexivity. }
  assert (HLS : Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans (mkApps f args)))).
  { rewrite trans_mkApps, LazyReflect.lv_mkApps. apply List.Forall_app. split; [exact HLf|].
    apply LazyReflect.Forall_concat_map_intro. rewrite <- map_map with (g := trans) (f := aa_arg).
    apply LazyReflect.Forall_map_intro. exact HLs. }
  assert (HA : Acc (fun u v => ILRed.cred (ILMachine.mr_rd mr) (LazyFront.lp_glob (vp_P Q)) (LazyFront.lp_F (vp_P Q)) v u)
                 (IL.mkIApps (canonQ Γ f) (map (fun x => canonQ Γ x) (map aa_arg args))))
    by (rewrite Hcode; exact (ValueTreeGood.canon_acc HS Q sn Γ _ C Hc ht HLS)).
  destruct (ValueTreeGood.ap_good HS hInjA snA Q Hrf Γ (kΓ Γ) v vs _ _ Hc wf ltac:(lia) (vtwf_twf _ _ Hw) Hg (Forall_impl Hws (vtwf_twf Q)) Hgs Hdf Hds HA)
    as [Hd Hr].
  split; [exact (proj1 (ValueTreeOpsDomain.ev_domain _ _ _) Hd)|].
  intros w Hw1 Eb. apply ValueTreeGood.returns_ev in Hw1. destruct (Hr w Hw1) as [_ Hgw].
  destruct (ValueTreeGood.ev_graph_fuel _ _ _ w Hw1) as [n0 Hn0]. specialize (Hn0 n0 (le_n _)).
  ILLazyTree.run_fold_in Hn0.
  assert (Ea : VGOps.vapply n0 Q v vs = Some w) by (unfold VGOps.vapply; rewrite Hn0, Eb; reflexivity).
  destruct (apply_red HS hNorm n0 Q Γ f args C v vs w ht Hv Hvs' Ea) as (r' & Hr' & rr).
  exists r'. split; [split; [exact Hr'|exact Hgw]|exact rr].
Qed.

(** A projection frame: [ev_good] on [Iproj … (Irel 0)] in [[h]]. *)
Lemma proj_frame_g (sn : EngineSpec.SN Σ) Γ p u pars s x h C : gw Γ h x -> typing Σ Γ (tProj p u pars s x) C ->
  vframe_ok (declarations := declarations) Q Γ (FProj p) ->
  CD (plug_frame_t ev PQ (FProj p) h) /\
  forall w, R (plug_frame_t ev PQ (FProj p) h) w -> is_bot w = false ->
    exists r', gw Γ w r' /\ rred (Σ := Σ) Γ (tProj p u pars s x) r'.
Proof.
  intros [Hh Hg] ht Hfr. pose proof Hh as (Hc & Hw & Hd & HL & _). pose proof Hfr as [HLp HLi].
  pose proof (typing_wf_local ht) as wf.
  set (c := IL.Iproj (LazyFront.tb_proj (LazyFront.lp_tb (vp_P Q)) p) (IL.Irel 0)).
  assert (Hcode : ILDecode.dsubst [canonQ Γ x] 0 c = canonQ Γ (tProj p u pars s x)).
  { unfold c, ValueOrigin.canon. cbn [trans]. rewrite LazyReflect.tr_proj. reflexivity. }
  assert (HLS : Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans (tProj p u pars s x)))).
  { cbn [trans]. rewrite LazyReflect.lv_proj. constructor; [exact HLp|constructor; [exact HLi|exact HL]]. }
  assert (He : ILLazyTerm.envh (ValueTreeGood.good Q (kΓ Γ)) (IL.fvs 0 c) [h]).
  { intros i v _ Hv. destruct i as [|i]; [injection Hv as <-; exact Hg|destruct i; discriminate]. }
  assert (HA : Acc (fun u v => ILRed.cred (ILMachine.mr_rd mr) (LazyFront.lp_glob (vp_P Q)) (LazyFront.lp_F (vp_P Q)) v u)
                 (ILDecode.dsubst [canonQ Γ x] 0 c))
    by (rewrite Hcode; exact (ValueTreeGood.canon_acc HS Q sn Γ _ C Hc ht HLS)).
  destruct (ValueTreeGood.ev_good HS hInjA snA Q Hrf Γ (kΓ Γ) c [h] [canonQ Γ x] Hc wf ltac:(lia)
              (Forall_cons _ (vtwf_twf _ _ Hw) (Forall_nil _)) He (ILLazyDecode.tds_cons _ _ _ _ Hd ILLazyDecode.tds_nil) HA
              eq_refl eq_refl (Forall_nil _)) as [HD Hr].
  change (plug_frame_t ev PQ (FProj p) h) with
    (PartialLazy.orec_bind (ev F0 mr (ValueCall.Eeval (vp_G Q) c [h] [])) (fun w => PartialLazy.o_ret (force_val w))).
  split.
  { apply ValueTreeOpsDomain.comp_domain_bind; [exact (proj1 (ValueTreeOpsDomain.ev_domain _ _ _) HD)|intros; exact I]. }
  intros w Hw1 Eb. destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hw1) as (w0 & Hw0 & Hk).
  apply PartialLazy.orec_returns_ret_inv in Hk. subst w.
  apply ValueTreeGood.returns_ev in Hw0. destruct (Hr w0 Hw0) as (_ & _ & _ & Hgw).
  destruct (ValueTreeGood.ev_graph_fuel _ _ _ w0 Hw0) as [n0 Hn0]. specialize (Hn0 n0 (le_n _)).
  ILLazyTree.run_fold_in Hn0.
  assert (Ef : plug_frame n0 Q (FProj p) h = force_val w0) by (cbn [plug_frame]; unfold whnf; rewrite <- Hn0; reflexivity).
  rewrite <- Ef in Eb |- *. rewrite <- Ef in Hgw.
  destruct (rplug_proj HS hNorm n0 Q Γ p u pars s x h C Hh ht Hfr Eb) as (r' & Hr' & rr).
  exists r'. split; [split; [exact Hr'|exact Hgw]|exact rr].
Qed.

(** A case frame: [ev_good] on the frame's re-run code ([case_frame_ok]'s
    [switch_term] with the scrutinee [Irel 0]) in [[h]], as [rplug_case]. *)
Lemma case_frame_gR (sn : EngineSpec.SN Σ) Q' Γ ci p brs mdecl idecl pars pinvs pred brs' x0 h C :
  ValueCall.strip_lazy Q' = ValueCall.strip_lazy Q -> vloaded Q' ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  pcase_of Σ declarations Q Γ ci p brs mdecl idecl pars pinvs pred brs' ->
  case_letfree ci p brs mdecl idecl ->
  gw Γ h x0 -> typing Σ Γ (tCase ci p x0 brs) C ->
  vframe_ok (declarations := declarations) Q' Γ (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') ->
  CD (plug_frame_t ev PQ (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h) /\
  forall w, R (plug_frame_t ev PQ (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h) w ->
    is_bot w = false -> exists r', gw Γ w r' /\ rred (Σ := Σ) Γ (tCase ci p x0 brs) r'.
Proof.
  intros Est Hl' Hdecl Hco Hx [Hh Hg] ht Hok. pose proof Hh as (Hc & Hw & Hd & HL & [((B & hr) & _)]).
  pose proof HS as (wfΣ & hInj & translated). pose proof (typing_wf_local ht) as wf.
  pose proof (tr_rwit Q Q' Est Hl' Γ h x0 Hh) as Hh'. pose proof Hh' as (Hc' & _ & _ & HL' & _).
  pose proof (tr_pcase_of Q Q' Est (vctx_loaded _ _ _ Hc) Hl' Γ ci p brs mdecl idecl pars pinvs pred brs' Hco) as Hco'.
  destruct (inst_at HS Q' Γ Hc' wf) as [FO Emr].
  pose proof Hok as Hok'. cbn [vframe_ok] in Hok'.
  destruct Hok' as (ci_c & pars_c & pr_c & brs_c & rho & es & ci0 & p0 & c0 & brs0 & Efr & Hes & pf0 & HL0 & Ets).
  pose proof Efr as Efr'.
  unfold VGView.case_frame in Efr. destruct (LazyFront.tb_inst_of (LazyFront.lp_tb (vp_P Q')) (IL.ci_inst_i ci_c)) as [u1 o].
  destruct (split_pars o _) as [pv pinv]. injection Efr as _ _ _ _ Epn Epred Ebrs.
  unfold case_pred in Epred. destruct #|IL.ci_pnames ci_c| as [|k] eqn:Ek.
  { (* a predicate without binders: the frame is [Tbot] *)
    assert (Et : plug_frame_t ev PQ (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h =
                 PartialLazy.o_ret Tbot) by (rewrite Epred; reflexivity).
    rewrite Et. split; [exact I|]. intros w Hw1 Eb. apply PartialLazy.orec_returns_ret_inv in Hw1. subst w. discriminate. }
  assert (Ek' : #|p.(pcontext)| = S k) by (rewrite <- (length_map decl_name), Epn; exact Ek).
  set (Sc := tCase ci p x0 brs) in *.
  pose proof (case_frame_decode HS Q' Γ ci p x0 brs C mdecl idecl pars pinvs pred brs' ci_c pars_c pr_c brs_c rho es k
    (trans x0) Hc' ht Hdecl Hco' Hx Hes Epred Ek' Ebrs) as Edec.
  pose proof (dec_case_frame Q' #|Γ| ci_c pars_c pr_c brs_c rho es
    (ValueOrigin.canon (decls := declarations) (vtbd Q' #|Γ|) (trans x0)) Hes) as Edec'.
  rewrite <- Efr', (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr HL'), Edec in Edec'.
  apply some_eq in Edec'.
  pose proof (back Q' Γ FO _ 0 pf0 HL0) as E0. rewrite Ets in E0.
  rewrite (img_switch_swap _ _ _ _ _ _ (LazyFront.trans_at declarations (vtbd Q' #|Γ|) lvl LazyFront.strict_policy 0 c0)),
    E0, (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr HL') in Edec'.
  rewrite (tr_vtbd Q Q' Est) in Ets. rewrite (tr_vL Q Q' Est) in HL0.
  assert (ES : trans Sc = Ast.tCase ci0 p0 (trans x0) brs0) by exact Edec'.
  assert (ECS : canonQ Γ Sc = ILDecode.switch_term es ci_c pars_c pr_c (canonQ Γ x0) brs_c).
  { unfold ValueOrigin.canon. rewrite ES, (ts_case_swap _ _ _ 0 ci0 p0 (trans x0) c0 brs0), Ets. reflexivity. }
  assert (HLS : Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans Sc))).
  { rewrite ES. apply Forall_forall. intros l Hl.
    destruct (lv_case_swap _ _ 0 ci0 p0 (trans x0) c0 brs0 l Hl) as [H1|H1].
    - exact (proj1 (Forall_forall _ _) HL0 l H1).
    - exact (proj1 (Forall_forall _ _) HL l H1). }
  destruct (VGWhnf.canon_scoped HS Q Γ Sc C Hc ht HLS) as [Hcl Hfx]. rewrite ECS in Hcl, Hfx.
  assert (Hst : IL.strip (ILDecode.switch_term es ci_c pars_c pr_c (canonQ Γ x0) brs_c) =
                ILDecode.switch_term es ci_c pars_c pr_c (canonQ Γ x0) brs_c).
  { rewrite <- ECS. unfold ValueOrigin.canon. apply LazyReflect.strip_tr. }
  destruct (rerun_code es ci_c pars_c pr_c brs_c (canonQ Γ x0) #|rho| (LazyReadbackFacts.trbws_length _ _ Hes) Hst Hcl)
    as [EC1 EC2].
  set (c := ILDecode.switch_term es ci_c pars_c pr_c (IL.Irel 0) brs_c) in *.
  assert (Hcl1 : IL.iclosed 1 c = true).
  { unfold c, ILDecode.switch_term in Hcl |- *. rewrite ILDecode.iclosed_case_scr in Hcl |- *.
    apply andb_prop in Hcl as [Hcl _]. rewrite (IL.iclosed_up _ 0 1 ltac:(lia) Hcl). reflexivity. }
  assert (Hfx1 : IL.ifix_ok c = true).
  { unfold c, ILDecode.switch_term in Hfx |- *. rewrite ILLazySound.ifix_ok_case_scr in Hfx |- *.
    apply andb_prop in Hfx as [Hfx _]. rewrite Hfx. reflexivity. }
  assert (Ecode : ILDecode.dsubst [canonQ Γ x0] 0 c = canonQ Γ Sc) by (rewrite EC2, ECS; reflexivity).
  assert (Hat : Forall (fun g => GIdx.gidx_to_nat g < kΓ Γ) (IL.atoms_of c)).
  { pose proof (ValueTreeGood.canon_atoms HS Q Γ Sc C Hc ht HLS) as HAt. rewrite <- Ecode in HAt.
    apply Forall_forall. intros g Hgi. apply (proj1 (Forall_forall _ _) HAt).
    unfold ILDecode.dsubst. apply ValueTreeGoodInject.atoms_of_isubst_r. rewrite IL.atoms_of_strip. exact Hgi. }
  assert (He : ILLazyTerm.envh (ValueTreeGood.good Q (kΓ Γ)) (IL.fvs 0 c) [h]).
  { intros i v _ Hv. destruct i as [|i]; [injection Hv as <-; exact Hg|destruct i; discriminate]. }
  assert (HA : Acc (fun u v => ILRed.cred (ILMachine.mr_rd mr) (LazyFront.lp_glob (vp_P Q)) (LazyFront.lp_F (vp_P Q)) v u)
                 (ILDecode.dsubst [canonQ Γ x0] 0 c))
    by (rewrite Ecode; exact (ValueTreeGood.canon_acc HS Q sn Γ _ C Hc ht HLS)).
  destruct (ValueTreeGood.ev_good HS hInjA snA Q Hrf Γ (kΓ Γ) c [h] [canonQ Γ x0] Hc wf ltac:(lia)
              (Forall_cons _ (vtwf_twf _ _ Hw) (Forall_nil _)) He (ILLazyDecode.tds_cons _ _ _ _ Hd ILLazyDecode.tds_nil) HA
              Hcl1 Hfx1 Hat) as [HD Hr].
  assert (Et : plug_frame_t ev PQ (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h =
               PartialLazy.orec_bind (ev F0 mr (ValueCall.Eeval (vp_G Q) c [h] [])) (fun w => PartialLazy.o_ret (force_val w))).
  { rewrite Epred. cbn [plug_frame_t case_code]. rewrite Hes, EC1. reflexivity. }
  assert (Ef : forall n, plug_frame n Q (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h =
                         whnf F0 mr gr_none hk_none n (vp_G Q) c [h]).
  { intros n. rewrite Epred. cbn [plug_frame case_code]. rewrite Hes, EC1. reflexivity. }
  rewrite Et. split.
  { apply ValueTreeOpsDomain.comp_domain_bind; [exact (proj1 (ValueTreeOpsDomain.ev_domain _ _ _) HD)|intros; exact I]. }
  intros w Hw1 Eb. destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hw1) as (w0 & Hw0 & Hk).
  apply PartialLazy.orec_returns_ret_inv in Hk. subst w.
  apply ValueTreeGood.returns_ev in Hw0. destruct (Hr w0 Hw0) as (_ & _ & _ & Hgw).
  destruct (ValueTreeGood.ev_graph_fuel _ _ _ w0 Hw0) as [n0 Hn0]. specialize (Hn0 n0 (le_n _)).
  ILLazyTree.run_fold_in Hn0.
  assert (Ef0 := Ef n0). unfold whnf in Ef0. rewrite Hn0 in Ef0.
  rewrite <- Ef0 in Eb, Hgw |- *.
  rewrite <- (tr_plug_frame Q Q' Est) in Eb |- *.
  destruct (rplug_case HS hNorm n0 Q' Γ ci p brs mdecl idecl pars pinvs pred brs' x0 h C Hdecl Hco' Hx Hh' ht Hok Eb) as (r' & Hr' & rr).
  rewrite (tr_plug_frame Q Q' Est) in Hr' |- *.
  exists r'. split; [split; [exact (tr_rwit Q' Q (eq_sym Est) (vctx_loaded _ _ _ Hc) _ _ _ Hr')|exact Hgw]|exact rr].
Qed.

Lemma case_frame_g (sn : EngineSpec.SN Σ) Γ ci p brs mdecl idecl pars pinvs pred brs' x0 h C :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  pcase_of Σ declarations Q Γ ci p brs mdecl idecl pars pinvs pred brs' ->
  case_letfree ci p brs mdecl idecl ->
  gw Γ h x0 -> typing Σ Γ (tCase ci p x0 brs) C ->
  vframe_ok (declarations := declarations) Q Γ (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') ->
  CD (plug_frame_t ev PQ (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h) /\
  forall w, R (plug_frame_t ev PQ (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h) w ->
    is_bot w = false -> exists r', gw Γ w r' /\ rred (Σ := Σ) Γ (tCase ci p x0 brs) r'.
Proof.
  intros Hdecl Hco Hx Hh. pose proof (proj1 Hh) as (Hc & _).
  exact (case_frame_gR sn Q Γ ci p brs mdecl idecl pars pinvs pred brs' x0 h C eq_refl (vctx_loaded _ _ _ Hc) Hdecl Hco Hx Hh).
Qed.

(** The plug, frame by frame (induction on the stack, as [plug_red]). *)
Lemma plug_good (sn : EngineSpec.SN Σ) Γ : forall K x t (D : rframes_of (Σ := Σ) (declarations := declarations) Q Γ x K t) A h,
  Forall (gframe_okR Γ) K -> gframes_wit Γ K -> typing Σ Γ t A -> gw Γ h x ->
  ValueTreeOpsDomain.plug_dom PQ K h /\
  forall v', R (plug_body ev PQ K h) (Some v') -> exists r', gw Γ v' r' /\ rred (Σ := Σ) Γ t r'.
Proof.
  pose proof HS as (wfΣ & hInj & _).
  induction K as [|Fr K IH]; intros x t D A h Hok Hfw ht Hh.
  - assert (Et : x = t) by (remember [] as KK eqn:EK; destruct D; [reflexivity|discriminate EK..]). subst t.
    split; [exact I|]. intros v' Hr. cbn [plug_body] in Hr. apply PartialLazy.orec_returns_ret_inv in Hr.
    injection Hr as <-. exists x. split; [exact Hh|apply rred_refl].
  - apply Forall_cons_iff in Hok as [Hfr Hok]. apply Forall_cons_iff in Hfw as [Hfw1 Hfw].
    assert (step : forall y (D' : rframes_of (Σ := Σ) (declarations := declarations) Q Γ y K t),
              CD (plug_frame_t ev PQ Fr h) /\
              (forall w, R (plug_frame_t ev PQ Fr h) w -> is_bot w = false -> exists r1, gw Γ w r1 /\ rred (Σ := Σ) Γ y r1) ->
              ValueTreeOpsDomain.plug_dom PQ (Fr :: K) h /\
              forall v', R (plug_body ev PQ (Fr :: K) h) (Some v') -> exists r', gw Γ v' r' /\ rred (Σ := Σ) Γ t r').
    { intros y D' [HD Hres].
      assert (Hnext : forall w, R (plug_frame_t ev PQ Fr h) w -> is_bot w = false ->
                ValueTreeOpsDomain.plug_dom PQ K w /\
                forall v', R (plug_body ev PQ K w) (Some v') -> exists r', gw Γ v' r' /\ rred (Σ := Σ) Γ t r').
      { intros w Hw Eb. destruct (Hres w Hw Eb) as (r1 & Hr1 & [R1]).
        destruct (rframes_red _ _ _ D' r1 R1) as (t' & D'' & R').
        pose proof (snd (Red1aNb.reds_nb_cumul wfΣ hInj ht R')) as ht'.
        destruct (IH r1 t' D'' A w Hok Hfw ht' Hr1) as [Hd2 Hr2]. split; [exact Hd2|].
        intros v' Hv'. destruct (Hr2 v' Hv') as (r' & Hr' & R2).
        exists r'. split; [exact Hr'|exact (rred_trans _ _ _ _ (sq R') R2)]. }
      split.
      - cbn [ValueTreeOpsDomain.plug_dom]. split; [exact HD|]. intros w Hw Eb. exact (proj1 (Hnext w Hw Eb)).
      - intros v' Hr. cbn [plug_body] in Hr.
        destruct (PartialLazy.orec_returns_bind_inv _ _ _ _ Hr) as (w & Hw & Hk).
        destruct (is_bot w) eqn:Eb.
        + apply PartialLazy.orec_returns_ret_inv in Hk. discriminate.
        + exact (proj2 (Hnext w Hw Eb) v' Hk). }
    clear IH. remember (Fr :: K) as KK eqn:EK. revert ht step Hfr Hfw1.
    destruct D as [|vs args K0 t0 Hvs D'|p u pars s K0 t0 D'|fixapp na sA sB A0 B0 f K0 t0 Hf D'
      |ci p brs mdecl idecl pars pinvs pred brs' K0 t0 Hdecl Hco Hx D']; intros ht step Hfr Hfw1;
      [discriminate EK|..]; injection EK as <- <-.
    + destruct (rframes_sub_typing HS _ _ _ D' A ht) as [(C & hC)].
      apply (step _ D'). change (plug_frame_t ev PQ (FApp vs) h) with (ev F0 mr (ValueCall.Eapply (vp_G Q) h vs)).
      exact (ap_frame_g sn Γ x args C h vs hC (proj1 Hh) (ValueTreeGood.gwit_good _ _ _ _ Hh) Hvs (gw_good_all Γ vs Hfw1)).
    + destruct (rframes_sub_typing HS _ _ _ D' A ht) as [(C & hC)].
      destruct Hfr as (Q' & Est & _ & Hfr). cbn [vframe_ok] in Hfr. rewrite (tr_vL Q Q' Est) in Hfr.
      exact (step _ D' (proj_frame_g sn Γ p u pars s x h C Hh hC Hfr)).
    + destruct (rframes_sub_typing HS _ _ _ D' A ht) as [(C & hC)].
      apply (step _ D'). change (plug_frame_t ev PQ (FFix fixapp) h) with (ev F0 mr (ValueCall.Eapply (vp_G Q) fixapp [h])).
      change (tApp na sA sB A0 B0 f x) with (mkApps f [mk_app_annot na sA sB A0 B0 x]) in hC |- *.
      destruct Hfw1 as (a & Ha).
      exact (ap_frame_g sn Γ f [mk_app_annot na sA sB A0 B0 x] C fixapp [h] hC Hf (ValueTreeGood.gwit_good _ _ _ _ Ha)
               (Forall2_cons _ _ (proj1 Hh) (Forall2_nil _)) (Forall_cons _ (ValueTreeGood.gwit_good _ _ _ _ Hh) (Forall_nil _))).
    + destruct (rframes_sub_typing HS _ _ _ D' A ht) as [(C & hC)].
      destruct Hfr as (Q' & Est & Hl' & Hfr).
      exact (step _ D' (case_frame_gR sn Q' Γ ci p brs mdecl idecl pars pinvs pred brs' x h C Est Hl' Hdecl Hco Hx Hh hC Hfr)).
Qed.

(** **H_plug** for [gwit] with the frames good at refuelled programs
    ([vframe_okR], the repaired premise announced after WP-urp-u7v2). *)
Theorem H_plug_ok_gR (sn : EngineSpec.SN Σ) Γ x K t A h : rframes_of (Σ := Σ) (declarations := declarations) Q Γ x K t ->
  Forall (gframe_okR Γ) K -> gframes_wit Γ K ->
  typing Σ Γ t A -> gw Γ h x ->
  Dm (ValueCall.Cplug PQ K h) /\
  forall v', PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cplug PQ K h) (Some v') ->
    exists r', gw Γ v' r' /\ rred (Σ := Σ) Γ t r'.
Proof.
  intros D Hok Hfw ht Hh. destruct (plug_good sn Γ K x t D A h Hok Hfw ht Hh) as [Hd Hr].
  split; [exact (proj2 (ValueTreeOpsDomain.plug_domain PQ K h) Hd)|].
  intros v' Hg. unfold PartialLazy.graph in Hg.
  change (@PartialLazy.orec_graph ValueCall.ecall ValueCall.eresult ValueTreeEngine.ebody (ValueCall.Cplug PQ K h)
    (plug_body ev PQ K h) (Some v')) in Hg.
  exact (Hr v' (PartialLazy.orec_graph_returns _ _ _ _ Hg)).
Qed.

(** **H_plug** for [gwit]: the text of [ValueTreeDomain.H_plug_spec] at [wit := gwit]. *)
Theorem H_plug_ok_g (sn : EngineSpec.SN Σ) Γ x K t A h : rframes_of (Σ := Σ) (declarations := declarations) Q Γ x K t ->
  Forall (vframe_ok (declarations := declarations) Q Γ) K -> gframes_wit Γ K ->
  typing Σ Γ t A -> gw Γ h x ->
  Dm (ValueCall.Cplug PQ K h) /\
  forall v', PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cplug PQ K h) (Some v') ->
    exists r', gw Γ v' r' /\ rred (Σ := Σ) Γ t r'.
Proof.
  intros D Hok Hfw ht Hh. pose proof (proj1 Hh) as (Hc & _).
  apply (H_plug_ok_gR sn Γ x K t A h D); [|exact Hfw|exact ht|exact Hh].
  eapply Forall_impl; [exact Hok|]. intros Fr. exact (gframe_okR_of Γ Fr Hc).
Qed.

End Plug.
