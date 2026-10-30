(* Distributed under the terms of the MIT license. *)
(** * VGReductPlug.v — the reduct-form clause of [plug] (WP-U7f3a)

    [VGPlugHolds]' frame-by-frame proof with exact witnesses: the frames
    are read on WITNESSES ([rframes_of]: the arguments of an application
    frame and the function of a fixpoint frame by [rwit], a case frame by
    [VGPlugHolds.pcase_of] as there), and the answer of [plug K h] is a
    [red1a]-reduct of the frames around the witness of [h] ([plug_red]).
    A case frame re-runs the case on the READBACK codes of its closures
    ([VGSteps.plug_frame]); [case_frame_decode] shows those are the codes
    of the held parameters, predicate and branches, so the reduct is of
    [tCase ci p x brs] itself. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICClosedTyp PCUICAlphaAdmissible.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono ILStepCalc.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine LazyReadback LazyReadbackFacts LazyReadbackTrans LazyReflect
  LazyFrontOk LazyFrontFacts LazyEngineProofs LazyAstLemmas LazyEngineFrag LazyEngineTyped LazyReadbackWhnf ValueDepth
  OriginSyntactic OriginReady.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueRep VGInstance VGOps VGView VGSteps VGInject
  Red1aSpine VGPlugHolds VGReduct.
From MetaRocq.Lazy Require VGWhnf Red1aCtx Normalization.
From MetaRocq.PCUIC Require PCUICAnnotatedSpine PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound PCUICNormalCaseComplete PCUICNormalCertificate.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ILLazyMachine.

Section RPlug.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation canon P Γ t := (canon (decls := declarations) (vtbd P #|Γ|) (trans t)).
Local Abbreviation twf P := (ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).
Local Abbreviation rwit := (rwit (Σ := Σ) (declarations := declarations)).
Local Abbreviation rred := (rred (Σ := Σ)).

(** The frames read on witnesses (innermost first, as [pframes_of]);
    a case frame carries its [case_letfree] facts. *)
Inductive rframes_of (P : vprog) (Γ : context) (x : term) : list (vframe tvalue) -> term -> Type :=
| rfr_nil : rframes_of P Γ x [] x
| rfr_app vs args K t :
    Forall2 (fun v a => rwit P Γ v a) vs (map aa_arg args) ->
    rframes_of P Γ (mkApps x args) K t -> rframes_of P Γ x (FApp vs :: K) t
| rfr_proj p u pars s K t :
    rframes_of P Γ (tProj p u pars s x) K t -> rframes_of P Γ x (FProj p :: K) t
| rfr_fix fixapp na sA sB A B f K t :
    rwit P Γ fixapp f ->
    rframes_of P Γ (tApp na sA sB A B f x) K t -> rframes_of P Γ x (FFix fixapp :: K) t
| rfr_case ci p brs mdecl idecl pars pinvs pred brs' K t :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    pcase_of Σ declarations P Γ ci p brs mdecl idecl pars pinvs pred brs' ->
    case_letfree ci p brs mdecl idecl ->
    rframes_of P Γ (tCase ci p x brs) K t ->
    rframes_of P Γ x (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs' :: K) t.

Lemma rplug_app n P Γ vs args x0 h C :
  Forall2 (fun v a => rwit P Γ v a) vs (map aa_arg args) ->
  rwit P Γ h x0 -> typing Σ Γ (mkApps x0 args) C ->
  is_bot (plug_frame n P (FApp vs) h) = false ->
  exists r', rwit P Γ (plug_frame n P (FApp vs) h) r' /\ rred Γ (mkApps x0 args) r'.
Proof.
  intros Hvs Hh ht Eb. apply (apply_red HS hNorm n P Γ x0 args C h vs); [exact ht|exact Hh|exact Hvs|].
  unfold vapply. cbn [plug_frame] in Eb. rewrite Eb. reflexivity.
Qed.

Lemma rplug_fix n P Γ fixapp na sA sB A B0 f x0 h C :
  rwit P Γ fixapp f -> rwit P Γ h x0 -> typing Σ Γ (tApp na sA sB A B0 f x0) C ->
  is_bot (plug_frame n P (FFix fixapp) h) = false ->
  exists r', rwit P Γ (plug_frame n P (FFix fixapp) h) r' /\ rred Γ (tApp na sA sB A B0 f x0) r'.
Proof.
  intros Hf Hh ht Eb.
  change (tApp na sA sB A B0 f x0) with (mkApps f [mk_app_annot na sA sB A B0 x0]) in ht |- *.
  apply (apply_red HS hNorm n P Γ f _ C fixapp [h]); [exact ht|exact Hf| |].
  - constructor; [exact Hh|constructor].
  - unfold vapply. cbn [plug_frame] in Eb. rewrite Eb. reflexivity.
Qed.

Lemma rplug_proj n P Γ p u pars s x0 h C :
  rwit P Γ h x0 -> typing Σ Γ (tProj p u pars s x0) C ->
  vframe_ok (declarations := declarations) P Γ (FProj p) ->
  is_bot (plug_frame n P (FProj p) h) = false ->
  exists r', rwit P Γ (plug_frame n P (FProj p) h) r' /\ rred Γ (tProj p u pars s x0) r'.
Proof.
  intros Hx ht [HLp HLi] Eb. pose proof HS as (wfΣ & hInj & translated).
  pose proof Hx as (Hc & Hw & Hd & HL & _).
  pose proof (typing_wf_local ht) as wfΓ.
  destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) ht) as [md [id [cd [pd [_ [_ [hx _]]]]]]].
  destruct (rwit_retype HS hNorm Hx hx) as [(r & hv & cr)].
  set (S0 := tProj p u pars s r).
  assert (cS : cv (Σ := Σ) Γ (tProj p u pars s x0) S0).
  { intros U hU. exact (PCUICComputationalNormalSound.ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ hU cr). }
  pose proof (snd (cumul_typing wfΣ _ _ _ _ _ (cS C ht))) as hS.
  destruct (ValueTypedPlug.type_proj_abstract wfΣ hS) as (sA & hI & hr & Hab).
  set (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort sA |}).
  destruct (Hab na eq_refl) as (Bp & hB).
  pose proof (ValueTypedPlug.vtys_one na sA (ValueTypedRowsEval.vty_retype wfΣ hInj _ _ _ hv hr)) as hs.
  pose proof (ValueTypedPlug.code_proj_at (decls := vp_decls P) (tbd := vtbd P) (Ld := vL P) Γ p u (map (lift0 1) pars) s HLp HLi) as hcode.
  pose proof (ValueTypedRowsEval.ceval_sub0 wfΣ hInj _ _ _ hs hcode hB) as hce.
  assert (ES : subst0 [r] (tProj p u (map (lift0 1) pars) s (tRel 0)) = S0).
  { unfold S0. cbn [subst]. f_equal; [|apply PCUICLiftSubst.lift0_id].
    rewrite map_map. apply map_id_f. intros a. apply PCUICLiftSubst.simpl_subst_k. reflexivity. }
  rewrite ES in hce.
  set (S := tProj p u pars s x0).
  destruct (inst_at HS P Γ Hc wfΓ) as [FO Emr].
  cbn [plug_frame] in Eb |- *.
  destruct (vty_whnf_at HS n P Γ (IL.Iproj (LazyFront.tb_proj (LazyFront.lp_tb (vp_P P)) p) (IL.Irel 0)) [h] _ _ Hc wfΓ
    (Forall_cons _ Hw (Forall_nil _)) eq_refl eq_refl hce (ILLazySound.is_bot_false _ Eb)) as [(t' & hw & _)].
  destruct (vty_G_at HS P Γ Hc wfΓ) as [hG _].
  destruct (ILLazySound.whnf_sound_nb _ _ _ _ _ (vF_ired_nb P _ _) n (vp_G P) (IL.Iproj (LazyFront.tb_proj (LazyFront.lp_tb (vp_P P)) p) (IL.Irel 0)) [h] hG
    (Forall_cons _ Hw (Forall_nil _)) eq_refl eq_refl (ILLazySound.is_bot_false _ Eb)) as (Hw' & _ & Hd').
  destruct (Hd' [canon P Γ x0] (ILLazyDecode.tds_cons _ _ _ _ Hd ILLazyDecode.tds_nil)) as (U & HU & HR).
  rewrite Emr in HR.
  assert (Hcode : ILDecode.dsubst [canon P Γ x0] 0 (IL.Iproj (LazyFront.tb_proj (LazyFront.lp_tb (vp_P P)) p) (IL.Irel 0)) =
                  canon P Γ S).
  { unfold S, ValueOrigin.canon. cbn [trans]. rewrite LazyReflect.tr_proj. reflexivity. }
  rewrite Hcode in HR.
  assert (HLS : Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans S))).
  { unfold S. cbn [trans]. rewrite LazyReflect.lv_proj. constructor; [exact HLp|constructor; [exact HLi|exact HL]]. }
  exact (rwit_ired_nb HS Hc ht HLS Hw' (sq (t'; (_; hw))) HU HR).
Qed.

(** A witnessed value has an origin at any type of its term
    ([rwit_retype], under [hNorm]; [holds_of_vty]). *)
Lemma rwit_origin {P Γ v x B} : rwit P Γ v x -> typing Σ Γ x B ->
  ∥ vorigin (Σ := Σ) (declarations := declarations) P Γ x B v ∥.
Proof.
  intros Hx hx. pose proof HS as (wfΣ & _ & _). pose proof Hx as (Hc & Hw & _).
  destruct (rwit_retype HS hNorm Hx hx) as [(r & hv & cr)].
  destruct (holds_of_vty_full HS P Γ v r B Hc (typing_wf_local hx) Hw hv) as [(Hu & cu & _)].
  constructor. exists (ValueTypedReadback.rb hv). split; [exact Hu|].
  exact (ValueTypedSubst.conv_trans wfΣ (cr B hx) cu).
Qed.

Lemma rplug_case n P Γ ci p brs mdecl idecl pars pinvs pred brs' x0 h C :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  pcase_of Σ declarations P Γ ci p brs mdecl idecl pars pinvs pred brs' ->
  case_letfree ci p brs mdecl idecl ->
  rwit P Γ h x0 -> typing Σ Γ (tCase ci p x0 brs) C ->
  vframe_ok (declarations := declarations) P Γ (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') ->
  is_bot (plug_frame n P (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h) = false ->
  exists r', rwit P Γ (plug_frame n P (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h) r' /\
    rred Γ (tCase ci p x0 brs) r'.
Proof.
  intros Hdecl Hco Hx Hr ht Hok Eb. pose proof HS as (wfΣ & hInj & translated).
  pose proof (PCUICNormalCaseComplete.typing_case_scrutinee ht) as hx.
  (* the output's [vty] half: the typed plug of an origin of the scrutinee *)
  assert (Hv : ∥ ∑ r0 B0, ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ
      (plug_frame n P (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h) r0 B0 ∥).
  { destruct (rwit_origin Hr hx) as [Ho].
    destruct (VGPlugHolds.plug_case HS n P Γ ci p brs mdecl idecl pars pinvs pred brs' x0 _ h C Hdecl Hco Hx Ho ht Hok Eb) as [Ho'].
    destruct (VGPlugHolds.wit_of_origin HS Ho') as (_ & _ & [(r0 & B0 & hv0 & _)]).
    constructor. exists r0, B0. exact hv0. }
  destruct Hr as (Hc & Hw & Hd & HL & [((B & hr) & _)]).
  destruct (inst_at HS P Γ Hc (typing_wf_local ht)) as [FO Emr].
  cbn [vframe_ok] in Hok.
  destruct Hok as (ci_c & pars_c & pr_c & brs_c & rho & es & ci0 & p0 & c0 & brs0 & Efr & Hes & pf0 & HL0 & Ets).
  pose proof Efr as Efr'.
  unfold case_frame in Efr. destruct (LazyFront.tb_inst_of (LazyFront.lp_tb (vp_P P)) (IL.ci_inst_i ci_c)) as [u1 o].
  destruct (split_pars o _) as [pv pinv]. injection Efr as _ _ _ _ Epn Epred Ebrs.
  unfold case_pred in Epred. destruct #|IL.ci_pnames ci_c| as [|k] eqn:Ek.
  { exfalso. rewrite Epred in Eb. cbn in Eb. discriminate. }
  assert (Ek' : #|p.(pcontext)| = S k) by (rewrite <- (length_map decl_name), Epn; exact Ek).
  set (S := tCase ci p x0 brs).
  pose proof (case_frame_decode HS P Γ ci p x0 brs C mdecl idecl pars pinvs pred brs' ci_c pars_c pr_c brs_c rho es k
    (trans x0) Hc ht Hdecl Hco Hx Hes Epred Ek' Ebrs) as Edec.
  pose proof (dec_case_frame P #|Γ| ci_c pars_c pr_c brs_c rho es (canon P Γ x0) Hes) as Edec'.
  rewrite <- Efr', (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr HL), Edec in Edec'.
  apply some_eq in Edec'.
  pose proof (back P Γ FO _ 0 pf0 HL0) as E0. rewrite Ets in E0.
  rewrite (img_switch_swap _ _ _ _ _ _ (LazyFront.trans_at declarations (vtbd P #|Γ|) lvl LazyFront.strict_policy 0 c0)),
    E0, (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr HL) in Edec'.
  assert (ES : trans S = Ast.tCase ci0 p0 (trans x0) brs0) by exact Edec'.
  assert (ECS : canon P Γ S = ILDecode.switch_term es ci_c pars_c pr_c (canon P Γ x0) brs_c).
  { unfold ValueOrigin.canon. rewrite ES, (ts_case_swap _ _ _ 0 ci0 p0 (trans x0) c0 brs0), Ets. reflexivity. }
  assert (HLS : Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans S))).
  { rewrite ES. apply Forall_forall. intros l Hl.
    destruct (lv_case_swap _ _ 0 ci0 p0 (trans x0) c0 brs0 l Hl) as [H1|H1].
    - exact (proj1 (Forall_forall _ _) HL0 l H1).
    - exact (proj1 (Forall_forall _ _) HL l H1). }
  destruct (VGWhnf.canon_scoped HS P Γ S C Hc ht HLS) as [Hcl Hfx]. rewrite ECS in Hcl, Hfx.
  assert (Hst : IL.strip (ILDecode.switch_term es ci_c pars_c pr_c (canon P Γ x0) brs_c) =
                ILDecode.switch_term es ci_c pars_c pr_c (canon P Γ x0) brs_c).
  { rewrite <- ECS. unfold ValueOrigin.canon. apply LazyReflect.strip_tr. }
  destruct (rerun_code es ci_c pars_c pr_c brs_c (canon P Γ x0) #|rho| (LazyReadbackFacts.trbws_length _ _ Hes) Hst Hcl)
    as [EC1 EC2].
  rewrite Epred in Eb, Hv |- *. cbn [plug_frame case_code] in Eb, Hv |- *. rewrite Hes in Eb, Hv |- *. rewrite EC1 in Eb, Hv |- *.
  assert (Hcl1 : IL.iclosed 1 (ILDecode.switch_term es ci_c pars_c pr_c (IL.Irel 0) brs_c) = true).
  { unfold ILDecode.switch_term in Hcl |- *. rewrite ILDecode.iclosed_case_scr in Hcl |- *.
    apply andb_prop in Hcl as [Hcl _]. rewrite (IL.iclosed_up _ 0 1 ltac:(lia) Hcl). reflexivity. }
  assert (Hfx1 : IL.ifix_ok (ILDecode.switch_term es ci_c pars_c pr_c (IL.Irel 0) brs_c) = true).
  { unfold ILDecode.switch_term in Hfx |- *. rewrite ILLazySound.ifix_ok_case_scr in Hfx |- *.
    apply andb_prop in Hfx as [Hfx _]. rewrite Hfx. reflexivity. }
  destruct (ILLazySound.whnf_sound_nb _ _ _ _ _ (vF_ired_nb P _ _) n (vp_G P) _ [h]
    (f_vG P (proj1 (proj2 Hc)))
    (Forall_cons _ Hw (Forall_nil _)) Hcl1 Hfx1 (ILLazySound.is_bot_false _ Eb)) as (Hw' & _ & Hd').
  destruct (Hd' [canon P Γ x0] (ILLazyDecode.tds_cons _ _ _ _ Hd ILLazyDecode.tds_nil)) as (U & HU & HR).
  rewrite Emr, EC2, <- ECS in HR.
  exact (rwit_ired_nb HS Hc ht HLS Hw' Hv HU HR).
Qed.

(** The inner terms of a typed [rframes_of] are typed. *)
Lemma rframes_sub_typing {P Γ} : forall x K t (D : rframes_of P Γ x K t) A, typing Σ Γ t A -> ∥ ∑ B, typing Σ Γ x B ∥.
Proof.
  pose proof HS as (wfΣ & _ & _).
  fix IH 4. intros x K t D A ht. destruct D as [|vs args K t _ D|p u pars s K t D|fixapp na sA sB A0 B0 f K t _ D
    |ci p brs mdecl idecl pars pinvs pred brs' K t _ _ _ D].
  - constructor. exists A. exact ht.
  - destruct (IH _ _ _ D A ht) as [(C & hC)]. destruct (PCUICAnnotatedSpine.annotated_mkApps_head hC) as [U hU].
    constructor. exists U. exact hU.
  - destruct (IH _ _ _ D A ht) as [(C & hC)].
    destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) hC) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    constructor. eexists. exact hc.
  - destruct (IH _ _ _ D A ht) as [(C & hC)]. destruct (inversion_tApp (wfΣ := wfΣ) hC) as (_ & _ & _ & ha).
    constructor. eexists. exact ha.
  - destruct (IH _ _ _ D A ht) as [(C & hC)].
    constructor. eexists. exact (PCUICNormalCaseComplete.typing_case_scrutinee hC).
Qed.

(** Reduction under the frames (congruence of [red1a] at the frames'
    holes: the head of an application spine, a projection's and a
    case's scrutinee, a fixpoint application's argument). *)
Lemma reds_cong {Γ} (C : term -> term) : (forall a b, Red1aNb.red1a_nb Σ Γ a b -> Red1aNb.red1a_nb Σ Γ (C a) (C b)) ->
  forall a b, Red1aNb.reds_nb Σ Γ a b -> Red1aNb.reds_nb Σ Γ (C a) (C b).
Proof.
  intros HC a b H. induction H as [t|t u w s _ IH]; [apply Red1aNb.rnb_refl|]. exact (Red1aNb.rnb_step _ _ _ _ _ (HC _ _ s) IH).
Qed.

Lemma red1a_mkApps_head {Γ} : forall args f f', Red1aNb.red1a_nb Σ Γ f f' -> Red1aNb.red1a_nb Σ Γ (mkApps f args) (mkApps f' args).
Proof.
  induction args as [|a args IH]; intros f f' H; [exact H|]. cbn [mkApps]. apply IH.
  unfold mkApp. apply Red1aNb.rn_app_l, H.
Qed.

Lemma rframes_red {P Γ} : forall x K t (D : rframes_of P Γ x K t) x', Red1aNb.reds_nb Σ Γ x x' ->
  ∑ t', rframes_of P Γ x' K t' × Red1aNb.reds_nb Σ Γ t t'.
Proof.
  fix IH 4. intros x K t D x' R.
  destruct D as [|vs args K t Hvs D|p u pars s K t D|fixapp na sA sB A0 B0 f K t Hf D
    |ci p brs mdecl idecl pars pinvs pred brs' K t Hdecl Hco Hx D].
  - exists x'. split; [constructor|exact R].
  - destruct (IH _ _ _ D (mkApps x' args) (reds_cong (fun y => mkApps y args) (fun a b h => red1a_mkApps_head args a b h) _ _ R))
      as (t' & D' & R').
    exists t'. split; [exact (rfr_app P Γ x' vs args K t' Hvs D')|exact R'].
  - destruct (IH _ _ _ D (tProj p u pars s x') (reds_cong (fun y => tProj p u pars s y) (fun a b h => Red1aNb.rn_proj_c _ _ _ _ _ _ _ _ h) _ _ R))
      as (t' & D' & R').
    exists t'. split; [exact (rfr_proj P Γ x' p u pars s K t' D')|exact R'].
  - destruct (IH _ _ _ D (tApp na sA sB A0 B0 f x') (reds_cong (fun y => tApp na sA sB A0 B0 f y) (fun a b h => Red1aNb.rn_app_r _ _ _ _ _ _ _ _ _ _ h) _ _ R))
      as (t' & D' & R').
    exists t'. split; [exact (rfr_fix P Γ x' fixapp na sA sB A0 B0 f K t' Hf D')|exact R'].
  - destruct (IH _ _ _ D (tCase ci p x' brs) (reds_cong (fun y => tCase ci p y brs) (fun a b h => Red1aNb.rn_case_scr _ _ _ _ _ _ _ h) _ _ R))
      as (t' & D' & R').
    exists t'. split; [exact (rfr_case P Γ x' ci p brs mdecl idecl pars pinvs pred brs' K t' Hdecl Hco Hx D')|exact R'].
Qed.

(** **[plug K h] is a reduct of the frames around [h]'s witness**, frame
    by frame (any list of good frames: a prefix of a view's, as
    [plug_prefix_holds]; [VGPlugHolds.view_frames_ok] gives the frames'
    [vframe_ok]). *)
Theorem plug_red n P Γ : forall K x t (D : rframes_of P Γ x K t) A h v',
  Forall (vframe_ok (declarations := declarations) P Γ) K -> typing Σ Γ t A ->
  rwit P Γ h x -> vplug n P K h = Some v' ->
  exists r', rwit P Γ v' r' /\ rred Γ t r'.
Proof.
  pose proof HS as (wfΣ & hInj & _).
  induction K as [|Fr K IH]; intros x t D A h v' Hok ht Hh E; cbn [vplug] in E.
  - injection E as <-.
    assert (Et : x = t) by (remember [] as KK eqn:EK; destruct D; [reflexivity|discriminate EK..]). subst t.
    exists x. split; [exact Hh|apply rred_refl].
  - apply Forall_cons_iff in Hok as [Hfr Hok].
    destruct (is_bot (plug_frame n P Fr h)) eqn:Eb; [discriminate|].
    assert (step : forall y t (D' : rframes_of P Γ y K t), typing Σ Γ t A ->
              (exists r1, rwit P Γ (plug_frame n P Fr h) r1 /\ rred Γ y r1) ->
              exists r', rwit P Γ v' r' /\ rred Γ t r').
    { intros y t1 D' ht1 (r1 & Hr1 & [R1]).
      destruct (rframes_red _ _ _ D' r1 R1) as (t' & D'' & R').
      pose proof (snd (Red1aNb.reds_nb_cumul wfΣ hInj ht1 R')) as ht'.
      destruct (IH r1 t' D'' A _ v' Hok ht' Hr1 E) as (r' & Hr' & R2).
      exists r'. split; [exact Hr'|exact (rred_trans _ _ _ _ (sq R') R2)]. }
    clear IH E. remember (Fr :: K) as KK eqn:EK. revert ht step Hfr Eb.
    destruct D as [|vs args K0 t0 Hvs D'|p u pars s K0 t0 D'|fixapp na sA sB A0 B0 f K0 t0 Hf D'
      |ci p brs mdecl idecl pars pinvs pred brs' K0 t0 Hdecl Hco Hx D']; intros ht step Hfr Eb;
      [discriminate EK|..]; injection EK as <- <-.
    + destruct (rframes_sub_typing _ _ _ D' A ht) as [(C & hC)].
      exact (step _ _ D' ht (rplug_app n P Γ vs args x h C Hvs Hh hC Eb)).
    + destruct (rframes_sub_typing _ _ _ D' A ht) as [(C & hC)].
      exact (step _ _ D' ht (rplug_proj n P Γ p u pars s x h C Hh hC Hfr Eb)).
    + destruct (rframes_sub_typing _ _ _ D' A ht) as [(C & hC)].
      exact (step _ _ D' ht (rplug_fix n P Γ fixapp na sA sB A0 B0 f x h C Hf Hh hC Eb)).
    + destruct (rframes_sub_typing _ _ _ D' A ht) as [(C & hC)].
      exact (step _ _ D' ht (rplug_case n P Γ ci p brs mdecl idecl pars pinvs pred brs' x h C Hdecl Hco Hx Hh hC Hfr Eb)).
Qed.

End RPlug.
