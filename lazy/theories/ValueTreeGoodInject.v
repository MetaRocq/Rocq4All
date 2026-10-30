(* Distributed under the terms of the MIT license. *)
(** * ValueTreeGoodInject.v — WP-U7w (LAZY_URP_NOFUEL §2.9 (2)–(4), WP-U7f3i′ items 2–3): the op facts
    [H_inject], [H_dinject] (and [H_plug]) of [ValueTreeDomain]'s interface for the lazy instance, in their
    [gwit] versions.  Gate [lazy/gates/WP-urp-u7w.md].

    §1 (deleted by W3d-1, with [env_split]/[rred_all]/[subslet_all]/[reds_typing]): the mixed substitution
       [msubst rs ts 0 u] under a reduction of its erased substituends; the injection environment is now exact
       ([ValueTreeDomain.env_wit := Forall2 (wit Γ)]) and the injection witnesses [subst0 ts t] itself.
    §2 atoms under substitution.
    §3 the injection's witness and goodness; [H_inject_ok_g], [H_dinject_ok_g]. *)
From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst PCUICTyping PCUICOnOne PCUICInduction.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec PCUICSubslet.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import ValueRep Red1aSubst.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From IL2 Require IL.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require PCUICSubstitution PCUICAnnotatedCumulTyping.
From IL2 Require Thunk ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazyTerm ILLazySound GIdx.
From MetaRocq.Lazy Require LazyFront LazyReflect OriginSyntactic OriginTyped Normalization.
From MetaRocq.Lazy Require Import PartialLazy ValueCall VGTree ValueDriverTree ValueTreeEngine ValueSpec VGInstance VGReduct.
From MetaRocq.Lazy Require PartialLazyFuel ValueTreeOps ValueTreeVerdict ValueTreeDomain ValueTreeGood ValueTreeGoodOps
  ValueTreeOpsDomain VGView VGDecl VGInject VGWhnf LazyEngineProofs ValueOrigin ValueDeclCache ValueTreeLazy
  ValueDriverTreeEq LazyIndex ValueLoadDomain.

Set Default Goal Selector "!".

(** ** 1. (deleted by W3d-1: with the exact injection environment the witness is [subst0 ts t] itself, so the
    mixed substitution [msubst rs ts 0 t] and its reduction are no longer needed) *)

(** ** 2. Atoms under substitution: the substituted term keeps the term's atoms *)

Lemma atoms_of_isubst_r : forall t s k g, In g (IL.atoms_of t) -> In g (IL.atoms_of (IL.isubst s k t)).
Proof.
  induction t using IL.il_ind'; intros s k g Hg; cbn [IL.isubst IL.atoms_of] in *;
    rewrite ?in_app_iff in *; try tauto.
  all: try solve [destruct Hg].
  all: try solve [cbn in Hg; destruct Hg as [<-|[]]; left; reflexivity].
  - destruct Hg as [Hg|Hg]; [left; apply IHt1|right; apply IHt2]; exact Hg.
  - destruct Hg as [Hg|Hg]; [left; apply IHt1|right; apply IHt2]; exact Hg.
  - destruct Hg as [Hg|[Hg|Hg]]; [left; apply IHt1|right; left; apply IHt2|right; right; apply IHt3]; exact Hg.
  - destruct Hg as [Hg|Hg]; [left; apply IHt1|right; apply IHt2]; exact Hg.
  - rename H into Hpars, H0 into Hbrs. rewrite Forall_forall in Hpars, Hbrs. rewrite !in_flat_map in *.
    destruct Hg as [(x & Hx & Hg)|[Hg|[Hg|(x & Hx & Hg)]]].
    + left. exists (IL.isubst s k x). split; [apply in_map; exact Hx|exact (Hpars x Hx s k g Hg)].
    + right. left. apply IHt1. exact Hg.
    + right. right. left. apply IHt2. exact Hg.
    + right. right. right. destruct x as [ctx b]. exists (ctx, IL.isubst s (length ctx + k) b).
      split; [exact (in_map (fun br => (fst br, IL.isubst s (length (fst br) + k) (snd br))) _ _ Hx)|].
      cbn in Hg |- *. rewrite in_app_iff in Hg |- *. destruct Hg as [Hg|Hg]; [left; exact Hg|].
      right. exact (proj2 (Hbrs _ Hx) s _ g Hg).
  - apply IHt. exact Hg.
  - rename H into Hm. rewrite Forall_forall in Hm. rewrite !in_flat_map in *.
    destruct Hg as (x & Hx & Hg). destruct x as [[[na ty] ra] b].
    destruct (Hm _ Hx) as [Hty Hb]. cbn in *. rewrite in_app_iff in Hg.
    exists (na, IL.isubst s k ty, ra, IL.isubst s (length mfix + k) b).
    split; [apply in_map_iff; exists (na, ty, ra, b); split; [reflexivity|exact Hx]|].
    cbn. rewrite in_app_iff. destruct Hg as [Hg|Hg]; [left; exact (Hty s k g Hg)|right; exact (Hb s _ g Hg)].
  - apply IHt. exact Hg.
  - apply IHt. exact Hg.
Qed.

(** ** 3. The declaration cache's codes do not depend on the suspension *)

Section DcMap.
Import ValueDeclCache.

Definition dcmap (s : IL.il -> ILLazyMachine.tvalue) (dc : dcode) : dcode :=
  (fst dc, option_map (fun x => let '(k, c, os) := x in (k, c, option_map (fun _ => s c) os)) (snd dc)).

Definition telmap (s : IL.il -> ILLazyMachine.tvalue) (o : option (Ast.Env.context * list dcode)) :=
  option_map (fun x => (fst x, map (dcmap s) (snd x))) o.

Lemma dc_mk_map d P0 s s' sus k t : dc_mk d P0 s' sus k t = dcmap s' (dc_mk d P0 s sus k t).
Proof. unfold dc_mk. destruct (forallb _ _); [|reflexivity]. destruct (_ && _), sus; reflexivity. Qed.

Lemma dc_tel_map d P0 s s' tel : dc_tel d P0 s' tel = map (dcmap s') (dc_tel d P0 s tel).
Proof. unfold dc_tel. rewrite map_mapi. apply mapi_ext. intros. apply dc_mk_map. Qed.

Lemma mk_entry_map d P0 s s' h :
  de_tel (mk_entry d P0 s' h) = telmap s' (de_tel (mk_entry d P0 s h)) /\
  de_rec (mk_entry d P0 s' h) = telmap s' (de_rec (mk_entry d P0 s h)) /\
  de_ty (mk_entry d P0 s' h) = option_map (dcmap s') (de_ty (mk_entry d P0 s h)) /\
  de_projs (mk_entry d P0 s' h) = map (dcmap s') (de_projs (mk_entry d P0 s h)).
Proof.
  destruct h as [r|g]; cbn [mk_entry].
  - destruct (LazyFront.tb_ctor_of _ r) as [[i k] u]. de_simpl.
    split; [|split; [reflexivity|split; reflexivity]].
    destruct (TemplateConversion.template_constructor d i k) as [[md cd]|]; cbn; [rewrite (dc_tel_map d P0 s s')|]; reflexivity.
  - destruct (LazyFront.tb_atom_of _ g); de_simpl; try (split; [reflexivity|split; [reflexivity|split; reflexivity]]).
    + split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
      destruct (TemplateConversion.template_lookup d _) as [[cb|]|]; cbn; [rewrite (dc_mk_map d P0 s s')|..]; reflexivity.
    + split; [destruct (TemplateConversion.template_inductive d _) as [[md id]|]; cbn; [rewrite (dc_tel_map d P0 s s')|]; reflexivity|].
      split; [destruct (TemplateConversion.template_inductive d _) as [[md id]|]; cbn; [|reflexivity];
              destruct (E.ind_ctors id) as [|cd0 ?]; cbn; [|rewrite (dc_tel_map d P0 s s')]; reflexivity|].
      split; [reflexivity|].
      destruct (TemplateConversion.template_inductive d _) as [[md id]|]; cbn; [|reflexivity].
      rewrite map_map. apply map_ext. intros. apply dc_mk_map.
Qed.

Lemma dcodes_at_map s o j : VGDecl.dcodes_at (telmap s o) j = option_map (dcmap s) (VGDecl.dcodes_at o j).
Proof. destruct o as [[tel l]|]; cbn; [rewrite nth_error_map|]; reflexivity. Qed.

Lemma vdcode_map P P' r j : vp_P P' = vp_P P -> vp_decls P' = vp_decls P ->
  VGDecl.vdcode P' r j = option_map (dcmap (VGDecl.dsusp P')) (VGDecl.vdcode P r j).
Proof.
  intros EP Ed.
  assert (Eh : forall w, VGDecl.vhandle P' w = VGDecl.vhandle P w) by (revert EP; destruct P as [P0 ? ? ? ? ? ? ? ? ? ? ?]; destruct P' as [P0' ? ? ? ? ? ? ? ? ? ? ?];
        intros E w; cbn in E; subst P0'; reflexivity).
  assert (Ee : forall h, VGDecl.dentry_of P' h = mk_entry (vp_decls P) (vp_P P) (VGDecl.dsusp P') h)
    by (intros h; rewrite VGDecl.dentry_of_eq, EP, Ed; reflexivity).
  unfold VGDecl.vdcode. destruct r as [w|w|w|w|w p]; rewrite Eh; destruct (VGDecl.vhandle P w) as [[r0|g]|]; try reflexivity;
    try destruct j; try reflexivity; rewrite Ee, VGDecl.dentry_of_eq;
    match goal with |- context [mk_entry _ _ (VGDecl.dsusp P') ?h] =>
      destruct (mk_entry_map (vp_decls P) (vp_P P) (VGDecl.dsusp P) (VGDecl.dsusp P') h) as (E1 & E2 & E3 & E4) end;
    rewrite ?E1, ?E2, ?E3, ?E4, ?dcodes_at_map, ?nth_error_map; reflexivity.
Qed.

End DcMap.

(** ** 4. The injection *)

Section Inject.
Import IL ILRed ILMachine ILLazyMachine GIdx.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hInjA : forall φ, ∥ Property1 (Σ.1, φ) ∥.
Hypothesis snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Variable Q : vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.

Local Abbreviation PQ := (strip_lazy Q).
Local Abbreviation F0 := (vF Q).
Local Abbreviation Ft := (LazyFront.lp_F (vp_P Q)).
Local Abbreviation mr := (LazyFront.lp_mr (vp_P Q)).
Local Abbreviation glob := (LazyFront.lp_glob (vp_P Q)).
Local Abbreviation ng := (LazyFront.lp_ng (vp_P Q)).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation twf0 := (ILLazyInv.twf F0 (f_delta F0) Ft mr glob).
Local Abbreviation canonQ Γ t := (ValueOrigin.canon (decls := declarations) (vtbd Q #|Γ|) (trans t)).
Local Abbreviation gw := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).
Local Abbreviation rred := (rred (Σ := Σ)).
Local Abbreviation good := ValueTreeGood.good.

(** A suspension forcing to a machine run at any fuel of the machine table is well formed. *)
Lemma susp_twf Γ n c env th : vctx_ok declarations Q Γ -> Forall (vtwf Q) env -> iclosed #|env| c = true -> ifix_ok c = true ->
  Thunk.Thunk.force th = whnf F0 mr gr_none hk_none n (vp_G Q) c env -> vtwf Q (Tthunk (None, c, env) th).
Proof.
  intros Hc Henv Hcl Hfx Eth. pose proof Hc as (Ed & Er & _). rewrite Ed in Er.
  constructor; [exact Henv|split; assumption|]. rewrite Eth.
  set (w := whnf _ _ gr_none hk_none _ _ _ _).
  destruct (is_bot w) eqn:Eb.
  - left. destruct w; try discriminate. reflexivity.
  - right. pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
    destruct (ILLazySound.whnf_sound_nb _ _ _ _ _ (vF_ired_nb _ _ _) _ _ _ env (f_vG Q Er) Henv Hcl Hfx Hne) as (Hw & Hnt & Hdw).
    split; [exact Hw|]. split; [exact (LazyEngineProofs.not_thunk _ Hnt)|].
    intros T HT. inversion HT as [| | |p0 e0 th0 es Hes Hc0 E1 E2| | | |]; subst. exact (Hdw es Hes).
Qed.

(** [VGInject.vinject]'s code, without the suspension (it reads the stripped program only). *)
Definition inj_o (P : vprog) (d : nat) (env : list tvalue) (t : Ast.term) : option il :=
  let c := VGInject.icode P d #|env| t in
  if forallb (VGInject.memb_at (vp_P P) (d - #|vp_ctx P|))
       (LazyFront.leaves_at (LazyFront.front_level (vp_decls P)) (vp_decls P) #|env| t)
     && iclosed #|env| c && ifix_ok c
  then Some c else None.

Lemma vinject_o P d env t : VGInject.vinject P d env t = option_map (fun c => VGView.vsusp P c env) (inj_o P d env t).
Proof. unfold VGInject.vinject, inj_o. destruct (_ && _ && _); reflexivity. Qed.

Lemma pinject_o d env t : pinject_t PQ d env t =
  match inj_o Q d env t with Some c => orec_bind (psusp_t PQ c env) (fun v => o_ret (Some v)) | None => o_ret None end.
Proof.
  unfold pinject_t, inj_o, VGInject.icode, vtbd. cbn [strip_lazy pp_P pp_ctx pp_decls]. destruct (_ && _ && _); reflexivity.
Qed.

Lemma inj_o_inv P d env t c : inj_o P d env t = Some c ->
  c = VGInject.icode P d #|env| t /\
  Forall (vL P d) (LazyFront.leaves_at (LazyFront.front_level (vp_decls P)) (vp_decls P) #|env| t) /\
  iclosed #|env| c = true /\ ifix_ok c = true.
Proof.
  unfold inj_o. destruct (forallb _ _) eqn:E1; [|discriminate].
  destruct (iclosed _ _) eqn:E2; [|discriminate]. destruct (ifix_ok _) eqn:E3; [|discriminate].
  intros [= <-]. split; [reflexivity|]. split; [|split; assumption].
  apply Forall_forall. intros l Hl. eapply forallb_forall in E1; [|exact Hl]. unfold vL. exact (VGInject.memb_at_sound _ _ _ E1).
Qed.

Local Abbreviation kΓ Γ := (ng + #|Γ|).
Local Abbreviation Dm := (PartialLazy.domain ebody).
Local Abbreviation Gr := (PartialLazy.graph ebody).

(** W3b-5: the injection environment's witnesses, retyped along the substitution ([VGReduct.rwit_retype]),
    closure-type the environment at a substitution pointwise convertible to [ts]. *)
Lemma env_vtys Γ env ts Ξ : wf_local Σ (Γ ,,, Ξ) ->
  Forall2 (rwit (Σ := Σ) (declarations := declarations) Q Γ) env ts -> subslet Σ Γ ts Ξ ->
  ∥ ∑ s, ValueTyped.vtys Σ (vp_decls Q) (vtbd Q) (vL Q) Γ env s Ξ × ValueTypedSubst.csub (Σ := Σ) Γ s ts Ξ ∥.
Proof.
  intros wΞ Hr Hs. pose proof HS as (wfΣ & hInj & _). revert env Hr wΞ.
  induction Hs as [|Ξ ts na sT t T Hs IH ht|Ξ ts na sT d T Hs IH hd]; intros env Hr wΞ.
  - inversion Hr; subst. constructor. exists []. split; constructor.
  - inversion Hr as [|v t' env' ts' Hv Hr' E1 E2]; subst.
    pose proof (hTs := unlift_TypUniv (ValueTypedSubst.wf_local_vass_inv wΞ)).
    destruct (IH env' Hr' (typing_wf_local hTs)) as [(s & hs & hc)].
    pose proof (cT := ValueTypedSubst.csub_conv wfΣ hInj hc T (tSort sT) hTs). cbn [subst] in cT.
    pose proof (ht' := type_Cumul Σ Γ t _ _ sT ht (fst (PCUICAnnotatedCumulTyping.cumul_typing wfΣ _ _ _ _ _ cT))
                         (cumul_Sym typing Σ Γ Conv _ _ _ cT)).
    destruct (VGReduct.rwit_retype HS hNorm Hv ht') as [(a & hv & cva)].
    constructor. exists (a :: s). split; [econstructor; [exact hs|exact hv]|].
    apply ValueTypedSubst.csub_ass; [exact hc|]. exact (cumul_Sym typing Σ Γ Conv _ _ _ (cva _ ht')).
  - inversion Hr as [|v t' env' ts' Hv Hr' E1 E2]; subst.
    pose proof (hD := ValueTypedSubst.wf_local_vdef_inv wΞ).
    pose proof (hTs := unlift_TypUniv hD). pose proof (hdT := unlift_TermTyp hD).
    destruct (IH env' Hr' (typing_wf_local hTs)) as [(s & hs & hc)].
    pose proof (cT := ValueTypedSubst.csub_conv wfΣ hInj hc T (tSort sT) hTs). cbn [subst] in cT.
    pose proof (cd := ValueTypedSubst.csub_conv wfΣ hInj hc d T hdT).
    pose proof (hd' := type_Cumul Σ Γ _ _ _ sT hd (fst (PCUICAnnotatedCumulTyping.cumul_typing wfΣ _ _ _ _ _ cT))
                         (cumul_Sym typing Σ Γ Conv _ _ _ cT)).
    destruct (VGReduct.rwit_retype HS hNorm Hv hd') as [(a & hv & cva)].
    assert (cda : cumulSpec0 typing Σ Γ Conv (subst0 s d) a (subst0 s T)).
    { exact (ValueTypedSubst.conv_trans wfΣ cd (cva _ hd')). }
    constructor. exists (a :: s). split; [econstructor; [exact hs|exact hv|exact cda]|].
    apply ValueTypedSubst.csub_def; [exact hc|exact cda|]. exact (cumul_Sym typing Σ Γ Conv _ _ _ (cva _ hd')).
Qed.

(** The core: the injection's evaluator call is defined, and a thunk over the code forcing to its value is a
    [gwit] of [subst0 ts t] itself (W3d-1: the environment witnesses the substituends exactly). *)
Lemma inj_core (sn : EngineSpec.SN Σ) Γ env ts Ξ t T c :
  vctx_ok declarations Q Γ -> Forall2 (gw Γ) env ts ->
  subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T -> inj_o Q #|Γ| env (trans t) = Some c ->
  Dm (Cev F0 mr (Eeval (vp_G Q) c env [])) /\
  forall w0 th, Gr (Cev F0 mr (Eeval (vp_G Q) c env [])) w0 -> Thunk.Thunk.force th = force_val w0 ->
    gw Γ (Tthunk (None, c, env) th) (subst0 ts t).
Proof.
  intros Hc Henv Hs ht Eo. pose proof HS as (wfΣ & hInj & translated). pose proof Hc as (Ed & _).
  destruct (inj_o_inv _ _ _ _ _ Eo) as (Ec & HLt & Hcl & Hfx).
  pose proof Henv as Hrs.
  pose proof (Forall2_length Hrs) as Elen.
  pose proof (wf_local_app_l _ _ _ (typing_wf_local ht)) as wΓ.
  pose proof (PCUICSubstitution.substitution (wfΣ := wfΣ) (Δ := []) Hs ht) as hS. cbn in hS.
  set (u := subst0 ts t). pose proof hS as hu.
  assert (Hrs1 : Forall2 (fun v r => ILLazyDecode.tdec v (canonQ Γ r) /\
                   Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans r)) /\
                   iclosed 0 (canonQ Γ r) = true) env ts).
  { eapply Forall2_impl; [exact Hrs|]. intros v r [(Hc' & Hw & Hd & HL & [((B & hr) & _)]) _].
    split; [exact Hd|]. split; [exact HL|]. exact (proj1 (VGWhnf.canon_scoped HS Q Γ r B Hc hr HL)). }
  assert (Hcls : forallb (fun r => iclosed 0 (canonQ Γ r)) ts = true).
  { clear - gcc Hrs1. induction Hrs1 as [|v r env ts [_ [_ H]] _ IH']; [reflexivity|]. cbn [forallb]. rewrite H. exact IH'. }
  assert (Hdecs : ILLazyDecode.tdecs env (map (fun r => canonQ Γ r) ts)).
  { clear - gcc Hrs1. induction Hrs1 as [|v r env ts [H _] _ IH']; constructor; assumption. }
  assert (Hwn : Forall (vtwf Q) env).
  { clear - gcc Hrs. induction Hrs as [|v r env ts [Hw _] _ IH']; constructor; [exact (rwit_twf Hw)|exact IH']. }
  pose proof (ValueTreeGood.nbs_twf0 Q _ Hwn) as Hws.
  assert (Hgs : Forall (good Q (kΓ Γ)) env).
  { clear - gcc Hrs. induction Hrs as [|v r env ts [_ Hg] _ IH']; constructor; [exact Hg|exact IH']. }
  assert (Ecanon : canonQ Γ u = canonQ Γ (subst0 ts t)) by reflexivity.
  assert (Ecode : ILDecode.dsubst (map (fun r => canonQ Γ r) ts) 0 c = canonQ Γ (subst0 ts t)).
  { rewrite Ec, Elen. exact (VGInject.icode_subst Q Γ ts t Ed Hcls). }
  assert (HLu : Forall (vL Q #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans u))).
  { unfold u. rewrite OriginSyntactic.tred_trans_subst.
    apply (LazyReflect.lv_subst lvl declarations _ (trans t) (map trans ts) 0 0).
    - apply Forall_map. clear - gcc Hrs1. induction Hrs1 as [|v r env ts [_ [H _]] _ IH']; constructor; assumption.
    - rewrite length_map, Nat.add_0_r, <- Elen. cbn [Nat.add]. rewrite Ed in HLt. exact HLt. }
  assert (Hcl' : iclosed #|map (fun r => canonQ Γ r) ts| c = true) by (rewrite length_map, <- Elen; exact Hcl).
  assert (HA : Acc (fun a b => cred (mr_rd mr) glob Ft b a) (ILDecode.dsubst (map (fun r => canonQ Γ r) ts) 0 c)).
  { rewrite Ecode, <- Ecanon. exact (ValueTreeGood.canon_acc HS Q sn Γ u _ Hc hu HLu). }
  assert (Hat : Forall (fun g => gidx_to_nat g < kΓ Γ) (atoms_of c)).
  { pose proof (ValueTreeGood.canon_atoms HS Q Γ u _ Hc hu HLu) as H. rewrite Ecanon, <- Ecode in H.
    apply Forall_forall. intros g Hg. apply (proj1 (Forall_forall _ _) H).
    unfold ILDecode.dsubst. apply atoms_of_isubst_r. rewrite atoms_of_strip. exact Hg. }
  assert (He : ILLazyTerm.envh (good Q (kΓ Γ)) (fvs 0 c) env).
  { intros i v _ Hv. exact (proj1 (Forall_forall _ _) Hgs v (nth_error_In _ _ Hv)). }
  destruct (ValueTreeGood.ev_good HS hInjA snA Q Hrf Γ (kΓ Γ) c env _ Hc wΓ ltac:(lia) Hws He Hdecs HA Hcl' Hfx Hat)
    as [Hdom Hres].
  split; [exact Hdom|]. intros w0 th Hg Eth. destruct (Hres w0 Hg) as (_ & _ & Hne & Hgood).
  destruct (ValueTreeGood.ev_graph_fuel _ _ _ w0 Hg) as [n0 Hn0]. specialize (Hn0 n0 (le_n _)).
  ILLazyTree.run_fold_in Hn0.
  assert (Eth0 : Thunk.Thunk.force th = whnf F0 mr gr_none hk_none n0 (vp_G Q) c env) by (unfold whnf; rewrite Hn0; exact Eth).
  split.
  - split; [exact Hc|]. split.
    + exact (susp_twf Γ n0 c env th Hc Hwn Hcl Hfx Eth0).
    + split; [rewrite Ecanon, <- Ecode; constructor; assumption|]. split; [exact HLu|].
      destruct (env_vtys Γ env ts Ξ (typing_wf_local ht) (Forall2_impl Hrs (fun v r => @proj1 _ _)) Hs) as [(s & hs & _)].
      assert (EΞ : #|env| = #|Ξ|) by (rewrite Elen; exact (subslet_length Hs)).
      pose proof (hcode := VGInject.code_at_icode Q Γ #|env| #|Ξ| t EΞ HLt). rewrite <- Ec in hcode.
      destruct (VGInject.vthunk_vty_at HS Q Γ n0 c env th Ξ s t T Hc wΓ Hwn Hcl Hfx Eth0 hs hcode ht) as [hv].
      constructor. split; [exists (subst0 ts T); exact hu|exists (subst0 s t), (subst0 s T); exact hv].
  - destruct Hgood as [M0 HM]. exists M0. intros M HM'. apply ILLazyTerm.hh2_thunk; rewrite Eth; [exact Hne|exact (HM M HM')].
Qed.

Local Abbreviation CD := (PartialLazy.comp_domain ebody).

(** The injection environment of the [gwit] interface: the Iface's [env_wit] at [wit := gwit Q]. *)
Local Abbreviation genv_wit := (ValueTreeDomain.env_wit gw).

(** **H_inject** for [gwit] (the text of [ValueTreeDomain.H_inject_spec] at [wit := gwit]). *)
Theorem H_inject_ok_g (sn : EngineSpec.SN Σ) Γ env ts Ξ t T :
  vctx_ok declarations Q Γ -> genv_wit Γ env ts -> subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  CD (pinject_t PQ #|Γ| env (trans t)) /\
  forall v, ValueTreeDomain.tres (pinject_t PQ #|Γ| env (trans t)) (Some v) -> gw Γ v (subst0 ts t).
Proof.
  intros Hc Henv Hs ht. rewrite pinject_o. destruct (inj_o Q #|Γ| env (trans t)) as [c|] eqn:Eo.
  2:{ split; [exact I|]. intros v Ht. discriminate (ValueTreeDomain.tres_ret_inv _ _ Ht). }
  destruct (inj_core sn Γ env ts Ξ t T c Hc Henv Hs ht Eo) as [Hd Hr]. split.
  - apply ValueTreeOpsDomain.comp_domain_bind; [apply ValueTreeOpsDomain.susp_domain; exact Hd|intros; exact I].
  - intros v Ht. cbn [orec_bind psusp_t] in Ht. destruct (ValueTreeDomain.tres_lazy_inv _ _ _ _ Ht) as (w0 & Hg & Ht').
    cbn [orec_bind] in Ht'. apply ValueTreeDomain.tres_ret_inv in Ht'. injection Ht' as <-.
    apply (Hr w0 _ Hg). rewrite Thunk.Thunk.force_delay. reflexivity.
Qed.

(** *** The declaration injection *)

(** [VGDecl.dc_use]'s code on a cached code, without the suspension. *)
Definition dco (P : vprog) (dc : ValueDeclCache.dcode) (d : nat) (env : list tvalue) : option il :=
  match snd dc with
  | Some (k, c, _) => if Nat.eqb #|env| k then Some c else inj_o P d env (fst dc)
  | None => inj_o P d env (fst dc)
  end.

Lemma dc_use_map P dc d env :
  VGDecl.dc_use P (dcmap (VGDecl.dsusp P) dc) d env = option_map (fun c => VGView.vsusp P c env) (dco P dc d env).
Proof.
  destruct dc as [t0 [[[k c] s0]|]]; cbn [dcmap dco VGDecl.dc_use fst snd option_map].
  - destruct (Nat.eqb _ _); [destruct env, s0; reflexivity|apply vinject_o].
  - apply vinject_o.
Qed.

Lemma inj_o_eq P P' d env t : vp_P P' = vp_P P -> vp_decls P' = vp_decls P -> vp_ctx P' = vp_ctx P ->
  inj_o P' d env t = inj_o P d env t.
Proof. intros EP Ed Ec. unfold inj_o, VGInject.icode, vtbd. rewrite EP, Ed, Ec. reflexivity. Qed.

Lemma dco_eq P P' dc d env : vp_P P' = vp_P P -> vp_decls P' = vp_decls P -> vp_ctx P' = vp_ctx P ->
  dco P' dc d env = dco P dc d env.
Proof.
  intros EP Ed Ec. unfold dco. destruct (snd dc) as [[[k c] s0]|]; [destruct (Nat.eqb _ _); [reflexivity|]|];
    apply inj_o_eq; assumption.
Qed.

(** [vdinject] is a suspension (of the program at hand) over a code read on the stripped program. *)
Lemma vdinject_shape P P' r j d env : vp_P P' = vp_P P -> vp_decls P' = vp_decls P -> vp_ctx P' = vp_ctx P ->
  VGDecl.vdinject P' r j d env = option_map (fun c => VGView.vsusp P' c env)
    (match VGDecl.vdcode P r j with Some dc => dco P dc d env | None => None end).
Proof.
  intros EP Ed Ec. unfold VGDecl.vdinject. rewrite (vdcode_map P P' r j EP Ed).
  destruct (VGDecl.vdcode P r j) as [dc|]; cbn [option_map]; [rewrite dc_use_map, (dco_eq P P' dc d env EP Ed Ec)|]; reflexivity.
Qed.

Lemma vsusp_omap_inj P env o1 o2 :
  option_map (fun c => VGView.vsusp P c env) o1 = option_map (fun c => VGView.vsusp P c env) o2 -> o1 = o2.
Proof.
  destruct o1 as [c1|], o2 as [c2|]; cbn; intros E; try discriminate; [|reflexivity].
  unfold VGView.vsusp in E. inversion E. reflexivity.
Qed.

(** The value a declaration reference reads its handle on, and a handle the cache holds (no fallback call). *)
Definition dref_val (rf : dref tvalue) : tvalue :=
  match rf with DCtor w | DInd w | DRec w | DConstTy w | DProjTy w _ => w end.

Definition dc_hit (P : pprog) (h : ValueDeclCache.hdl) : Prop :=
  match h with
  | ValueDeclCache.HdCtor r => LazyIndex.arr_get (ValueDeclCache.dc_ctors (pp_dc P)) r <> None
  | ValueDeclCache.HdAtom g => LazyIndex.arr_get (ValueDeclCache.dc_atoms (pp_dc P)) g <> None
  end.

Lemma pentry_hit h : dc_hit PQ h -> pentry_t PQ h = o_ret (VGDecl.dentry_of Q h).
Proof.
  unfold pentry_t, VGDecl.dentry_of, ValueDeclCache.dc_entry. cbn [strip_lazy pp_dc].
  destruct h as [r0|g]; cbn [dc_hit strip_lazy pp_dc]; intros H; destruct (LazyIndex.arr_get _ _); try reflexivity; contradiction.
Qed.

Lemma pdcode_hit rf j : (forall h, VGDecl.vhandle Q (dref_val rf) = Some h -> dc_hit PQ h) ->
  pdcode_t PQ rf j = o_ret (VGDecl.vdcode Q rf j).
Proof.
  intros H. unfold pdcode_t, VGDecl.vdcode. change (phandle PQ) with (VGDecl.vhandle Q).
  destruct rf as [w|w|w|w|w p]; cbn [dref_val] in H; destruct (VGDecl.vhandle Q w) as [[r0|g]|] eqn:Eh; try reflexivity;
    try destruct j; try reflexivity; rewrite (pentry_hit _ (H _ eq_refl)); reflexivity.
Qed.

(** Atom handles are table atoms: the cache holds them. *)
Lemma vhandle_atom_lt : forall w g, VGDecl.vhandle Q w = Some (ValueDeclCache.HdAtom g) ->
  gidx_leb (LazyFront.lp_ngi (vp_P Q)) g = false.
Proof.
  fix IH 1. intros w g E. destruct w as [| | | | | | a args|]; cbn [VGDecl.vhandle] in E; try discriminate.
  destruct a as [g'|r0|w'|na d A b rho|r0 fp|p w'|ci pars pr w' brs rho|w']; try discriminate.
  - destruct (gidx_leb _ g') eqn:El; [discriminate|].
    destruct (LazyFront.tb_atom_of _ g'); try discriminate; injection E as <-; exact El.
  - exact (IH w' g E).
  - destruct fp as [| f pre b| | | | | |]; try exact (IH r0 g E).
    destruct f; try exact (IH r0 g E). destruct b; [|exact (IH r0 g E)].
    destruct (ILRed.fix_rel_ok _ _); [exact (IH r0 g E)|discriminate].
  - exact (IH w' g E).
  - destruct (VGView.frozen _ _); [discriminate|exact (IH w' g E)].
  - exact (IH w' g E).
Qed.

Lemma atom_hit g : gidx_leb (LazyFront.lp_ngi (vp_P Q)) g = false -> dc_hit PQ (ValueDeclCache.HdAtom g).
Proof.
  intros Hl. cbn [dc_hit strip_lazy pp_dc]. rewrite (vp_dc_eq Q). cbn [ValueDeclCache.dc_build ValueDeclCache.dc_atoms].
  rewrite LazyIndex.arr_get_of, nth_error_map.
  rewrite gidx_leb_spec, (LazyFront.lp_ngi_eq (vp_P Q)), gidx_to_of in Hl. apply Nat.leb_gt in Hl.
  destruct (nth_error (gidx_seq _) (gidx_to_nat g)) eqn:E; [discriminate|].
  apply nth_error_None in E. rewrite gidx_seq_length in E. lia.
Qed.

(** A constructor handle's fallback entry (a cache miss): since the cache suspends constant types only
    (WP-U7f2c), the deferred [Cdc … (DQentry (HdCtor r))] call issues no suspension (its only field call
    is [DQtel], a pure telescope), so it is in the domain unconditionally ([ok_dc_entry] with no field
    term), and its telescope is the one [dentry_of] reads. *)
Lemma pentry_ctor r : CD (pentry_t PQ (ValueDeclCache.HdCtor r)) /\
  forall e, orec_returns ebody (pentry_t PQ (ValueDeclCache.HdCtor r)) e ->
    ValueDeclCache.de_tel e = ValueDeclCache.de_tel (VGDecl.dentry_of Q (ValueDeclCache.HdCtor r)).
Proof.
  unfold pentry_t, VGDecl.dentry_of, ValueDeclCache.dc_entry. cbn [strip_lazy pp_dc pp_decls pp_P].
  destruct (LazyIndex.arr_get _ r) as [th|] eqn:Ea.
  - split; [exact I|]. intros e He. apply orec_returns_ret_inv in He. subst e. reflexivity.
  - match goal with |- context [o_lazy LTop ?x _] => set (x0 := x) end.
    assert (Hok : PartialLazyFuel.ok_top ebody ebot 3 3 x0).
    { apply ValueLoadDomain.ok_dc_entry. intros q Hq k t Hkt.
      cbn [ValueLoadDomain.dcq_fields In] in Hq. destruct Hq as [<-|[<-|[<-|[<-|[]]]]]; destruct Hkt. }
    pose proof (PartialLazyFuel.ok_top_graph ebody ebot 3 3 x0 Hok) as Hg.
    unfold x0 in Hg. rewrite ValueTreeOps.top_dc_entry in Hg by lia. fold x0 in Hg.
    split; [split; [eexists; exact Hg|intros; exact I]|].
    intros e He. destruct (orec_returns_lazy_inv ebody _ _ _ _ He) as (v & Hv & Hk).
    apply orec_returns_ret_inv in Hk. rewrite (graph_functional _ _ _ _ Hv Hg) in Hk. subst e.
    rewrite Thunk.Thunk.force_pure. unfold ValueDeclCache.mk_entry.
    destruct (LazyFront.tb_ctor_of _ r) as [[i k] u]. unfold ValueDeclCache.de_tel. cbn [ValueDeclCache.de_tel_t].
    rewrite !Thunk.Thunk.force_delay. reflexivity.
Qed.

(** [pdcode_t] is defined and returns [vdcode], on every handle (no cache-hit premise). *)
Lemma pdcode_ok rf j : CD (pdcode_t PQ rf j) /\ forall v, orec_returns ebody (pdcode_t PQ rf j) v -> v = VGDecl.vdcode Q rf j.
Proof.
  assert (Hret : forall (x : option ValueDeclCache.dcode), CD (o_ret x : tree _) /\ forall v, orec_returns ebody (o_ret x) v -> v = x).
  { intros x. split; [exact I|]. intros v Hv. symmetry. exact (orec_returns_ret_inv _ _ _ Hv). }
  unfold pdcode_t, VGDecl.vdcode. change (phandle PQ) with (VGDecl.vhandle Q).
  destruct rf as [w|w|w|w|w p]; destruct (VGDecl.vhandle Q w) as [[r0|g]|] eqn:Eh; try destruct j; try apply Hret;
    try (rewrite (pentry_hit _ (atom_hit g (vhandle_atom_lt _ g Eh))); cbn [orec_bind]; apply Hret).
  all: destruct (pentry_ctor r0) as [Hd He]; split;
    [apply ValueTreeOpsDomain.comp_domain_bind; [exact Hd|intros; exact I]|].
  all: intros v Hv; destruct (orec_returns_bind_inv _ _ _ _ Hv) as (e & Hr & Hk);
    apply orec_returns_ret_inv in Hk; subst v; rewrite (He e Hr); reflexivity.
Qed.

(** **H_dinject** for [gwit] on EVERY reference (WP-urp-u7f2c-int): with the cache suspending constant types
    only, a constructor handle's fallback entry issues no suspension ([pentry_ctor]), so the cache-hit premise
    of [H_dinject_ok_g] below is not needed. *)
Theorem H_dinject_ok_g_any (sn : EngineSpec.SN Σ) Γ rf j env ts Ξ t T :
  (forall d env', VGDecl.vdinject Q rf j d env' = VGInject.vinject Q d env' (trans t)) ->
  vctx_ok declarations Q Γ -> genv_wit Γ env ts -> subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  CD (pdinject_t PQ rf j #|Γ| env) /\
  forall v, ValueTreeDomain.tres (pdinject_t PQ rf j #|Γ| env) (Some v) -> gw Γ v (subst0 ts t).
Proof.
  intros Hpre Hc Henv Hs ht.
  pose proof (Hpre #|Γ| env) as E0.
  rewrite (vdinject_shape Q Q rf j #|Γ| env eq_refl eq_refl eq_refl), vinject_o in E0.
  apply vsusp_omap_inj in E0.
  assert (Hdom : forall c, inj_o Q #|Γ| env (trans t) = Some c -> Dm (Cev F0 mr (Eeval (vp_G Q) c env [])))
    by (intros c Ec; exact (proj1 (inj_core sn Γ env ts Ξ t T c Hc Henv Hs ht Ec))).
  assert (Hpi : forall t0, inj_o Q #|Γ| env t0 = inj_o Q #|Γ| env (trans t) -> CD (pinject_t PQ #|Γ| env t0)).
  { intros t0 Et. rewrite pinject_o, Et. destruct (inj_o Q #|Γ| env (trans t)) as [c|] eqn:Eo; [|exact I].
    apply ValueTreeOpsDomain.comp_domain_bind; [apply ValueTreeOpsDomain.susp_domain; exact (Hdom c eq_refl)|intros; exact I]. }
  split.
  - unfold pdinject_t. destruct (pdcode_ok rf j) as [Hd Hr].
    apply ValueTreeOpsDomain.comp_domain_bind; [exact Hd|]. intros o Ho. rewrite (Hr o Ho).
    destruct (VGDecl.vdcode Q rf j) as [dc|] eqn:Ev; [|exact I].
    destruct dc as [t0 [[[k c] s0]|]]; cbn [dco fst snd] in E0; unfold pdc_use_t.
    + destruct (Nat.eqb #|env| k) eqn:Ek; [|exact (Hpi t0 E0)].
      destruct env as [|e0 env0]; [destruct s0; [exact I|]|];
      (apply ValueTreeOpsDomain.comp_domain_bind; [apply ValueTreeOpsDomain.susp_domain; apply Hdom; symmetry; exact E0|intros; exact I]).
    + exact (Hpi t0 E0).
  - intros v Ht. destruct (ValueTreeGoodOps.tres_fuel _ _ Ht) as [K HK].
    assert (Hv : forall N0, exists Q', N0 <= vp_fuel Q' /\ vF Q' = F0 /\ vp_G Q' = vp_G Q /\ vp_P Q' = vp_P Q /\
               Some v = option_map (fun c => VGView.vsusp Q' c env) (inj_o Q #|Γ| env (trans t))).
    { intros N0. destruct (Hrf (Nat.max (Nat.max K N0) 3)) as (Q' & hle & E & R). exists Q'.
      destruct (ValueTreeVerdict.refuel_fields Q Q' E) as (EP & Ed & Ec & Eg & Edl).
      split; [lia|]. split; [unfold vF; rewrite EP, Edl; reflexivity|]. split; [exact (f_equal pp_G E)|]. split; [exact EP|].
      pose proof (HK (vp_fuel Q') (vp_fuel Q') (vp_fuel Q') ltac:(lia) ltac:(lia) ltac:(lia)) as Hi. rewrite <- E in Hi.
      pose proof (ValueTreeLazy.dinject_agree (vp_fuel Q') Q' ltac:(lia) eq_refl
                    (PartialLazyFuel.f_depth ebody ebot (PartialLazyFuel.f_top ebody ebot (vp_fuel Q') (vp_fuel Q')) (vp_fuel Q'))
                    rf j #|Γ| env) as Ea.
      rewrite <- E0, <- (vdinject_shape Q Q' rf j #|Γ| env EP Ed Ec), <- Hi. first [exact Ea|exact (eq_sym Ea)]. }
    destruct (inj_o Q #|Γ| env (trans t)) as [c|] eqn:Eo.
    2:{ destruct (Hv 0) as (Q' & _ & _ & _ & _ & Ev). discriminate Ev. }
    destruct (Hdom c eq_refl) as [w0 Hw0].
    destruct (ValueTreeGood.ev_graph_fuel _ _ _ w0 Hw0) as [N0 HN0].
    destruct (Hv N0) as (Q' & hN & EF & EG & EP & Ev). injection Ev as ->.
    apply (proj2 (inj_core sn Γ env ts Ξ t T c Hc Henv Hs ht Eo) w0 _ Hw0).
    rewrite Thunk.Thunk.force_delay. unfold whnf. rewrite EF, EG, EP.
    pose proof (HN0 (vp_fuel Q') hN) as En. ILLazyTree.run_fold_in En. rewrite En. reflexivity.
Qed.


(** **H_dinject** for [gwit] (the text of [ValueTreeDomain.H_dinject_spec] at [wit := gwit]), in its WP-urp-u7w
    form with the cache-hit premise on CONSTRUCTOR handles (atom handles always hit, [atom_hit]).  Since
    WP-U7f2c the premise is redundant: a constructor's fallback entry issues no suspension, so the statement
    follows from [H_dinject_ok_g_any]; it is kept, unchanged, for the record of WP-urp-u7w. *)
Theorem H_dinject_ok_g (sn : EngineSpec.SN Σ) Γ rf j env ts Ξ t T :
  (forall d env', VGDecl.vdinject Q rf j d env' = VGInject.vinject Q d env' (trans t)) ->
  (forall r, VGDecl.vhandle Q (dref_val rf) = Some (ValueDeclCache.HdCtor r) -> dc_hit PQ (ValueDeclCache.HdCtor r)) ->
  vctx_ok declarations Q Γ -> genv_wit Γ env ts -> subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  CD (pdinject_t PQ rf j #|Γ| env) /\
  forall v, ValueTreeDomain.tres (pdinject_t PQ rf j #|Γ| env) (Some v) -> gw Γ v (subst0 ts t).
Proof. intros Hpre _. exact (H_dinject_ok_g_any sn Γ rf j env ts Ξ t T Hpre). Qed.

End Inject.

