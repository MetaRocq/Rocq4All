(* Distributed under the terms of the MIT license. *)
(** * WP-Q Q4: soundness of the quotient step ([vquot], LAZY_URP_NOFUEL §2.14 U4/U6)

    [lv_quot_step n : lv_reduce n -> lv_quot (S n)]: a step of [vquot] on a
    held weak head [w] of a typed [t : A] answers a value meaning a term
    convertible to [t].  The certificate's rule is [rk_quot_lift] /
    [rk_quot_ind] (upstream's [dn_quot_lift]/[dn_quot_ind], [Red1aK]); its
    soundness is [Red1aKQuot.quot_lift_sound]/[quot_ind_sound].  The proof
    follows the engine's text:

    - the weak head's view [(HConst c u, K)] and the declaration handle give a
      declared constant of kind [QuotLift]/[QuotInd] ([decl_of_eq],
      [agree_template_constant]); [vapp_run K = (apps, K')] splits the view's
      frames into the eliminator spine [mkApps (tConst c u) zs] (the
      application run, [fapps_frames]) and the frames beyond it;
    - the relevance read is [quot_matched_relevant];
    - the matched node is reduced by [vreduce _ _ true] ([lv_reduce] at the
      level below: a held value of a term convertible to the node), whose view
      is a [Quot.mk] spine with three arguments ([vquot_mk]);
      [quot_mk_node_scod] gives the stored codomain's sort,
      [quot_function_domain_declared] the reduct's node;
    - the spine with the node replaced ([app_argument_comparison_sound]) steps
      by the rule ([quot_*_sound]); the further arguments by
      [mkApps_head_comparison_sound]; the reduct is [apply_holds]'s
      (the fourth node applied to [Quot.mk]'s third argument and the rest),
      plugged under [K'] ([frames_congr], [plug_suffix_holds]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICGlobalEnv
  PCUICAnnotatedSpine.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.SafeChecker Require TemplateConversionPartial TemplateConversionSimulations.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound Red1aKQuot.
From MetaRocq.Lazy Require ValueDriverSoundC ValueDriverSoundD.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundQ (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue) (G : VGUARD_SOUND L).
Module Import VD := ValueDriverSound L G.
Module C := ValueDriverSoundC.ValueDriverSoundC L G.
Module SD := ValueDriverSoundD.ValueDriverSoundD L G.

(** ** Facts on the application run of a view *)

Lemma vapp_run_spec (K : list (vframe L.value)) :
  K = fst (vapp_run K) ++ snd (vapp_run K) /\ Forall C.isfapp (fst (vapp_run K)).
Proof.
  induction K as [|[xs| | |] K [ih1 ih2]]; cbn; try (split; [reflexivity|constructor]).
  destruct (vapp_run K) as [a b]. cbn in ih1, ih2 |- *. split; [now rw -ih1|constructor; [exact I|exact ih2]].
Qed.

Lemma vapp_args_values (K : list (vframe L.value)) : vapp_args K = concat (map C.fapp_values K).
Proof. reflexivity. Qed.

Section Q.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {hH : LazyHeads Σ}
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation vctx_ok := (@vctx_ok cf _ Σ declarations).
Local Abbreviation holds := (@L.holds cf _ Σ declarations).
Local Abbreviation frames_of := (@L.frames_of cf _ Σ declarations P).
Local Abbreviation origin := (@L.origin cf _ Σ declarations).

(** A constant read through a view's declaration handle is declared, with the
    translated body. *)
Lemma view_lookup {Γ w c u K r cb} :
  L.ctx_ok declarations P Γ -> L.view P w = (HConst c u, K) ->
  L.decl_of P w = Some (r, Ast.Env.ConstantDecl cb) ->
  template_lookup declarations c = Some (Ast.Env.ConstantDecl cb).
Proof.
  intros ok vw dw.
  destruct (L.decl_of_eq P Γ w (HConst c u) K c ok vw eq_refl) as [r' e].
  rw dw in e. destruct (template_lookup declarations c) as [D|] eqn:look; [|discriminate e].
  cbn in e. now injection e as _ <-.
Qed.

Lemma view_constant {Γ w c u K r cb} :
  L.ctx_ok declarations P Γ -> L.view P w = (HConst c u, K) ->
  L.decl_of P w = Some (r, Ast.Env.ConstantDecl cb) ->
  ∑ decl, declared_constant Σ c decl × (cb = trans_constant_body decl).
Proof.
  intros ok vw dw. exact (agree_template_constant wfΣ translated c cb (view_lookup ok vw dw)).
Qed.

(** The view of a held weak head with a constant head: the eliminator spine
    of the application run, under the frames beyond it. *)
Lemma const_spine {Γ m w t c u K} :
  holds P Γ w t -> L.whnf m P w = Some w -> L.view P w = (HConst c u, K) ->
  ∥ ∑ zs, frames_of Γ (mkApps (tConst c u) zs) (snd (vapp_run K)) t ×
     Forall2 (fun v a => holds P Γ v a) (vapp_args (fst (vapp_run K))) (map aa_arg zs) ∥.
Proof.
  intros held fixed vw.
  destruct (view_holds_at wfΣ hInj translated m P Γ w t _ _ held fixed vw) as [[vo] _].
  destruct (C.view_of_rigid P (h := HConst c u) I vo) as [x [B [ho [_ fo]]]].
  rw (C.head_const_inv P ho) in fo.
  destruct (vapp_run_spec K) as [eK shape].
  rw eK in fo. destruct (C.frames_split P fo) as [y [f1 f2]].
  destruct (C.fapps_frames P shape f1) as [zs [-> hzs]].
  exact (sq (zs; (f2, hzs))).
Qed.

(** The matched node after [vreduce _ _ true]: a held [Quot.mk] spine with
    three arguments, convertible to the node. *)
Lemma quot_node n {Γ Γv x X a a' m3} :
  @lv_reduce cf _ Σ declarations oracle P n -> vctx_ok P Γv Γ ->
  typing Σ Γ x X -> holds P Γ a x ->
  vreduce universes oracle P n Γv true a = Some (a', L.view P a') ->
  vquot_mk P a' (L.view P a') = Some m3 ->
  ∥ ∑ mk u' decl' k1 k2 k3, declared_constant Σ mk decl' × (decl'.(cst_quot) = Some QuotMk) ×
     holds P Γ m3 k3.(aa_arg) ×
     cumulSpec0 typing Σ Γ Conv x (mkApps (tConst mk u') [k1; k2; k3]) X ∥.
Proof.
  intros reduces ok tx ha ered emk.
  destruct (reduces true Γ Γv x X a a' _ ok tx ha ered) as [[[ua [hua cua]]] [m fx]].
  unfold vquot_mk in emk.
  destruct (L.view P a') as [ha' Ka] eqn:va. destruct ha' as [| | | | | |mk u'| | |]; try discriminate emk.
  destruct (vsplit_args (vnorm Ka)) as [[|m1 [|m2 [|m3' [|]]]]|] eqn:es; try discriminate emk.
  destruct (L.decl_of P a') as [[hr [cbm|]]|] eqn:dm; try discriminate emk.
  destruct (Ast.Env.cst_quot cbm) as [[]|] eqn:km; try discriminate emk.
  injection emk as <-.
  destruct (view_constant (proj1 ok) va dm) as [decl' [dmk ->]].
  destruct (view_holds_at wfΣ hInj translated m P Γ a' ua _ _ hua fx va) as [[vo] _].
  destruct (C.view_of_rigid P (h := HConst mk u') I vo) as [y [B [ho [_ fo]]]].
  rw (C.head_const_inv P ho) in fo.
  pose proof (fo' := C.frames_vnorm P fo).
  destruct (C.vsplit_shape _ _ es) as [shape vals].
  destruct (C.fapps_frames P shape fo') as [zs [-> hzs]].
  rw vals in hzs.
  destruct zs as [|k1 [|k2 [|k3 [|]]]]; cbn [map] in hzs;
    try (apply Forall2_length in hzs; discriminate hzs).
  inversion hzs as [|? ? ? ? _ hzs2]; subst.
  inversion hzs2 as [|? ? ? ? _ hzs3]; subst.
  inversion hzs3 as [|? ? ? ? h3 _]; subst.
  exact (sq (mk; (u'; (decl'; (k1; (k2; (k3; (dmk, (km, (h3, cua)))))))))).
Qed.

(** The step on the spine, up to the plug: the eliminator spine [y] (under the
    frames [K'] in the input's term) converts to the term [ur] held by the
    applied reduct. *)
Lemma quot_core n {Γ Γv w0 t0 A c u K r cb matched apps K' a a' m3 fn rr} :
  @lv_reduce cf _ Σ declarations oracle P n -> vctx_ok P Γv Γ ->
  holds P Γ w0 t0 -> L.whnf n P w0 = Some w0 -> typing Σ Γ t0 A ->
  L.view P w0 = (HConst c u, K) -> L.decl_of P w0 = Some (r, Ast.Env.ConstantDecl cb) ->
  vquot_matched cb = Some matched -> vapp_run K = (apps, K') ->
  nth_error (vapp_args apps) matched = Some a ->
  TemplateConversionPartial.TemplatePartial.template_quot_relevance cb u matched = Some Relevant ->
  vreduce universes oracle P n Γv true a = Some (a', L.view P a') ->
  vquot_mk P a' (L.view P a') = Some m3 -> nth_error (vapp_args apps) 3 = Some fn ->
  L.apply n P fn (m3 :: skipn (S matched) (vapp_args apps)) = Some rr ->
  ∥ ∑ y ur, frames_of Γ y K' t0 × holds P Γ rr ur ×
     (forall T, typing Σ Γ y T -> cumulSpec0 typing Σ Γ Conv y ur T) ∥.
Proof.
  intros reduces ok held0 fixed0 typed0 vw dw em erun ea erel ered emk efn eap.
  destruct (view_constant (proj1 ok) vw dw) as [decl [hd ->]].
  destruct (const_spine held0 fixed0 vw) as [[zs [f2 hzs]]].
  rw erun in f2. rw erun in hzs. cbn [fst snd] in f2, hzs.
  destruct (C.frames_typed wfΣ P f2 typed0) as [Y [tyY]].
  unfold vquot_matched in em. rw trans_cst_quot in em.
  pose proof (hl := Forall2_length hzs). rw length_map in hl.
  pose proof (la := nth_error_Some_length ea).
  destruct (cst_quot decl) as [[]|] eqn:hk; try discriminate em; injection em as <-.
  - (* [Quot.lift]: six nodes, the sixth matched *)
    destruct zs as [|n1 [|n2 [|n3 [|n4 [|n5 [|n6 post]]]]]]; cbn [length] in hl; try lia.
    pose proof (ha := Forall2_nth_error 5 a n6.(aa_arg) hzs ea eq_refl).
    pose proof (hfn := Forall2_nth_error 3 fn n4.(aa_arg) hzs efn eq_refl).
    pose proof (hpost := Forall2_skipn _ _ _ _ _ 6 hzs). cbn [skipn map] in hpost.
    pose proof (hrel := quot_matched_relevant wfΣ hInj QuotLift hd hk eq_refl tyY
      (eq_refl : nth_error (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: post) 5 = Some n6) erel).
    destruct (ComputationalSoundness.annotated_mkApps_argument tyY (n := 5) (a := n6) eq_refl) as [tn6 _].
    destruct (quot_node n reduces ok tn6 ha ered emk) as [[mk [u' [decl' [k1 [k2 [k3 [dmk [hkm [hm3 cua]]]]]]]]]].
    pose proof (tyua := (cumul_typing wfΣ _ Conv _ _ _ cua).2).
    pose proof (hscod := quot_mk_node_scod wfΣ hInj dmk hkm tyua).
    destruct (quot_function_domain_declared wfΣ u n1 n2 n3 hd hk (inl eq_refl)) as [na [sA [sB [A0 [B0 hdom]]]]].
    set (n6' := mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod)
      (mkApps (tConst mk u') [k1; k2; k3])).
    set (inner := mkApps (tConst c u) [n1; n2; n3; n4; n5; n6]).
    set (reduct := tApp na sA sB A0 B0 n4.(aa_arg) k3.(aa_arg)).
    assert (step : forall T, typing Σ Γ inner T -> cumulSpec0 typing Σ Γ Conv inner reduct T).
    { intros T hT. pose proof (s1 := ComputationalSoundness.app_argument_comparison_sound wfΣ hT cua).
      pose proof (hT' := (cumul_typing wfΣ _ Conv _ _ _ s1).2).
      change (typing Σ Γ (mkApps (tConst c u) [n1; n2; n3; n4; n5; n6']) T) in hT'.
      exact (value_trans_chain wfΣ s1 (quot_lift_sound wfΣ hInj (n6 := n6') (u' := u') (mk1 := k1) (mk2 := k2) (mk3 := k3) hd hk dmk hkm eq_refl hrel hscod hdom hT')). }
    change (typing Σ Γ (mkApps inner post) Y) in tyY.
    pose proof (hy := ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ inner reduct post step).
    pose proof (cy := hy Y tyY).
    pose proof (ty1 := (cumul_typing wfΣ _ Conv _ _ _ cy).2).
    change (mkApps reduct post) with (mkApps n4.(aa_arg) (mk_app_annot na sA sB A0 B0 k3.(aa_arg) :: post)) in ty1.
    destruct (L.apply_holds env n P Γ n4.(aa_arg) (mk_app_annot na sA sB A0 B0 k3.(aa_arg) :: post) Y fn _ rr ty1 hfn
      ltac:(constructor; [exact hm3|exact hpost]) eap) as [[ur [hur cur]]].
    apply sq. exists (mkApps inner post), ur. split; [exact f2|split; [exact hur|]].
    intros T hT. pose proof (c1 := hy T hT).
    exact (value_trans_chain wfΣ c1 (conv_retarget (wfΣ := wfΣ) cur (cumul_typing wfΣ _ Conv _ _ _ c1).2)).
  - (* [Quot.ind]: five nodes, the fifth matched *)
    destruct zs as [|n1 [|n2 [|n3 [|n4 [|n5 post]]]]]; cbn [length] in hl; try lia.
    pose proof (ha := Forall2_nth_error 4 a n5.(aa_arg) hzs ea eq_refl).
    pose proof (hfn := Forall2_nth_error 3 fn n4.(aa_arg) hzs efn eq_refl).
    pose proof (hpost := Forall2_skipn _ _ _ _ _ 5 hzs). cbn [skipn map] in hpost.
    pose proof (hrel := quot_matched_relevant wfΣ hInj QuotInd hd hk eq_refl tyY
      (eq_refl : nth_error (n1 :: n2 :: n3 :: n4 :: n5 :: post) 4 = Some n5) erel).
    destruct (ComputationalSoundness.annotated_mkApps_argument tyY (n := 4) (a := n5) eq_refl) as [tn5 _].
    destruct (quot_node n reduces ok tn5 ha ered emk) as [[mk [u' [decl' [k1 [k2 [k3 [dmk [hkm [hm3 cua]]]]]]]]]].
    destruct (quot_function_domain_declared wfΣ u n1 n2 n3 hd hk (inr eq_refl)) as [na [sA [sB [A0 [B0 hdom]]]]].
    set (n5' := mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod)
      (mkApps (tConst mk u') [k1; k2; k3])).
    set (inner := mkApps (tConst c u) [n1; n2; n3; n4; n5]).
    set (reduct := tApp na sA sB A0 B0 n4.(aa_arg) k3.(aa_arg)).
    assert (step : forall T, typing Σ Γ inner T -> cumulSpec0 typing Σ Γ Conv inner reduct T).
    { intros T hT. pose proof (s1 := ComputationalSoundness.app_argument_comparison_sound wfΣ hT cua).
      pose proof (hT' := (cumul_typing wfΣ _ Conv _ _ _ s1).2).
      change (typing Σ Γ (mkApps (tConst c u) [n1; n2; n3; n4; n5']) T) in hT'.
      exact (value_trans_chain wfΣ s1 (quot_ind_sound wfΣ hInj (n5 := n5') (u' := u') (mk1 := k1) (mk2 := k2) (mk3 := k3) hd hk dmk hkm eq_refl hrel hdom hT')). }
    change (typing Σ Γ (mkApps inner post) Y) in tyY.
    pose proof (hy := ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ inner reduct post step).
    pose proof (cy := hy Y tyY).
    pose proof (ty1 := (cumul_typing wfΣ _ Conv _ _ _ cy).2).
    change (mkApps reduct post) with (mkApps n4.(aa_arg) (mk_app_annot na sA sB A0 B0 k3.(aa_arg) :: post)) in ty1.
    destruct (L.apply_holds env n P Γ n4.(aa_arg) (mk_app_annot na sA sB A0 B0 k3.(aa_arg) :: post) Y fn _ rr ty1 hfn
      ltac:(constructor; [exact hm3|exact hpost]) eap) as [[ur [hur cur]]].
    apply sq. exists (mkApps inner post), ur. split; [exact f2|split; [exact hur|]].
    intros T hT. pose proof (c1 := hy T hT).
    exact (value_trans_chain wfΣ c1 (conv_retarget (wfΣ := wfΣ) cur (cumul_typing wfΣ _ Conv _ _ _ c1).2)).
Qed.

(** ** The quotient step *)

Lemma lv_quot_zero : @lv_quot cf _ Σ declarations oracle P 0.
Proof. intros Γ Γv t A w r _ _ _ _ computed. vrows_in computed; discriminate computed. Qed.

Theorem lv_quot_step n :
  @lv_reduce cf _ Σ declarations oracle P n -> @lv_quot cf _ Σ declarations oracle P (S n).
Proof.
  intros reduces Γ Γv t A w r ok typed held fixed computed.
  rewrite vquot_S in computed. cbn beta iota zeta in computed.
  (* ARCH-S: [w] is a weak head, no weak head re-taken *)
  pose proof (ew0 := L.is_whnf_whnf n P w (whnfd_is_whnf P held fixed)).
  pose proof (fixed0 := ew0).
  destruct (whnf_conv wfΣ hInj translated n P typed held ew0) as [[t0 [held0 ct0]]].
  pose proof (typed0 := (cumul_typing wfΣ _ Conv _ _ _ ct0).2).
  destruct (L.view P w) as [h K] eqn:vw.
  destruct h as [| | | | | |c u| | |]; try discriminate computed.
  destruct (L.decl_of P w) as [[hr [cb|mib]]|] eqn:dw; try discriminate computed.
  destruct (vquot_matched cb) as [matched|] eqn:em; [|discriminate computed].
  destruct (vapp_run K) as [apps K'] eqn:erun.
  destruct (nth_error (vapp_args apps) matched) as [a|] eqn:ea; [|discriminate computed].
  destruct (TemplateConversionPartial.TemplatePartial.template_quot_relevance cb u matched) as [[|]|] eqn:erel;
    try discriminate computed.
  fold (vreduce universes oracle P) in computed.
  destruct (vreduce universes oracle P n Γv true a) as [[a' hK_ered]|] eqn:ered; [|discriminate computed]. pose proof (vreduce_view _ _ _ _ _ _ _ _ _ ered) as e_ered; subst hK_ered.
  destruct (vquot_mk P a' (L.view P a')) as [m3|] eqn:emk;
    destruct (nth_error (vapp_args apps) 3) as [fn|] eqn:efn; try discriminate computed.
  destruct (L.apply n P fn (m3 :: skipn (S matched) (vapp_args apps))) as [rr|] eqn:eap; [|discriminate computed].
  destruct (L.plug n P K' rr) as [r'|] eqn:epl; [|discriminate computed].
  injection computed as <-.
  destruct (quot_core n reduces ok held0 fixed0 typed0 vw dw em erun ea erel ered emk efn eap)
    as [[y [ur [f2 [hur hy]]]]].
  destruct (vapp_run_spec K) as [eK _]. rw erun in eK. cbn [fst snd] in eK.
  rw eK in vw.
  (* D5′ drop (WP-urp-u8fix): any frames beyond the application run *)
  destruct (SD.frames_congr_decoded wfΣ P f2 ur hy (SD.frames_decoded_suffix wfΣ hInj translated P f2 held0 fixed0 vw))
    as [t2 [fr2 [ct dfr2]]].
  pose proof (ctA := ct A typed0).
  pose proof (tyt2 := (cumul_typing wfΣ _ Conv _ _ _ ctA).2).
  destruct (L.plug_suffix_holds env n P Γ w t0 _ apps K' rr ur t2 A r' held0 (is_whnf_at P held0 fixed0) vw hur fr2 dfr2 tyt2 epl)
    as [[t3 [h3 c3]]].
  exact (sq (t3; (h3, value_trans_chain wfΣ ct0 (value_trans_chain wfΣ ctA c3)))).
Qed.

End Q.
End ValueDriverSoundQ.
