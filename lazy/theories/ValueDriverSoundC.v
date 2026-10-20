(* Distributed under the terms of the MIT license. *)
(** * WP-V4 (C): the argument spine, the frames, and the level and
    constant heads of the value-level driver

    The steps [lv_args (S n)] and [lv_frames (S n)] of the level facts of
    [ValueDriverSound] (Part 3), and the soundness of [vneutral]'s level
    and constant cases from [lv_frames n].  [lv_args_step] is the value-level
    copy of [TemplateConversionPositive.template_compare_argument_spine_accepts]:
    the head's type is exposed by [vreduce] (its origin from [lv_reduce]),
    read as a product by [vprod_view], and the codomain is instantiated by
    the closure clause G2b ([L.closure_inst_holds]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst
  PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionComparison TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionPositive TemplateConversionWorkerPositive TemplateConversionSpine
  TemplateConversionInferenceSoundness TemplateConversionEnvironment TemplateConversionGlobalPositive.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundC (L : VALUE_ENGINE).
Module Import D := ValueDriverSound L.

(** ** Syntactic facts: decoding application frames, and the spine of a
    translated term whose head is a variable or a constant *)

Lemma decodes_app P d xs ys :
  L.decodes P d (xs ++ ys) =
  match L.decodes P d xs with
  | Some a => option_map (app a) (L.decodes P d ys)
  | None => None
  end.
Proof.
  unfold L.decodes. induction xs as [|x xs ih]; cbn.
  - by destruct (monad_map (L.decode P d) ys).
  - destruct (L.decode P d x); [|reflexivity]. rw ih.
    destruct (monad_map (L.decode P d) xs); [|reflexivity].
    by destruct (monad_map (L.decode P d) ys).
Qed.

Lemma decode_frames_fapps P d K xs x :
  vfapps K = Some xs ->
  L.decode_frames P d K x = option_map (Ast.mkApps x) (L.decodes P d xs).
Proof.
  induction K as [|F K ih] in xs, x |- *; cbn [vfapps].
  - intros [= <-]. reflexivity.
  - destruct F as [args| | |]; try discriminate.
    destruct (vfapps K) as [xs'|] eqn:rest; [|discriminate]. intros [= <-].
    cbn [L.decode_frames L.decode_frame]. rw decodes_app.
    destruct (L.decodes P d args) as [a|]; [|reflexivity]. cbn [option_map].
    rw (ih xs' _ eq_refl).
    destruct (L.decodes P d xs'); [|reflexivity]. cbn. now rw AstUtils.mkApps_app.
Qed.

Lemma decodes_decode P d xs ts :
  L.decodes P d xs = Some (map trans ts) ->
  Forall2 (fun v t => L.decode P d v = Some (trans t)) xs ts.
Proof.
  unfold L.decodes. induction xs as [|x xs ih] in ts |- *; destruct ts as [|t ts]; cbn.
  - constructor.
  - discriminate.
  - destruct (L.decode P d x); [|discriminate].
    destruct (monad_map (L.decode P d) xs); discriminate.
  - destruct (L.decode P d x) as [x'|] eqn:e; [|discriminate].
    destruct (monad_map (L.decode P d) xs) as [l|] eqn:r; [|discriminate].
    intros [= e1 e2]. constructor; [now rw e e1|apply ih; now rw e2].
Qed.

(** The values of the application frames are the frames' values. *)
Lemma vfapps_values K xs : vfapps K = Some xs -> concat (map frame_values K) = xs.
Proof.
  induction K as [|F K ih] in xs |- *; cbn [vfapps].
  - now intros [= <-].
  - destruct F as [args| | |]; try discriminate.
    destruct (vfapps K) as [xs'|] eqn:rest; [|discriminate]. intros [= <-].
    cbn. now rw (ih _ eq_refl).
Qed.


(** A translated term whose spine starts at a variable or a constant is
    an application spine of that head: the translation produces an
    application at a non-application head only for saturated inductives
    and constructors, whose head is different. *)
Lemma trans_mkApps_simple_inv h t as0 :
  match h with tRel _ | tConst _ _ => True | _ => False end ->
  trans t = Ast.mkApps (trans h) as0 ->
  ∑ zs, (t = mkApps h zs) × (map (fun a => trans a.(aa_arg)) zs = as0).
Proof.
  intros simple e.
  destruct (decompose_app t) as [hd zs] eqn:da.
  pose proof (notapp := decompose_app_notApp _ _ _ da).
  apply decompose_app_inv in da. subst t.
  rw trans_mkApps in e.
  assert (hh : ~~ Ast.isApp (trans h)) by (destruct h; try contradiction; reflexivity).
  pose proof (dh := f_equal AstUtils.decompose_app e).
  rw (AstUtils.decompose_app_mkApps _ _ hh) in dh.
  destruct hd; try discriminate notapp; cbn [trans] in dh.
  all: try (rw AstUtils.mkApps_app AstUtils.decompose_app_mkApps in dh; [reflexivity|];
    destruct h; try contradiction; discriminate dh).
  all: try (rw AstUtils.decompose_app_mkApps in dh; [reflexivity|];
    destruct h; try contradiction; discriminate dh).
  all: try (rw AstUtils.decompose_app_mkApps in dh; [reflexivity|]).
  3: { destruct prim as [tag model]. destruct model; cbn [trans trans_prim projT2] in dh.
    all: rw AstUtils.decompose_app_mkApps in dh; [reflexivity|].
    all: destruct h; try contradiction; discriminate dh. }
  all: injection dh as eh ea; destruct h; try contradiction; cbn in eh; try discriminate eh.
  all: injection eh; intros; subst; exists zs; split; reflexivity.
Qed.

Section C.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_constraint_universes Σ).

(** ** (C1) the argument spine *)
Theorem lv_args_step n :
  @lv_reduce cf Σ declarations oracle P n ->
  @lv_terms cf Σ P (vcompare declarations universes oracle P n) ->
  @lv_args cf Σ declarations oracle P n ->
  @lv_args cf Σ declarations oracle P (S n).
Proof.
  intros reduce terms args.
  intros Γ Γv f g F zs1 zs2 T U ty cur xs ys ty' cur' ok fF mty agreed left right m1 m2 computed.
  destruct xs as [|x xs], ys as [|y ys].
  - destruct zs1 as [|a zs1]; [|inversion m1]. destruct zs2 as [|b zs2]; [|inversion m2].
    cbn in computed. injection computed as <- <-.
    split.
    + exact (sq (conv_retarget (wfΣ := wfΣ) agreed left)).
    + exists F. split; [exact mty|exact (sq fF)].
  - discriminate computed.
  - discriminate computed.
  - destruct zs1 as [|a zs1]; [inversion m1|]. destruct zs2 as [|b zs2]; [inversion m2|].
    cbn [map] in m1, m2.
    inversion m1 as [|? ? ? ? mx m1']; subst. inversion m2 as [|? ? ? ? my m2']; subst.
    simpl in computed.
    destruct (vreduce declarations universes oracle P n Γv true ty) as [ty0|] eqn:red; [|discriminate].
    destruct (L.view P ty0) as [h K] eqn:view0.
    destruct h; try discriminate. destruct K; [|discriminate].
    destruct (vcompare declarations universes oracle P n Γv dom
      (template_relevance_sort na.(binder_relevance)) x y) as [[]|] eqn:cmp; try discriminate.
    destruct (L.apply n P cod [x]) as [ty2|] eqn:apcod; [|discriminate].
    destruct (L.apply n P cur [x]) as [cur2|] eqn:apcur; [|discriminate].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) fF) as [s sortedF].
    destruct (reduce true Γ Γv F (tSort s) ty ty0 ok sortedF mty red) as [[H [mH converted]]].
    pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
    destruct (vprod_view wfΣ hInj translated P mH sortedH view0) as [sa [sb [A [B [-> [mA mB]]]]]].
    assert (new_left : typing Σ Γ f (tProd na sa sb A B)).
    { eapply type_Cumul; [exact fF|exact sortedH|exact converted]. }
    pose proof (new_right := (cumul_typing wfΣ _ Conv _ _ _
      (conv_retarget (wfΣ := wfΣ) agreed new_left)).2).
    change (typing Σ Γ (mkApps (mkApp a f) zs1) T) in left.
    change (typing Σ Γ (mkApps (mkApp b g) zs2) U) in right.
    destruct (template_mkApps_components_typed left) as [[F0 prefix_left] _].
    destruct (template_mkApps_components_typed right) as [[G0 prefix_right] _].
    pose proof (a_left := annotated_app_argument prefix_left).
    pose proof (b_right := annotated_app_argument prefix_right).
    pose proof (a_new := template_argument_retyping wfΣ hInj (annotated_app_head prefix_left) a_left new_left).
    pose proof (b_new := template_argument_retyping wfΣ hInj (annotated_app_head prefix_right) b_right new_right).
    pose proof (binder := (inversion_tProd (wfΣ := wfΣ) sortedH).1).
    pose proof (domain := conv_boundary_vass_typ binder).
    destruct (terms Γ Γv A sa (template_relevance_sort na.(binder_relevance)) a.(aa_arg) b.(aa_arg)
      dom x y ok domain (template_binder_relevance_sort binder) a_new b_new mA mx my cmp) as [arguments].
    destruct (template_application_heterogeneous_conversion wfΣ hInj
      (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) agreed atX))
      (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) arguments atX))
      _ _ prefix_left prefix_right) as [prefix_agreement].
    pose proof (prefix_type := template_application_retyping wfΣ hInj
      (annotated_app_head prefix_left) a_left new_left).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) prefix_type) as [sB sortedB].
    assert (typedB : typing Σ Γ (B {0 := a.(aa_arg)}) (tSort sB)) by exact sortedB.
    destruct (L.closure_inst_holds env n P Γ na sa A cod B a.(aa_arg) x (tSort sB) ty2
      mB mx a_new typedB apcod) as [[B' [mB' convB]]].
    pose proof (sortedB' := (cumul_typing wfΣ _ Conv _ _ _ convB).2).
    assert (prefix_B' : typing Σ Γ (mkApp a f) B').
    { eapply type_Cumul; [exact prefix_type|exact sortedB'|exact convB]. }
    exact (args Γ Γv (mkApp a f) (mkApp b g) B' zs1 zs2 T U ty2 cur2 xs ys ty' cur' ok prefix_B' mB'
      (conv_retarget (wfΣ := wfΣ) prefix_agreement prefix_B') left right m1' m2' computed).
Qed.

(** ** (C2) the frames *)
Lemma map_aa_arg_app (zs : list app_annot) l1 l2 :
  map aa_arg zs = l1 ++ l2 ->
  exists za zb, zs = za ++ zb /\ map aa_arg za = l1 /\ map aa_arg zb = l2.
Proof.
  induction l1 as [|t l1 ih] in zs |- *; cbn.
  - intro e. exists [], zs. now split.
  - destruct zs as [|z zs]; cbn; [discriminate|]. intros [= e rest].
    destruct (ih _ rest) as [za [zb [-> [ea eb]]]].
    exists (z :: za), zb. cbn. rw ea e. now split.
Qed.

Theorem lv_frames_step n :
  @lv_args cf Σ declarations oracle P n -> @lv_frames cf Σ declarations oracle P n ->
  @lv_frames cf Σ declarations oracle P (S n).
Proof.
  intros args frames Γ Γv f g F T U ty cur K1 K2 ok computed.
  destruct K1 as [|F1 K1], K2 as [|F2 K2].
  - exists [], []. split; [reflexivity|split; [reflexivity|]].
    intros zs1 zs2 fF mty agreed left right m1 m2.
    destruct zs1; [|inversion m1]. destruct zs2; [|inversion m2].
    exact (sq (conv_retarget (wfΣ := wfΣ) agreed left)).
  - destruct F2; discriminate computed.
  - destruct F1; discriminate computed.
  - destruct F1 as [xs| | |]; destruct F2 as [ys| | |]; try discriminate computed.
    simpl in computed.
    destruct (Nat.eqb #|xs| #|ys|); [|discriminate].
    destruct (vargs declarations universes oracle P n Γv ty cur xs ys) as [[[ty' cur']|]|] eqn:va;
      try discriminate.
    destruct (frames Γ Γv f g F T U ty' cur' K1 K2 ok computed) as [xs' [ys' [v1 [v2 _]]]].
    exists (xs ++ xs'), (ys ++ ys'). cbn [vfapps]. rw v1 v2.
    split; [reflexivity|split; [reflexivity|]].
    intros zs1 zs2 fF mty agreed left right m1 m2.
    destruct (Forall2_app_inv_l _ _ m1) as [l1 [l2 [m1a [m1b e1]]]].
    destruct (Forall2_app_inv_l _ _ m2) as [r1 [r2 [m2a [m2b e2]]]].
    destruct (map_aa_arg_app _ _ _ e1) as [za1 [zb1 [-> [<- <-]]]].
    destruct (map_aa_arg_app _ _ _ e2) as [za2 [zb2 [-> [<- <-]]]].
    rw mkApps_app in left. rw mkApps_app in right. rw !mkApps_app.
    destruct (template_mkApps_components_typed left) as [[T1 pl] _].
    destruct (template_mkApps_components_typed right) as [[U1 pr] _].
    destruct (args Γ Γv f g F za1 za2 T1 U1 ty cur xs ys ty' cur' ok fF mty agreed pl pr m1a m2a va)
      as [[conv1] [T' [mT' [tT']]]].
    destruct (frames Γ Γv (mkApps f za1) (mkApps g za2) T' T U ty' cur' K1 K2 ok computed)
      as [xs'' [ys'' [w1 [w2 H]]]].
    rw v1 in w1. injection w1 as <-. rw v2 in w2. injection w2 as <-.
    exact (H zb1 zb2 tT' mT' (conv_retarget (wfΣ := wfΣ) conv1 tT') left right m1b m2b).
Qed.

(** ** (C3) level and constant heads *)

(** The two spines of [vneutral]'s rigid-head cases, read off the frames;
    the arguments are held ([view_holds]: frame values decoding to typed
    terms). *)
Lemma spine_holds {Γ : context} {xs0 : list L.value}
  (good : forall w s B, In w xs0 -> L.decode P #|Γ| w = Some (trans s) -> typing Σ Γ s B ->
    L.holds P Γ w s) :
  forall zs xs, incl xs xs0 ->
  Forall2 (fun v t => L.decode P #|Γ| v = Some (trans t)) xs (map aa_arg zs) ->
  All (fun a => ∑ A, typing Σ Γ (aa_arg a) A) zs ->
  Forall2 (fun v t => L.holds P Γ v t) xs (map aa_arg zs).
Proof.
  intro zs. induction zs as [|z zs ih]; intros xs sub dec typed; cbn [map] in dec |- *.
  - inversion dec. constructor.
  - inversion dec as [|w ? xs' ? dw dec']; subst.
    inversion typed as [|? ? [B tz] typed']; subst.
    constructor.
    + exact (good w _ B (sub w (or_introl eq_refl)) dw tz).
    + apply ih; [|exact dec'|exact typed']. intros v iv. apply sub. now right.
Qed.

Lemma spine_of_view {Γ : context} {t T w h K xs h0}
  (simple : match h0 with tRel _ | tConst _ _ => True | _ => False end)
  (held : L.holds P Γ w t) (typed : typing Σ Γ t T) (viewed : L.view P w = (h, K))
  (nohead : head_values h = [])
  (head : L.decode_head P #|Γ| h = Some (trans h0)) (apps : vfapps K = Some xs) :
  exists zs, t = mkApps h0 zs /\ Forall2 (fun v t => L.holds P Γ v t) xs (map aa_arg zs).
Proof.
  destruct (L.view_means _ _ _ _ _ _ (holds_decode P held) viewed) as [x [head' frames]].
  rw head in head'. injection head' as <-.
  rw (decode_frames_fapps _ _ _ _ _ apps) in frames.
  destruct (L.decodes P #|Γ| xs) as [as1|] eqn:decoded; [|discriminate].
  injection frames as e.
  destruct (trans_mkApps_simple_inv h0 t as1 simple (eq_sym e)) as [zs [-> ea]].
  exists zs. split; [reflexivity|].
  destruct (L.view_holds env P Γ w _ _ _ held viewed) as [vals _].
  rw nohead (vfapps_values _ _ apps) in vals.
  apply (spine_holds vals); [intros v iv; exact iv| |exact (template_mkApps_components_typed typed).2].
  apply decodes_decode. rw decoded -ea. f_equal. now rw map_map.
Qed.

Theorem vneutral_level_sound n :
  @lv_frames cf Σ declarations oracle P n ->
  forall Γ Γv t u T U w1 w2 l K1 K2 ty,
  vctx_ok P Γv Γ -> typing Σ Γ t T -> typing Σ Γ u U ->
  L.holds P Γ w1 t -> L.holds P Γ w2 u ->
  L.view P w1 = (HLevel l, K1) -> L.view P w2 = (HLevel l, K2) ->
  level_type Γv l = Some ty ->
  vframes declarations universes oracle P n Γv ty (L.fresh P l) K1 K2 = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros frames Γ Γv t u T U w1 w2 l K1 K2 ty ok tT uU mt mu view1 view2 lt computed.
  destruct (L.view_means _ _ _ _ _ _ (holds_decode P mt) view1) as [x1 [head1 _]].
  cbn [L.decode_head] in head1.
  destruct (Nat.ltb l #|Γ|) eqn:bound; [|discriminate].
  assert (head : L.decode_head P #|Γ| (HLevel l) = Some (trans (tRel (#|Γ| - 1 - l)))).
  { cbn [L.decode_head trans]. now rw bound. }
  apply Nat.ltb_lt in bound.
  set (i := (#|Γ| - 1 - l)%nat) in *.
  destruct (nth_error Γ i) as [decl|] eqn:entry; [|apply nth_error_None in entry; lia].
  unfold level_type in lt. rw (proj1 (proj2 ok)) in lt. fold i in lt.
  pose proof (mty := proj2 (proj2 ok) _ _ _ lt entry).
  pose proof (fF := type_Rel Σ Γ i decl (typing_wf_local tT) entry).
  destruct (frames Γ Γv (tRel i) (tRel i) (lift0 (S i) decl.(decl_type)) T U ty (L.fresh P l) K1 K2
    ok computed) as [xs [ys [v1 [v2 H]]]].
  destruct (spine_of_view (h0 := tRel i) I mt tT view1 eq_refl head v1) as [zs1 [-> m1]].
  destruct (spine_of_view (h0 := tRel i) I mu uU view2 eq_refl head v2) as [zs2 [-> m2]].
  exact (H zs1 zs2 fF mty (cumul_Refl typing Σ Γ Conv (tRel i) _ fF) tT uU m1 m2).
Qed.

Theorem vneutral_const_sound n :
  @lv_frames cf Σ declarations oracle P n ->
  forall Γ Γv t u T U w1 w2 c u1 u2 K1 K2 cb ty cur,
  vctx_ok P Γv Γ -> typing Σ Γ t T -> typing Σ Γ u U ->
  L.holds P Γ w1 t -> L.holds P Γ w2 u ->
  L.view P w1 = (HConst c u1, K1) -> L.view P w2 = (HConst c u2, K2) ->
  template_instance_compare universes u1 u2 = Some true ->
  template_lookup declarations c = Some (Ast.Env.ConstantDecl cb) ->
  L.inject P #|Γv| [] (subst_instance u1 cb.(Ast.Env.cst_type)) = Some ty ->
  L.inject P #|Γv| [] (Ast.tConst c u1) = Some cur ->
  vframes declarations universes oracle P n Γv ty cur K1 K2 = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros frames Γ Γv t u T U w1 w2 c u1 u2 K1 K2 cb ty cur ok tT uU mt mu view1 view2
    inst lookup inj1 _ computed.
  destruct (frames Γ Γv t u T T U ty cur K1 K2 ok computed) as [xs [ys [v1 [v2 _]]]].
  destruct (spine_of_view (h0 := tConst c u1) I mt tT view1 eq_refl eq_refl v1) as [zs1 [-> m1]].
  destruct (spine_of_view (h0 := tConst c u2) I mu uU view2 eq_refl eq_refl v2) as [zs2 [-> m2]].
  destruct (template_mkApps_components_typed tT) as [[C1 hl] _].
  destruct (template_mkApps_components_typed uU) as [[C2 hr] _].
  destruct (inversion_tConst (wfΣ := wfΣ) hl) as [decl [wfΓ [declared cu1]]].
  destruct (const_node_data (sq wfΣ) declared (sq hr)) as [[_ cu2]].
  pose proof (instances := template_constraint_instance_accepts _ _ inst).
  rw (template_declared_constant wfΣ translated c decl declared) in lookup.
  injection lookup as <-. cbn [trans_constant_body Ast.Env.cst_type] in inj1.
  rw -trans_subst_instance (proj1 (proj2 ok)) in inj1.
  pose proof (fF := type_Const Σ Γ c u1 decl wfΓ declared cu1).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) fF) as [sc sortedc].
  assert (mty : L.holds P Γ ty (subst_instance u1 decl.(cst_type))).
  { assert (sortedc' : typing Σ Γ (subst0 [] (subst_instance u1 decl.(cst_type))) (tSort sc))
      by now rw subst_empty.
    pose proof (m := L.inject_holds env P Γ [] [] _ _ ty (proj1 ok) (Forall2_nil _) sortedc' inj1).
    now rw subst_empty in m. }
  pose proof (conv := cumul_Const typing Σ Γ Conv c decl u1 u2 wfΓ declared cu1 cu2 instances).
  destruct (frames Γ Γv (tConst c u1) (tConst c u2) (subst_instance u1 decl.(cst_type))
    T U ty cur K1 K2 ok computed) as [xs' [ys' [w1' [w2' H]]]].
  rw v1 in w1'. injection w1' as <-. rw v2 in w2'. injection w2' as <-.
  exact (H zs1 zs2 fF mty conv tT uU m1 m2).
Qed.

End C.
End ValueDriverSoundC.
