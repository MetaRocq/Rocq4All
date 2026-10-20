(* Distributed under the terms of the MIT license. *)
(** * WP-V4 (C): the argument spine, the frames, and the level and
    constant heads of the value-level driver

    The steps [lv_args (S n)] and [lv_frames (S n)] of the level facts of
    [ValueDriverSound] (Part 3), and the soundness of [vneutral]'s level
    and constant cases from [lv_frames n].  [lv_args_step] is the value-level
    copy of [TemplateConversionPositive.template_compare_argument_spine_accepts]:
    the head's type is exposed by [vreduce] (its origin from [lv_reduce]),
    read as a product by [vprod_view], and the codomain is instantiated by
    the closure clause G2b ([L.closure_inst_holds]).

    The frames: the frames' decode inside [trans t] passes through the
    erasures of typed subterms ([frames_inv]); two typed terms with the
    same erasure are convertible ([typed_erasure_heterogeneous_conversion]),
    so the PCUIC partial spine is moved to the inverted subterm.

    What the statement of [lv_frames] in the base lacks (the version
    proved here is [lv_frames_h], see there): the values of the frames are
    held, and the partial spines have a rigid erased head.  What the
    driver's projection frame lacks: a clause for [plug] on a frame list
    that is not a view's ([plug_proj_clause]). *)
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
  TemplateConversionInferenceSoundness TemplateConversionEnvironment TemplateConversionGlobalPositive
  TemplateConversionSyntactic TemplateConversionCoherence TemplateFixpointCompleteness
  PCUICSafeConversionComplete TemplateConversionProjection TemplateProjectionCompleteness.
From MetaRocq.SafeChecker Require TemplateAnnotationSearch.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverSoundC (L : VALUE_ENGINE).
Module Import D := ValueDriverSound L.

(** ** Syntactic facts *)

(** A rigid erased head: not an application, and not an inductive or a
    constructor (the only nodes [trans] turns into an application). *)
Definition rigid_head (g : Ast.term) : Prop :=
  match g with Ast.tApp _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _ => False | _ => True end.

(** An erased spine on a rigid head. *)
Definition rigid_spine (y : Ast.term) : Prop := exists g l, rigid_head g /\ y = Ast.mkApps g l.

Lemma rigid_spine_mkApps y as0 : rigid_spine y -> rigid_spine (Ast.mkApps y as0).
Proof. intros [g [l [r ->]]]. exists g, (l ++ as0). split; [exact r|]. now rw AstUtils.mkApps_app. Qed.

Lemma rigid_spine_head g : rigid_head g -> rigid_spine g.
Proof. intro r. exists g, []. now split. Qed.

Lemma rigid_spine_proj p y : rigid_spine (Ast.tProj p y).
Proof. exact (rigid_spine_head (Ast.tProj p y) I). Qed.

Lemma map_app_inv {A B} (f : A -> B) (zs : list A) l1 l2 :
  map f zs = l1 ++ l2 -> exists za zb, zs = za ++ zb /\ map f za = l1 /\ map f zb = l2.
Proof.
  induction l1 as [|t l1 ih] in zs |- *; cbn.
  - intro e. exists [], zs. now split.
  - destruct zs as [|z zs]; cbn; [discriminate|]. intros [= e rest].
    destruct (ih _ rest) as [za [zb [-> [ea eb]]]].
    exists (z :: za), zb. cbn. rw ea e. now split.
Qed.

(** A translated term whose erased spine starts at a rigid head is a
    PCUIC application spine of a head erasing to it. *)
Lemma rigid_inv g t as0 :
  rigid_head g -> trans t = Ast.mkApps g as0 ->
  ∑ h zs, (t = mkApps h zs) × ((trans h = g) × (map (fun a => trans a.(aa_arg)) zs = as0)).
Proof.
  intros r e.
  destruct (decompose_app t) as [hd zs] eqn:da.
  pose proof (notapp := decompose_app_notApp _ _ _ da).
  apply decompose_app_inv in da. subst t.
  rw trans_mkApps in e.
  assert (hh : ~~ Ast.isApp g) by (destruct g; try contradiction; reflexivity).
  pose proof (dh := f_equal AstUtils.decompose_app e).
  rw (AstUtils.decompose_app_mkApps _ _ hh) in dh.
  destruct hd; try discriminate notapp; cbn [trans] in dh.
  all: try (rw AstUtils.mkApps_app AstUtils.decompose_app_mkApps in dh; [reflexivity|];
    injection dh as eg _; subst g; cbn in r; contradiction).
  all: try (rw AstUtils.decompose_app_mkApps in dh; [reflexivity|];
    injection dh as eh ea; eexists _, zs; split; [reflexivity|split; [exact eh|exact ea]]).
  all: destruct prim as [tag model]; destruct model; cbn [trans trans_prim projT2] in dh.
  all: rw AstUtils.decompose_app_mkApps in dh; [reflexivity|].
  all: injection dh as eh ea; eexists _, zs; split; [reflexivity|split; [exact eh|exact ea]].
Qed.

(** The application frame inverted: a typed term erasing to a rigid spine
    applied to more arguments is a spine whose prefix erases to it. *)
Lemma app_inv y t as0 :
  rigid_spine y -> trans t = Ast.mkApps y as0 ->
  exists x zs, t = mkApps x zs /\ trans x = y /\ map (fun a => trans a.(aa_arg)) zs = as0.
Proof.
  intros [g [l [r ->]]] e. rw AstUtils.mkApps_app in e.
  destruct (rigid_inv g t (l ++ as0) r e) as [h [zs [-> [eh ea]]]].
  destruct (map_app_inv _ zs l as0 ea) as [za [zb [-> [ea1 ea2]]]].
  exists (mkApps h za), zb. split; [now rw mkApps_app|split; [|exact ea2]].
  rw trans_mkApps eh ea1. reflexivity.
Qed.

Ltac trans_shape_tac e :=
  first [ discriminate e
        | lazymatch type of e with
          | Ast.mkApps (Ast.tInd _ _) (map _ ?l) = _ => destruct l; discriminate e
          | Ast.mkApps (Ast.tConstruct _ _ _) (map _ ?l) = _ => destruct l; discriminate e
          | Ast.mkApps (trans ?f) [_] = _ => destruct (trans f); discriminate e
          | trans_prim _ ?p = _ => let m := fresh in destruct p as [? m]; destruct m; discriminate e
          end ].

(** The projection frame inverted. *)
Lemma proj_inv t p y :
  trans t = Ast.tProj p y -> ∑ u pars s c, (t = tProj p u pars s c) × (trans c = y).
Proof.
  intro e. destruct t; cbn [trans] in e.
  all: try (injection e as -> <-; eexists _, _, _, _; split; reflexivity).
  all: exfalso; trans_shape_tac e.
Qed.

Lemma const_inv t c u : trans t = Ast.tConst c u -> t = tConst c u.
Proof.
  intro e. destruct t; cbn [trans] in e.
  all: try (injection e as -> ->; reflexivity).
  all: exfalso; trans_shape_tac e.
Qed.

(** The frames [vframes] compares: application and projection frames. *)
Definition apfr (F : vframe L.value) : Prop :=
  match F with FApp _ | FProj _ => True | _ => False end.

Lemma vframes_shape declarations universes oracle P m : forall Γv ty cur K1 K2,
  vframes declarations universes oracle P m Γv ty cur K1 K2 = Some true ->
  Forall apfr K1 /\ Forall apfr K2.
Proof.
  induction m as [|m ih]; intros Γv ty cur K1 K2 computed; [discriminate|].
  simpl in computed.
  destruct K1 as [|F1 K1], K2 as [|F2 K2].
  - split; constructor.
  - destruct F2; discriminate.
  - destruct F1; discriminate.
  - destruct F1 as [xs| |p|], F2 as [ys| |q|]; try discriminate computed.
    + destruct (Nat.eqb _ _); [|discriminate].
      destruct (vargs _ _ _ _ m Γv ty cur xs ys) as [[[ty' cur']|]|]; try discriminate.
      destruct (ih _ _ _ _ _ computed). split; constructor; trivial; exact I.
    + destruct (eqb p q); [|discriminate].
      destruct (vreduce _ _ _ _ m Γv true ty) as [ty0|]; [|discriminate].
      destruct (L.view P ty0) as [[] K]; try discriminate.
      destruct (vsplit_args (vnorm K)); [|discriminate].
      destruct (template_inductive _ _) as [[md id]|]; [|discriminate].
      destruct (nth_error _ _); [|discriminate].
      destruct (L.inject _ _ _ _); [|discriminate].
      destruct (L.plug _ _ _ _); [|discriminate].
      destruct (ih _ _ _ _ _ computed). split; constructor; trivial; exact I.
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

(** [vnorm] keeps the frames' values. *)
Lemma frame_values_vnorm (K : list (vframe L.value)) :
  concat (map (@frame_values L.value) (vnorm K)) = concat (map (@frame_values L.value) K).
Proof.
  induction K as [|F K ih]; [reflexivity|].
  destruct F as [xs| | |].
  2,3,4: cbn [vnorm map concat]; now rw ih.
  cbn [vnorm]. destruct (vnorm K) as [|[ys| | |] K'] eqn:nk.
  all: cbn [map concat frame_values] in *; rw -ih; cbn [map concat frame_values]; try reflexivity.
  now rw app_assoc.
Qed.

Lemma vsplit_decode P d K args x :
  vsplit_args K = Some args ->
  L.decode_frames P d K x = option_map (Ast.mkApps x) (L.decodes P d args).
Proof.
  destruct K as [|[a| | |] [|? ?]]; cbn; try discriminate.
  - intros [= <-]. reflexivity.
  - intros [= <-]. destruct (L.decodes P d a); reflexivity.
Qed.

Lemma vsplit_values (K : list (vframe L.value)) args :
  vsplit_args K = Some args -> incl args (concat (map (@frame_values L.value) K)).
Proof.
  destruct K as [|[a| | |] [|? ?]]; cbn; try discriminate.
  - intros [= <-]. intros v iv. exact iv.
  - intros [= <-]. intros v iv. now rw app_nil_r.
Qed.

Section C.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := Σ))
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation universes := (template_constraint_universes Σ).

(** Two typed terms with the same erasure are convertible. *)
Lemma erasure_conv {Γ a b A B} (ta : typing Σ Γ a A) (tb : typing Σ Γ b B) (e : trans a = trans b) :
  ∥ cumulSpec0 typing Σ Γ Conv a b A ∥.
Proof. exact (typed_erasure_heterogeneous_conversion wfΣ hInj hNorm hComparison guards compatible ta tb e). Qed.

(** The frame-decode inversion: on application and projection frames, the
    decode of a typed term passes through the erasure of a typed term. *)
Lemma frames_inv {Γ} K : Forall apfr K -> forall y t T, rigid_spine y ->
  L.decode_frames P #|Γ| K y = Some (trans t) -> typing Σ Γ t T ->
  exists t0 T0, trans t0 = y /\ ∥ typing Σ Γ t0 T0 ∥.
Proof.
  induction K as [|F K ih]; intros shape y t T r decoded typed.
  - injection decoded as ->. exists t, T. split; [reflexivity|exact (sq typed)].
  - inversion shape as [|? ? apF shape']; subst.
    cbn [L.decode_frames] in decoded.
    destruct F as [args| |p|]; try (cbn in apF; contradiction).
    + cbn [L.decode_frame] in decoded.
      destruct (L.decodes P #|Γ| args) as [as0|] eqn:da; [|discriminate]. cbn [option_map] in decoded.
      destruct (ih shape' _ _ _ (rigid_spine_mkApps _ as0 r) decoded typed) as [t0' [T0' [e0 [typed0]]]].
      destruct (app_inv y t0' as0 r e0) as [x [zs [-> [ex _]]]].
      destruct (template_mkApps_components_typed typed0) as [[X tx] _].
      exists x, X. split; [exact ex|exact (sq tx)].
    + cbn [L.decode_frame] in decoded.
      destruct (ih shape' _ _ _ (rigid_spine_proj p y) decoded typed) as [t0' [T0' [e0 [typed0]]]].
      destruct (proj_inv _ _ _ e0) as [u [pars [s [c [-> ec]]]]].
      destruct (inversion_tProj (wfΣ := wfΣ) typed0) as [md [id [cd [pd [_ [_ [tc _]]]]]]].
      eexists c, _. split; [exact ec|exact (sq tc)].
Qed.

(** Values decoding to typed terms, among values known to be held so. *)
Lemma terms_holds {Γ : context} {xs0 : list L.value}
  (good : forall w s B, In w xs0 -> L.decode P #|Γ| w = Some (trans s) -> typing Σ Γ s B ->
    L.holds P Γ w s) :
  forall ts xs, incl xs xs0 ->
  Forall2 (fun v t => L.decode P #|Γ| v = Some (trans t)) xs ts ->
  All (fun a => ∑ A, typing Σ Γ a A) ts ->
  Forall2 (fun v t => L.holds P Γ v t) xs ts.
Proof.
  intro ts. induction ts as [|z ts ih]; intros xs sub dec typed.
  - inversion dec. constructor.
  - inversion dec as [|w ? xs' ? dw dec']; subst.
    inversion typed as [|? ? [B tz] typed']; subst.
    constructor.
    + exact (good w _ B (sub w (or_introl eq_refl)) dw tz).
    + apply ih; [|exact dec'|exact typed']. intros v iv. apply sub. now right.
Qed.

(** ** (C1) the argument spine *)
Theorem lv_args_step n :
  @lv_reduce cf Σ declarations oracle P n ->
  @lv_terms cf Σ P (vcompare declarations universes oracle P n) ->
  @lv_args cf Σ declarations oracle P n ->
  @lv_args cf Σ declarations oracle P (S n).
Proof.
  intros reduce terms args.
  intros Γ Γv f g F zs1 zs2 T U ty cur xs ys ty' cur' ok fF mty agreed left right m1 m2 computed
    c heldc fc.
  destruct xs as [|x xs], ys as [|y ys].
  - destruct zs1 as [|a zs1]; [|inversion m1]. destruct zs2 as [|b zs2]; [|inversion m2].
    cbn in computed. injection computed as <- <-.
    split.
    + exact (sq (conv_retarget (wfΣ := wfΣ) agreed left)).
    + exists F, c. split; [exact mty|split; [exact (sq fF)|split; [exact heldc|exact (sq fc)]]].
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
    (* the current value at the argument: [c] applied with the left annotation *)
    pose proof (cF := (cumul_typing wfΣ _ Conv _ _ _ fc).2).
    assert (cH : typing Σ Γ c (tProd na sa sb A B)).
    { eapply type_Cumul; [exact cF|exact sortedH|exact converted]. }
    pose proof (fhead := annotated_app_head prefix_left).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) fhead) as [sP sortedP].
    pose proof (prods := cumul_Sym _ _ _ Conv _ _ _ (ComputationalSoundness.chain_comparison_at_sort wfΣ
      (typing_unique wfΣ Γ f _ _ fhead new_left) sortedP)).
    assert (cA : typing Σ Γ c (tProd (aa_name a) (aa_sdom a) (aa_scod a) (aa_dom a) (aa_cod a))).
    { eapply type_Cumul; [exact cH|exact sortedP|exact prods]. }
    pose proof (capp := template_application_retyping wfΣ hInj cA a_left cA).
    destruct (L.apply_holds env n P Γ c [a] _ cur [x] cur2 capp heldc
      ltac:(constructor; [exact mx|constructor]) apcur) as [[c2 [mc2 convc2]]].
    destruct (template_application_heterogeneous_conversion wfΣ hInj
      (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) fc atX))
      (fun X Y atX atY => sq (cumul_Refl typing Σ Γ Conv _ _ atX))
      _ _ prefix_left capp) as [fc_app].
    pose proof (fc1 := conv_retarget (wfΣ := wfΣ) fc_app prefix_B').
    pose proof (cB' := (cumul_typing wfΣ _ Conv _ _ _ fc1).2).
    pose proof (fc2 := value_trans_chain wfΣ fc1 (conv_retarget (wfΣ := wfΣ) convc2 cB')).
    exact (args Γ Γv (mkApp a f) (mkApp b g) B' zs1 zs2 T U ty2 cur2 xs ys ty' cur' ok prefix_B' mB'
      (conv_retarget (wfΣ := wfΣ) prefix_agreement prefix_B') left right m1' m2' computed c2 mc2 fc2).
Qed.

(** ** (C2) the frames *)

(** The values of the frames decoding to typed terms are held (what a
    view's frames satisfy, [view_holds]). *)
Definition frames_held (Γ : context) (K : list (vframe L.value)) : Prop :=
  forall w s B, In w (concat (map (@frame_values L.value) K)) ->
    L.decode P #|Γ| w = Some (trans s) -> typing Σ Γ s B -> L.holds P Γ w s.

(** [lv_frames] with the two missing premises: the frames' values are held
    (needed by [lv_args]/[lv_terms] for the arguments), and the partial
    spines have a rigid erased head (needed to invert the application
    frames: a saturated inductive erases to an application). *)
Definition lv_frames_h (fuel : nat) : Prop :=
  forall Γ Γv ty cur K1 K2 x1 x2 F c t u T U, vctx_ok P Γv Γ ->
  frames_held Γ K1 -> frames_held Γ K2 ->
  rigid_spine (trans x1) -> rigid_spine (trans x2) ->
  vframes declarations universes oracle P fuel Γv ty cur K1 K2 = Some true ->
  typing Σ Γ x1 F -> L.holds P Γ ty F -> cumulSpec0 typing Σ Γ Conv x1 x2 F ->
  L.holds P Γ cur c -> cumulSpec0 typing Σ Γ Conv x1 c F ->
  L.decode_frames P #|Γ| K1 (trans x1) = Some (trans t) ->
  L.decode_frames P #|Γ| K2 (trans x2) = Some (trans u) ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** [plug] of ONE projection frame on a held value: [plug_holds] speaks
    only of the frames of a view, the driver plugs [[FProj p]] on the
    current value. *)
Definition plug_proj_clause : Prop :=
  forall n Γ v c p u pars s A v', L.holds P Γ v c -> typing Σ Γ (tProj p u pars s c) A ->
  L.plug n P [FProj p] v = Some v' -> ∥ @L.origin cf Σ P Γ (tProj p u pars s c) A v' ∥.

(** The left (or right) prefix of an application frame. *)
Lemma spine_prefix {Γ K x as0 t T} (shape : Forall apfr K) (r : rigid_spine (trans x))
  (dec : L.decode_frames P #|Γ| K (Ast.mkApps (trans x) as0) = Some (trans t)) (typed : typing Σ Γ t T) :
  exists x' zs T', trans x' = trans x /\ map (fun a => trans a.(aa_arg)) zs = as0 /\
    ∥ typing Σ Γ (mkApps x' zs) T' ∥.
Proof.
  destruct (frames_inv K shape _ _ _ (rigid_spine_mkApps _ as0 r) dec typed) as [y [Y [ey [ty]]]].
  destruct (app_inv _ _ _ r ey) as [x' [zs [-> [ex ea]]]].
  exists x', zs, Y. split; [exact ex|split; [exact ea|exact (sq ty)]].
Qed.

Theorem lv_frames_step n :
  plug_proj_clause ->
  @lv_reduce cf Σ declarations oracle P n ->
  @lv_args cf Σ declarations oracle P n ->
  lv_frames_h n -> lv_frames_h (S n).
Proof.
  intros plugs reduce args frames Γ Γv ty cur K1 K2 x1 x2 F c t u T U ok held1 held2 r1 r2 computed
    x1F mty agreed heldc x1c dec1 dec2 tT uU.
  pose proof (x2F := (cumul_typing wfΣ _ Conv _ _ _ agreed).2).
  destruct K1 as [|F1 K1], K2 as [|F2 K2].
  - cbn [L.decode_frames] in dec1, dec2. injection dec1 as e1. injection dec2 as e2.
    destruct (erasure_conv tT x1F (eq_sym e1)) as [tx1].
    destruct (erasure_conv uU x2F (eq_sym e2)) as [ux2].
    exact (sq (conv_chain wfΣ tx1 ux2 agreed)).
  - simpl in computed. destruct F2; discriminate.
  - simpl in computed. destruct F1; discriminate.
  - destruct F1 as [xs| |p|], F2 as [ys| |q|]; try (simpl in computed; discriminate computed).
    + (* application frames *)
      simpl in computed.
      destruct (Nat.eqb #|xs| #|ys|); [|discriminate].
      destruct (vargs declarations universes oracle P n Γv ty cur xs ys) as [[[ty' cur']|]|] eqn:va;
        try discriminate.
      destruct (vframes_shape _ _ _ _ _ _ _ _ _ _ computed) as [shape1 shape2].
      cbn [L.decode_frames L.decode_frame] in dec1, dec2.
      destruct (L.decodes P #|Γ| xs) as [as1|] eqn:da1; [|discriminate]. cbn [option_map] in dec1.
      destruct (L.decodes P #|Γ| ys) as [bs1|] eqn:db1; [|discriminate]. cbn [option_map] in dec2.
      destruct (spine_prefix shape1 r1 dec1 tT) as [x1' [zs1 [T1 [ex1 [ea1 [ty1]]]]]].
      destruct (spine_prefix shape2 r2 dec2 uU) as [x2' [zs2 [U1 [ex2 [ea2 [ty2]]]]]].
      destruct (template_mkApps_components_typed ty1) as [[X1 x1'X] targs1].
      destruct (template_mkApps_components_typed ty2) as [[X2 x2'X] targs2].
      destruct (erasure_conv x1F x1'X (eq_sym ex1)) as [x1x1'].
      pose proof (x1'F := (cumul_typing wfΣ _ Conv _ _ _ x1x1').2).
      destruct (erasure_conv x2F x2'X (eq_sym ex2)) as [x2x2'].
      pose proof (x1'x1 := cumul_Sym _ _ _ Conv _ _ _ x1x1').
      pose proof (agreed' := value_trans_chain wfΣ x1'x1 (value_trans_chain wfΣ agreed x2x2')).
      pose proof (x1'c := value_trans_chain wfΣ x1'x1 x1c).
      assert (m1 : Forall2 (fun v t => L.holds P Γ v t) xs (map aa_arg zs1)).
      { apply (terms_holds (xs0 := xs)); [| intros v iv; exact iv | |exact (All_map targs1)].
        - intros w s B iw. exact (held1 w s B (in_or_app _ _ _ (or_introl iw))).
        - apply decodes_decode. rw da1 -ea1. f_equal. now rw map_map. }
      assert (m2 : Forall2 (fun v t => L.holds P Γ v t) ys (map aa_arg zs2)).
      { apply (terms_holds (xs0 := ys)); [| intros v iv; exact iv | |exact (All_map targs2)].
        - intros w s B iw. exact (held2 w s B (in_or_app _ _ _ (or_introl iw))).
        - apply decodes_decode. rw db1 -ea2. f_equal. now rw map_map. }
      destruct (args Γ Γv x1' x2' F zs1 zs2 T1 U1 ty cur xs ys ty' cur' ok x1'F mty agreed' ty1 ty2
        m1 m2 va c heldc x1'c) as [[spine] [T' [c' [mT' [[tT'] [heldc' [x1'c']]]]]]].
      refine (frames Γ Γv ty' cur' K1 K2 (mkApps x1' zs1) (mkApps x2' zs2) T' c' t u T U ok _ _ _ _
        computed tT' mT' (conv_retarget (wfΣ := wfΣ) spine tT') heldc' x1'c' _ _ tT uU).
      * intros w s B iw. exact (held1 w s B (in_or_app _ _ _ (or_intror iw))).
      * intros w s B iw. exact (held2 w s B (in_or_app _ _ _ (or_intror iw))).
      * rw trans_mkApps ex1 ea1. exact (rigid_spine_mkApps _ _ r1).
      * rw trans_mkApps ex2 ea2. exact (rigid_spine_mkApps _ _ r2).
      * rw trans_mkApps ex1 ea1. exact dec1.
      * rw trans_mkApps ex2 ea2. exact dec2.
    + (* projection frames *)
      simpl in computed.
      destruct (eqb p q) eqn:pq; [|discriminate]. apply ReflectEq.eqb_eq in pq. subst q.
      destruct (vreduce declarations universes oracle P n Γv true ty) as [ty0|] eqn:red; [|discriminate].
      destruct (L.view P ty0) as [h K] eqn:view0.
      destruct h as [| | | ind ui | | | | | |]; try discriminate.
      destruct (vsplit_args (vnorm K)) as [pars0|] eqn:split0; [|discriminate].
      destruct (template_inductive declarations ind) as [[md id]|] eqn:tind; [|discriminate].
      destruct (nth_error id.(Ast.Env.ind_projs) p.(proj_arg)) as [pdT|] eqn:tproj; [|discriminate].
      destruct (L.inject P #|Γv| (cur :: List.rev (firstn p.(proj_npars) pars0))
        (subst_instance ui pdT.(Ast.Env.proj_type))) as [pty|] eqn:inj; [|discriminate].
      destruct (L.plug n P [FProj p] cur) as [cur'|] eqn:pl; [|discriminate].
      destruct (vframes_shape _ _ _ _ _ _ _ _ _ _ computed) as [shape1 shape2].
      (* the type, exposed as an inductive *)
      destruct (annotated_typing_boundary (wfΣ := wfΣ) x1F) as [sF sortedF].
      destruct (reduce true Γ Γv F (tSort sF) ty ty0 ok sortedF mty red) as [[H [mH FH]]].
      pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ FH).2).
      destruct (L.view_means _ _ _ _ _ _ (holds_decode P mH) view0) as [hx [headx framesx]].
      cbn [L.decode_head] in headx. injection headx as <-.
      rw -(decode_frames_vnorm P #|Γ| K) (vsplit_decode _ _ _ _ _ split0) in framesx.
      destruct (L.decodes P #|Γ| pars0) as [ps|] eqn:dps; [|discriminate]. injection framesx as eH.
      destruct (template_trans_inductive_inv wfΣ hInj sortedH
        (eq_trans (f_equal AstUtils.decompose_app (eq_sym eH)) (AstUtils.decompose_app_mkApps (Ast.tInd ind ui) ps eq_refl)))
        as [argsH [-> eargs]].
      destruct (L.view_holds env P Γ ty0 _ _ _ mH view0) as [valsH _].
      assert (m_pars : Forall2 (fun v t => L.holds P Γ v t) pars0 argsH).
      { destruct (inversion_tInd (wfΣ := wfΣ) sortedH) as [mdH [idH [_ [_ [_ walk0]]]]].
        apply (terms_holds (xs0 := pars0)); [| intros v iv; exact iv | |exact (template_context_arguments_typed walk0)].
        - intros w s B iw dw tw. apply (valsH w s B); [|exact dw|exact tw].
          cbn [head_values app]. rw -frame_values_vnorm. exact (vsplit_values _ _ split0 _ iw).
        - apply decodes_decode. now rw dps eargs. }
      (* the projection inverted on the left *)
      cbn [L.decode_frames L.decode_frame] in dec1, dec2.
      destruct (frames_inv K1 shape1 _ _ _ (rigid_spine_proj p _) dec1 tT) as [t1 [T1 [et1 [tt1]]]].
      destruct (proj_inv _ _ _ et1) as [u1 [pars1 [s1 [c1 [-> ec1]]]]].
      destruct (inversion_tProj (wfΣ := wfΣ) tt1) as [md1 [id1 [cd1 [pd1 [declared [_ [c1I _]]]]]]].
      destruct (erasure_conv x1F c1I (eq_sym ec1)) as [x1c1].
      pose proof (c1F := (cumul_typing wfΣ _ Conv _ _ _ x1c1).2).
      assert (c1H : typing Σ Γ c1 (tInd ind ui argsH)).
      { eapply type_Cumul; [exact c1F|exact sortedH|exact FH]. }
      destruct (annotated_typing_boundary (wfΣ := wfΣ) c1I) as [sI sortedI].
      pose proof (same_ind := property1_ind_same hInj Γ _ _ _ _ _ _ _ _ _ sortedI sortedH
        (ComputationalSoundness.chain_comparison_at_sort wfΣ (typing_unique wfΣ Γ c1 _ _ c1I c1H) sortedI)).
      subst ind.
      destruct (template_projection_retyping wfΣ hInj tt1 declared c1H) as [count _].
      pose proof (walkH := TemplateAnnotationSearch.typed_inductive_arguments wfΣ
        (proj1 (proj1 declared)) sortedH).
      rw (projection_parameter_telescope wfΣ declared ui) in walkH.
      (* the projection's type at the current value *)
      pose proof (cF := (cumul_typing wfΣ _ Conv _ _ _ x1c).2).
      assert (cH : typing Σ Γ c (tInd p.(proj_ind) ui argsH)).
      { eapply type_Cumul; [exact cF|exact sortedH|exact FH]. }
      pose proof (pj := declared_projection_typing (wfΣ := wfΣ) declared cH count walkH).
      destruct (annotated_typing_boundary (wfΣ := wfΣ) pj) as [sp Tp_sorted].
      destruct (template_declared_inductive wfΣ translated (proj1 (proj1 declared)))
        as [rmd [rid [[block body] lookup]]].
      rw lookup in tind. injection tind as <- <-.
      rw (template_translated_projections _ _ _ _ _ _ body) nth_error_map
        (proj1 (proj2 declared)) in tproj.
      cbn [option_map] in tproj. injection tproj as <-. cbn [trans_projection_body Ast.Env.proj_type] in inj.
      rw -(proj2 (proj2 declared)) -count -(Forall2_length m_pars) firstn_all in inj.
      rw -trans_subst_instance (proj1 (proj2 ok)) in inj.
      pose proof (mpty := L.inject_holds env P Γ _ (c :: List.rev argsH) _ (tSort sp) pty (proj1 ok)
        ltac:(constructor; [exact heldc|exact (Forall2_rev _ _ _ _ _ m_pars)]) Tp_sorted inj).
      (* the current value after the projection *)
      destruct (plugs n Γ cur c p ui argsH _ _ cur' heldc pj pl) as [[c' [mc' cc']]].
      (* the new partial spines *)
      assert (x1H : typing Σ Γ x1 (tInd p.(proj_ind) ui argsH)).
      { eapply type_Cumul; [exact x1F|exact sortedH|exact FH]. }
      assert (x2H : typing Σ Γ x2 (tInd p.(proj_ind) ui argsH)).
      { eapply type_Cumul; [exact x2F|exact sortedH|exact FH]. }
      pose proof (x1n := declared_projection_typing (wfΣ := wfΣ) declared x1H count walkH).
      pose proof (x2n := declared_projection_typing (wfΣ := wfΣ) declared x2H count walkH).
      destruct (template_projection_heterogeneous_conversion wfΣ hInj
        (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) (cumul_Sym _ _ _ Conv _ _ _ x1c) atX))
        _ _ pj x1n) as [pjx1].
      pose proof (x1nT := (cumul_typing wfΣ _ Conv _ _ _ pjx1).2).
      destruct (template_projection_heterogeneous_conversion wfΣ hInj
        (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) agreed atX))
        _ _ x1nT x2n) as [x1x2n].
      pose proof (x1c' := value_trans_chain wfΣ (cumul_Sym _ _ _ Conv _ _ _ pjx1) cc').
      exact (frames Γ Γv pty cur' K1 K2 (tProj p ui argsH (subst_instance_sort ui (proj_sort pd1)) x1)
        (tProj p ui argsH (subst_instance_sort ui (proj_sort pd1)) x2)
        (subst0 (c :: List.rev argsH) (proj_type pd1)@[ui]) c' t u T U ok held1 held2
        (rigid_spine_proj p _) (rigid_spine_proj p _) computed x1nT mpty x1x2n mc' x1c' dec1 dec2 tT uU).
Qed.

(** ** (C3) level and constant heads *)

Theorem vneutral_level_sound n :
  lv_frames_h n ->
  forall Γ Γv t u T U w1 w2 l K1 K2 ty,
  vctx_ok P Γv Γ -> typing Σ Γ t T -> typing Σ Γ u U ->
  L.holds P Γ w1 t -> L.holds P Γ w2 u ->
  L.view P w1 = (HLevel l, K1) -> L.view P w2 = (HLevel l, K2) ->
  level_type Γv l = Some ty ->
  L.holds P Γ (L.fresh P l) (tRel (#|Γ| - 1 - l)) ->
  vframes declarations universes oracle P n Γv ty (L.fresh P l) (vnorm K1) (vnorm K2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros frames Γ Γv t u T U w1 w2 l K1 K2 ty ok tT uU mt mu view1 view2 lt held_level computed.
  destruct (L.view_means _ _ _ _ _ _ (holds_decode P mt) view1) as [x1 [head1 dec1]].
  destruct (L.view_means _ _ _ _ _ _ (holds_decode P mu) view2) as [x2 [head2 dec2]].
  cbn [L.decode_head] in head1, head2.
  destruct (Nat.ltb l #|Γ|) eqn:bound; [|discriminate].
  apply Nat.ltb_lt in bound.
  injection head1 as <-. injection head2 as <-.
  set (i := (#|Γ| - 1 - l)%nat) in *.
  destruct (nth_error Γ i) as [decl|] eqn:entry; [|apply nth_error_None in entry; lia].
  unfold level_type in lt. rw (proj1 (proj2 ok)) in lt. fold i in lt.
  pose proof (mty := proj2 (proj2 ok) _ _ _ lt entry).
  pose proof (fF := type_Rel Σ Γ i decl (typing_wf_local tT) entry).
  destruct (L.view_holds env P Γ w1 _ _ _ mt view1) as [vals1 _].
  destruct (L.view_holds env P Γ w2 _ _ _ mu view2) as [vals2 _].
  refine (frames Γ Γv ty (L.fresh P l) (vnorm K1) (vnorm K2) (tRel i) (tRel i) _ (tRel i) t u T U ok
    _ _ (rigid_spine_head (Ast.tRel i) I) (rigid_spine_head (Ast.tRel i) I) computed fF mty
    (cumul_Refl typing Σ Γ Conv (tRel i) _ fF) held_level (cumul_Refl typing Σ Γ Conv (tRel i) _ fF)
    _ _ tT uU).
  - intros w s B iw dw tw. apply (vals1 w s B); [|exact dw|exact tw].
    cbn [head_values app]. rw -frame_values_vnorm. exact iw.
  - intros w s B iw dw tw. apply (vals2 w s B); [|exact dw|exact tw].
    cbn [head_values app]. rw -frame_values_vnorm. exact iw.
  - rw decode_frames_vnorm. exact dec1.
  - rw decode_frames_vnorm. exact dec2.
Qed.

Theorem vneutral_const_sound n :
  lv_frames_h n ->
  forall Γ Γv t u T U w1 w2 c u1 u2 K1 K2 cb ty cur,
  vctx_ok P Γv Γ -> typing Σ Γ t T -> typing Σ Γ u U ->
  L.holds P Γ w1 t -> L.holds P Γ w2 u ->
  L.view P w1 = (HConst c u1, K1) -> L.view P w2 = (HConst c u2, K2) ->
  template_instance_compare universes u1 u2 = Some true ->
  template_lookup declarations c = Some (Ast.Env.ConstantDecl cb) ->
  L.inject P #|Γv| [] (subst_instance u1 cb.(Ast.Env.cst_type)) = Some ty ->
  L.inject P #|Γv| [] (Ast.tConst c u1) = Some cur ->
  vframes declarations universes oracle P n Γv ty cur (vnorm K1) (vnorm K2) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
  intros frames Γ Γv t u T U w1 w2 c u1 u2 K1 K2 cb ty cur ok tT uU mt mu view1 view2
    inst lookup inj1 inj2 computed.
  destruct (L.view_means _ _ _ _ _ _ (holds_decode P mt) view1) as [x1 [head1 dec1]].
  destruct (L.view_means _ _ _ _ _ _ (holds_decode P mu) view2) as [x2 [head2 dec2]].
  cbn [L.decode_head] in head1, head2. injection head1 as <-. injection head2 as <-.
  rw -decode_frames_vnorm in dec1. rw -decode_frames_vnorm in dec2.
  destruct (vframes_shape _ _ _ _ _ _ _ _ _ _ computed) as [shape1 shape2].
  destruct (frames_inv _ shape1 _ _ _ (rigid_spine_head (Ast.tConst c u1) I) dec1 tT) as [h1 [H1 [eh1 [th1]]]].
  destruct (frames_inv _ shape2 _ _ _ (rigid_spine_head (Ast.tConst c u2) I) dec2 uU) as [h2 [H2 [eh2 [th2]]]].
  rw (const_inv _ _ _ eh1) in th1. rw (const_inv _ _ _ eh2) in th2.
  destruct (inversion_tConst (wfΣ := wfΣ) th1) as [decl [wfΓ [declared cu1]]].
  destruct (const_node_data (sq wfΣ) declared (sq th2)) as [[_ cu2]].
  pose proof (instances := template_constraint_instance_accepts _ _ inst).
  rw (template_declared_constant wfΣ translated c decl declared) in lookup.
  injection lookup as <-. cbn [trans_constant_body Ast.Env.cst_type] in inj1.
  rw -trans_subst_instance (proj1 (proj2 ok)) in inj1.
  rw (proj1 (proj2 ok)) in inj2.
  pose proof (fF := type_Const Σ Γ c u1 decl wfΓ declared cu1).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) fF) as [sc sortedc].
  assert (mty : L.holds P Γ ty (subst_instance u1 decl.(cst_type))).
  { assert (sortedc' : typing Σ Γ (subst0 [] (subst_instance u1 decl.(cst_type))) (tSort sc))
      by now rw subst_empty.
    pose proof (m := L.inject_holds env P Γ [] [] _ _ ty (proj1 ok) (Forall2_nil _) sortedc' inj1).
    now rw subst_empty in m. }
  assert (mcur : L.holds P Γ cur (tConst c u1)).
  { assert (fF' : typing Σ Γ (subst0 [] (tConst c u1)) (subst_instance u1 decl.(cst_type)))
      by now rw subst_empty.
    change (Ast.tConst c u1) with (trans (tConst c u1)) in inj2.
    pose proof (m := L.inject_holds env P Γ [] [] _ _ cur (proj1 ok) (Forall2_nil _) fF' inj2).
    now rw subst_empty in m. }
  pose proof (conv := cumul_Const typing Σ Γ Conv c decl u1 u2 wfΓ declared cu1 cu2 instances).
  destruct (L.view_holds env P Γ w1 _ _ _ mt view1) as [vals1 _].
  destruct (L.view_holds env P Γ w2 _ _ _ mu view2) as [vals2 _].
  refine (frames Γ Γv ty cur (vnorm K1) (vnorm K2) (tConst c u1) (tConst c u2) _ (tConst c u1) t u T U ok
    _ _ (rigid_spine_head (Ast.tConst c u1) I) (rigid_spine_head (Ast.tConst c u2) I) computed fF mty conv mcur
    (cumul_Refl typing Σ Γ Conv (tConst c u1) _ fF) dec1 dec2 tT uU).
  - intros w s B iw dw tw. apply (vals1 w s B); [|exact dw|exact tw].
    cbn [head_values app]. rw -frame_values_vnorm. exact iw.
  - intros w s B iw dw tw. apply (vals2 w s B); [|exact dw|exact tw].
    cbn [head_values app]. rw -frame_values_vnorm. exact iw.
Qed.

End C.
End ValueDriverSoundC.
