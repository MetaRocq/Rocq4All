(* Distributed under the terms of the MIT license. *)
(** * LazyEngineTyped.v — the typing side of the lazy engine's proofs (WP-D4)

    (1) [reds_origin]: a [red1t] sequence from the erasure of a typed term
        ends at the erasure of a typed, convertible annotated term (the
        glue of the C3 review: [red1t_origin] step by step, [cumul_Trans]).
        Its one remaining user is [ValueOrigin.canon_ired] (the M2
        functor's [reduce_origin_proof] was deleted in W3a-0); the
        non-block twin is [NormalizationNb.reds_origin_cnb].
    (2) [pfrag]: the fragment of erased terms the reflection and the
        readback read ([rfrag] and no empty cofixpoint), true of the
        erasure of every typed term ([pfrag_trans]).
    (3) The visited positions ([tpos], the Template mirror of D3's
        [inpos]) and their typed origins.
    (4) Canonical forms: a typed term in [whnf_t] at an inductive type.
    (5) The obligations of [trbw_whnf_t] ([Hatoms], [Hprod], [Hcase],
        [Hneu]) on the strict translation of the erasure of a typed term. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICAnnotatedTypingUnique.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCertificate PCUICComputationalNormalSound PCUICNormalValueInjectivity
  PCUICNormalCaseComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization.
From Stdlib Require Import Relations ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** (1) Many steps: the typed origin of a [red1t] sequence *)

Section Reds.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

Theorem reds_origin {Γ t A raw'} : typing Σ Γ t A ->
  clos_refl_trans Ast.term (fun x y => ∥ red1t decls (trans_local Γ) x y ∥) (trans t) raw' ->
  ∥ ∑ u, (trans u = raw') × cumulSpec0 typing Σ Γ Conv t u A × typing Σ Γ u A ∥.
Proof.
  intros h rs. apply clos_rt_rt1n_iff in rs.
  remember (trans t) as x eqn:ex. induction rs as [x|x y z [step] _ IH] in t, h, ex |- *.
  - subst x. constructor. exists t. split; [reflexivity|]. split; [|exact h].
    exact (cumul_spec_refl _ _ _ _ _ _ h).
  - subst x. destruct (red1t_origin wfΣ hInj translated h step) as [t1 [e1 [r1 h1]]].
    destruct (IH t1 h1 (eq_sym e1)) as [[u [eu [cu hu]]]].
    constructor. exists u. split; [exact eu|]. split; [|exact hu].
    eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local h))| |exact cu].
    exact (red1a_cumul wfΣ hInj Γ t t1 A h r1).
Qed.
End Reds.

(** ** (3) The typed origins of the visited positions *)

From MetaRocq.Lazy Require LazyEngineFrag.

Section Origins.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Definition not_saturated (h : Ast.term) : Prop :=
  match h with Ast.tInd _ _ | Ast.tConstruct _ _ _ => False | _ => True end.

(** The origin of an erased spine whose head is not a saturated node. *)
Lemma origin_spine {Γ w B h0 targs} : typing Σ Γ w B -> trans w = Ast.mkApps h0 targs ->
  Ast.isApp h0 = false -> not_saturated h0 ->
  ∑ h spine U, (w = mkApps h spine) × (trans h = h0) × (map (fun a => trans a.(aa_arg)) spine = targs) ×
    typing Σ Γ h U.
Proof.
  intros hw e na ns. destruct (trans_spine_view na e) as [h [spine [-> [nh [[[eh es]|[i [u [l [_ ef]]]]]|[i [k [u [l [_ ef]]]]]]]]]].
  - destruct (annotated_mkApps_head hw) as [U hU]. exists h, spine, U. auto.
  - subst h0. destruct ns.
  - subst h0. destruct ns.
Qed.

Theorem tpos_origin {Γ w B s} : typing Σ Γ w B -> LazyEngineFrag.tpos (trans w) s ->
  ∥ ∑ w' B', (trans w' = s) × typing Σ Γ w' B' ∥.
Proof.
  intros hw hp. induction hp as [|ci p x brs args _ IH|pr x args _ IH|mfix i df args x _ IH Ed Hr Ex].
  - constructor. exists w, B. split; [reflexivity|exact hw].
  - destruct IH as [[w1 [B1 [e1 h1]]]].
    destruct (origin_spine h1 e1 eq_refl I) as [h [spine [U [-> [eh [_ hh]]]]]].
    destruct (tred_case_inv eh) as [p0 [c0 [brs0 [-> [_ [ec _]]]]]].
    constructor. eexists _, _. split; [exact (eq_sym ec)|exact (typing_case_scrutinee hh)].
  - destruct IH as [[w1 [B1 [e1 h1]]]].
    destruct (origin_spine h1 e1 eq_refl I) as [h [spine [U [-> [eh [_ hh]]]]]].
    destruct (tred_proj_inv eh) as [u [pars [s0 [c0 [-> ec]]]]].
    destruct (inversion_tProj (wfΣ := wfΣ) hh) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    constructor. eexists _, _. split; [exact (eq_sym ec)|exact hc].
  - destruct IH as [[w1 [B1 [e1 h1]]]].
    destruct (origin_spine h1 e1 eq_refl I) as [h [spine [U [-> [eh [es hh]]]]]].
    subst args. rw nth_error_map in Ex.
    destruct (nth_error spine (TemplateBasicAst.rarg df)) as [a|] eqn:Ea; cbn in Ex; [|discriminate].
    injection Ex as <-. constructor. eexists _, _. split; [reflexivity|exact (spine_argument_typing h1 Ea).1].
Qed.

End Origins.

(** ** (4) Canonical forms *)

From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICSubstCongr PCUICSubslet PCUICLiftSubst PCUICWeakeningEnvTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction PCUICNormalSound.
From MetaRocq.SafeChecker Require PCUICFixArgumentRelevance TemplateConversion
  TemplateConversionFoundations.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel.
Import PCUICFixArgumentRelevance TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment.
From MetaRocq.PCUIC Require Import PCUICCases.
From MetaRocq.Lazy Require LazyFront LazyFrontOk LazyReflect LazyReadbackWhnf.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Section Canonical.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma inversion_tSort' {Γ s T} : typing Σ Γ (tSort s) T -> wf_local Σ Γ × wf_sort Σ s.
Proof. clear hInj. intro h. depind h; eauto. Qed.

Lemma sort_typed_not_ind {Γ t s i u l} : typing Σ Γ t (tSort s) -> typing Σ Γ t (tInd i u l) -> False.
Proof.
  intros hs hi.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hi) as [r hr].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hs) as [r' hr'].
  pose proof (ComputationalSoundness.typing_types_comparison wfΣ hi hs hr) as c.
  destruct (property1_ind_left hInj Γ Conv i u l (tSort s) r r' r
    (TypingCertificates.dn_whnf_ind _ _ _ _ _) (TypingCertificates.dn_whnf_sort _ _ _) hr hr' c) as [? [? [? [? [e _]]]]].
  discriminate e.
Qed.

Lemma sort_typed_not_prod {Γ t s na sA sB A B} : typing Σ Γ t (tSort s) -> typing Σ Γ t (tProd na sA sB A B) -> False.
Proof.
  intros hs hp.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hp) as [r hr].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hs) as [r' hr'].
  pose proof (ComputationalSoundness.typing_types_comparison wfΣ hp hs hr) as c.
  destruct (property1_product_left hInj Γ Conv na sA sB A B (tSort _) r r' r
    (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) (TypingCertificates.dn_whnf_sort _ _ _) hr hr' c) as [? [? [? [? [? [e _]]]]]].
  discriminate e.
Qed.

(** The principal shapes. *)
Lemma sort_sorted {Γ s T} : typing Σ Γ (tSort s) T -> typing Σ Γ (tSort s) (tSort (Sort.super s)).
Proof. intro h. destruct (inversion_tSort' h) as [w ws]. exact (type_Sort Σ Γ s w ws). Qed.

Lemma prod_sorted {Γ na sA sB A B T} : typing Σ Γ (tProd na sA sB A B) T ->
  typing Σ Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)).
Proof. intro h. destruct (inversion_tProd (wfΣ := wfΣ) h) as [ha hb]. exact (type_Prod Σ Γ na A B sA sB ha hb). Qed.

Lemma lambda_prod {Γ na sA sB A B b T} : typing Σ Γ (tLambda na sA sB A B b) T ->
  typing Σ Γ (tLambda na sA sB A B b) (tProd na sA sB A B).
Proof.
  intro h. destruct (inversion_tLambda (wfΣ := wfΣ) h) as [ha [hb ht]]. exact (type_Lambda Σ Γ na A b B sA sB ha hb ht).
Qed.

Lemma ind_sorted {Γ i u l T} : typing Σ Γ (tInd i u l) T -> ∑ s, typing Σ Γ (tInd i u l) (tSort s).
Proof.
  intro h. destruct (inversion_tInd (wfΣ := wfΣ) h) as [md [id [w [d [c inst]]]]].
  eexists. exact (type_Ind Σ Γ i u l md id w d c inst).
Qed.

Lemma sort_not_ind {Γ s i u l} : typing Σ Γ (tSort s) (tInd i u l) -> False.
Proof. intro h. exact (sort_typed_not_ind (sort_sorted h) h). Qed.

Lemma prod_not_ind {Γ na sA sB A B i u l} : typing Σ Γ (tProd na sA sB A B) (tInd i u l) -> False.
Proof. intro h. exact (sort_typed_not_ind (prod_sorted h) h). Qed.

Lemma lambda_not_ind {Γ na sA sB A B b i u l} : typing Σ Γ (tLambda na sA sB A B b) (tInd i u l) -> False.
Proof. intro h. exact (prod_not_ind_typed wfΣ hInj (lambda_prod h) h). Qed.

Lemma ind_not_ind {Γ j v m i u l} : typing Σ Γ (tInd j v m) (tInd i u l) -> False.
Proof. intro h. destruct (ind_sorted h) as [s hs]. exact (sort_typed_not_ind hs h). Qed.

Lemma sort_not_prod {Γ s na sA sB A B} : typing Σ Γ (tSort s) (tProd na sA sB A B) -> False.
Proof. intro h. exact (sort_typed_not_prod (sort_sorted h) h). Qed.

Lemma prod_not_prod {Γ na sA sB A B na' sA' sB' A' B'} :
  typing Σ Γ (tProd na sA sB A B) (tProd na' sA' sB' A' B') -> False.
Proof. intro h. exact (sort_typed_not_prod (prod_sorted h) h). Qed.

(** A constructor node is typed at its own inductive only. *)
Lemma construct_typed_ind {Γ j k v m i u l} : typing Σ Γ (tConstruct j k v m) (tInd i u l) -> j = i.
Proof.
  intro hp. destruct (constructor_principal_type hp) as [md [id [cd [_ [hi _]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hi) as [r hr].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hp) as [r' hr'].
  pose proof (ComputationalSoundness.typing_types_comparison wfΣ hi hp hr) as c.
  exact (property1_ind_same hInj Γ _ _ _ _ _ _ r r' r hr hr' c).
Qed.

(** An applied cofixpoint is typed at a CoFinite family only. *)
Lemma cofix_not_inductive {Γ mfix idx args i u l md id} :
  typing Σ Γ (mkApps (tCoFix mfix idx) args) (tInd i u l) ->
  declared_inductive Σ i md id -> isCoFinite md.(ind_finite) = false -> False.
Proof.
  intros hc hd enc.
  destruct (annotated_mkApps_head hc) as [U hU].
  destruct (ComputationalSoundness.inversion_CoFix_decl hU) as [decl [edecl hwf]].
  destruct (ComputationalSoundness.typing_principal hU) as [A0 [hhead [hA0 _]]].
  assert (eA0 : A0 = decl.(dtype))
    by exact (head_type_unique wfΣ hhead (head_CoFix Σ Γ mfix idx decl edecl)).
  rw eA0 in hA0.
  pose proof (annotated_typing_boundary hA0) as [rD hD].
  destruct (ComputationalSoundness.wf_cofixpoint_arity hwf edecl) as [kn [n [mib [harity [elook efin]]]]].
  destruct (ComputationalSoundness.mkApps_arity_concl wfΣ hInj args Γ (tCoFix mfix idx) _
    decl.(dtype) n rD hc hA0 hD harity) as [m [B' [rB [hm [hB' cTB]]]]].
  pose proof (annotated_typing_boundary hc) as [rI hI].
  pose proof (ComputationalSoundness.arity_concl_ind_head wfΣ hInj m Γ B' i u l rB rI rB hm hB' hI cTB) as emind.
  pose proof (proj1 hd) as hmd.
  unshelve eapply declared_minductive_to_gen in hmd; tea.
  unfold declared_minductive_gen in hmd.
  rw emind in hmd. rw elook in hmd. injection hmd as emd. subst mib.
  rw efin in enc. discriminate enc.
Qed.

(** The recursive argument of a typed fixpoint spine: typed at the
    guard's Finite inductive (the declared telescope replayed along the
    spine, as [comparison_spine_declared_argument] without normal forms). *)
Lemma telescope_replay {Γ T args k a A} :
  instantiated_telescope_argument T args k a A ->
  forall h B, typing Σ Γ h T -> typing Σ Γ (mkApps h args) B -> typing Σ Γ a.(aa_arg) A.
Proof.
  induction 1 as [na sa sb X Y a args|na sa sb X Y a args k sel A path IH|na sd b X Y R args k sel A path IH];
    intros h Bt hT hA.
  - cbn in hA. destruct (annotated_mkApps_head hA) as [U hU]. destruct (inversion_App_parts hU) as [hj [hB [hf ha]]].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [r hr]. destruct (annotated_typing_boundary (wfΣ := wfΣ) hT) as [r' hr'].
    pose proof (ComputationalSoundness.typing_types_comparison wfΣ hf hT hr) as c.
    destruct (property1_product_injective hInj Γ _ _ _ _ _ _ _ _ _ _ r r' r hr hr' c) as [_ [_ [_ [_ [_ [cA _]]]]]].
    exact (type_Cumul Σ Γ _ _ _ _ ha (cumul_typing wfΣ _ _ _ _ _ cA).2 cA).
  - cbn in hA. destruct (annotated_mkApps_head hA) as [U hU]. destruct (inversion_App_parts hU) as [hj [hB [hf ha]]].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [r hr]. destruct (annotated_typing_boundary (wfΣ := wfΣ) hT) as [r' hr'].
    pose proof (ComputationalSoundness.typing_types_comparison wfΣ hf hT hr) as c.
    destruct (property1_product_injective hInj Γ _ _ _ _ _ _ _ _ _ _ r r' r hr hr' c) as [_ [_ [_ [_ [_ [_ cB]]]]]].
    assert (hsl : subslet Σ Γ [a.(aa_arg)] [vass a.(aa_name) a.(aa_sdom) a.(aa_dom)]).
    { constructor; [constructor|]. rw subst_empty. exact ha. }
    pose proof (conv_subslet_subst_conv (Ξ := [vass a.(aa_name) a.(aa_sdom) a.(aa_dom)])
      (typing_wf_local hf) (typing_wf_local hB) hsl cB) as cBs.
    cbn in cBs.
    assert (hnew : typing Σ Γ (mkApp a h) (a.(aa_cod){0 := a.(aa_arg)})) by (eapply type_App; eassumption).
    assert (hnew' : typing Σ Γ (mkApp a h) (Y{0 := a.(aa_arg)})).
    { eapply type_Cumul; [exact hnew|exact (cumul_typing wfΣ _ _ _ _ _ cBs).2|exact cBs]. }
    exact (IH (mkApp a h) Bt hnew' hA).
  - destruct (annotated_typing_boundary (wfΣ := wfΣ) hT) as [r hr].
    pose proof (ComputationalSoundness.let_step_comparison_sound wfΣ hr) as czeta.
    assert (hT' : typing Σ Γ h (Y{0 := b})).
    { eapply type_Cumul; [exact hT|exact (cumul_typing wfΣ _ _ _ _ _ czeta).2|exact czeta]. }
    exact (IH h Bt hT' hA).
Qed.

Lemma fix_argument_inductive {Γ mfix idx args T d a} :
  typing Σ Γ (mkApps (tFix mfix idx) args) T -> nth_error mfix idx = Some d -> nth_error args d.(rarg) = Some a ->
  ∑ i u l md id, typing Σ Γ a.(aa_arg) (tInd i u l) × declared_inductive Σ i md id × isCoFinite md.(ind_finite) = false.
Proof.
  intros ht ed ea.
  destruct (annotated_mkApps_head ht) as [U hU].
  destruct (annotated_fix_inversion hU) as [d' [s [ed' [hd [_ hwf]]]]].
  rw ed in ed'. injection ed' as <-.
  destruct (comparison_wf_fixpoint_argument_path hwf ed ea) as [i [u [l [path [fin nproj]]]]].
  pose proof (telescope_replay path _ _ hd ht) as harg.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) harg) as [r hr].
  destruct (inversion_tInd (wfΣ := wfΣ) hr) as [md [id [_ [decl _]]]].
  destruct (comparison_fixpoint_inductive_checks wfΣ decl fin nproj) as [efin _].
  exists i, u, l, md, id. split; [exact harg|]. split; [exact decl|]. rw efin. reflexivity.
Qed.

End Canonical.

(** ** (5) The typing halves of [trbw_whnf_t]'s obligations *)

Lemma tred_sort_inv {t s} : trans t = Ast.tSort s -> t = tSort s.
Proof. intro e. tred_inv e. injection e as ->. reflexivity. Qed.

Section TypedObl.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

(** The origin of a non-neutral erased shape. *)
Lemma origin_bad_shape {Γ w T k} : typing Σ Γ w T -> LazyEngineFrag.bad_shape k (trans w) ->
  (exists s, w = tSort s) \/ (exists na sA sB A B, w = tProd na sA sB A B) \/
  (exists na sA sB A B b, w = tLambda na sA sB A B b) \/ (exists i u l, w = tInd i u l) \/
  (exists i n u l, w = tConstruct i n u l) \/
  (k <> LazyReadbackWhnf.NKproj /\ exists mfix idx spine, w = mkApps (tCoFix mfix idx) spine).
Proof.
  intros h [H|[(i & u & args & E)|[(i & n & u & args & E)|(Hk & mfix & idx & args & E)]]].
  - destruct (trans w) eqn:E; cbn in H; try contradiction.
    + left. exists s. exact (tred_sort_inv E).
    + right; left. destruct (tred_prod_inv E) as (sA & sB & A0 & B0 & -> & _). eauto 7.
    + right; right; left. destruct (tred_lambda_inv E) as (sA & sB & A0 & B0 & b0 & -> & _). eauto 8.
  - right; right; right; left.
    destruct (trans_spine_view (eq_refl : Ast.isApp (Ast.tInd i u) = false) E)
      as [hd [spine [-> [nh [[[eh _]|[i' [u' [l [-> _]]]]]|[i' [k' [u' [l [_ ef]]]]]]]]]]; try discriminate ef.
    + rw (tred_ind_inv eh) in h |- *.
      rw (saturated_spine wfΣ hInj h (inl (existT _ _ (existT _ _ (existT _ _ eq_refl))))). cbn. eauto.
    + rw (saturated_spine wfΣ hInj h (inl (existT _ _ (existT _ _ (existT _ _ eq_refl))))). cbn. eauto.
  - right; right; right; right; left.
    destruct (trans_spine_view (eq_refl : Ast.isApp (Ast.tConstruct i n u) = false) E)
      as [hd [spine [-> [nh [[[eh _]|[i' [u' [l [_ ef]]]]]|[i' [k' [u' [l [-> _]]]]]]]]]]; try discriminate ef.
    + rw (tred_construct_inv eh) in h |- *.
      rw (saturated_spine wfΣ hInj h (inr (existT _ _ (existT _ _ (existT _ _ (existT _ _ eq_refl)))))). cbn. eauto.
    + rw (saturated_spine wfΣ hInj h (inr (existT _ _ (existT _ _ (existT _ _ (existT _ _ eq_refl)))))). cbn. eauto.
  - right; right; right; right; right. split; [exact Hk|].
    destruct (trans_spine_view (eq_refl : Ast.isApp (Ast.tCoFix mfix idx) = false) E)
      as [hd [spine [-> [nh [[[eh _]|[i [u [l [_ ef]]]]]|[i [k' [u [l [_ ef]]]]]]]]]]; try discriminate ef.
    destruct (tred_cofix_inv eh) as [mfix0 [-> _]]. eauto.
Qed.

(** The four shapes typed at no inductive. *)
Lemma shape_not_ind {Γ w i u l} : typing Σ Γ w (tInd i u l) ->
  (exists s, w = tSort s) \/ (exists na sA sB A B, w = tProd na sA sB A B) \/
  (exists na sA sB A B b, w = tLambda na sA sB A B b) \/ (exists j v m, w = tInd j v m) -> False.
Proof.
  intros h [(s & ->)|[(na & sA & sB & A & B & ->)|[(na & sA & sB & A & B & b & ->)|(j & v & m & ->)]]].
  - exact (sort_not_ind wfΣ hInj h).
  - exact (prod_not_ind wfΣ hInj h).
  - exact (lambda_not_ind wfΣ hInj h).
  - exact (ind_not_ind wfΣ hInj h).
Qed.

Variables (Γ : context) (w : term) (B : term).
Hypothesis hw : typing Σ Γ w B.

Lemma tpos_spine_origin {s0 targs} : LazyEngineFrag.tpos (trans w) (Ast.mkApps s0 targs) ->
  Ast.isApp s0 = false -> not_saturated s0 ->
  exists h spine, trans h = s0 /\ map (fun a => trans a.(aa_arg)) spine = targs /\
    ∥ (∑ U, typing Σ Γ (mkApps h spine) U) × (∑ U, typing Σ Γ h U) ∥.
Proof.
  intros hp na ns. destruct (tpos_origin wfΣ hw hp) as [[w1 [B1 [e1 h1]]]].
  destruct (origin_spine h1 e1 na ns) as [h [spine [U [-> [eh [es hh]]]]]].
  exists h, spine. split; [exact eh|]. split; [exact es|]. constructor. split; eexists; eassumption.
Qed.

(** An applied head typed at a product. *)
Lemma applied_head {h spine U} : typing Σ Γ (mkApps h spine) U -> spine <> [] ->
  ∑ na sA sB A0 B0, typing Σ Γ h (tProd na sA sB A0 B0).
Proof.
  intros ht hs. destruct spine as [|a spine]; [contradiction|]. cbn in ht.
  destruct (annotated_mkApps_head ht) as [V hV]. eexists _, _, _, _, _. exact (annotated_app_head hV).
Qed.

Theorem typed_rel j targs : LazyEngineFrag.tpos (trans w) (Ast.mkApps (Ast.tRel j) targs) -> j < #|trans_local Γ|.
Proof.
  intros hp. destruct (tpos_spine_origin hp eq_refl I) as (h & spine & eh & _ & [[_ [U hU]]]).
  rw (tred_rel_inv eh) in hU. unfold trans_local. rw length_map.
  clear - gcc hU. depind hU; [|eauto]. apply nth_error_Some_length in e. exact e.
Qed.

Theorem typed_sort s targs : LazyEngineFrag.tpos (trans w) (Ast.mkApps (Ast.tSort s) targs) -> targs = [].
Proof.
  intros hp. destruct (tpos_spine_origin hp eq_refl I) as (h & spine & eh & <- & [[[U hU] _]]).
  rw (tred_sort_inv eh) in hU. destruct spine as [|a spine]; [reflexivity|exfalso].
  destruct (applied_head hU ltac:(discriminate)) as (? & ? & ? & ? & ? & hp').
  exact (sort_not_prod wfΣ hInj hp').
Qed.

Theorem typed_prod na A0 B0 targs : LazyEngineFrag.tpos (trans w) (Ast.mkApps (Ast.tProd na A0 B0) targs) -> targs = [].
Proof.
  intros hp. destruct (tpos_spine_origin hp eq_refl I) as (h & spine & eh & <- & [[[U hU] _]]).
  destruct (tred_prod_inv eh) as (sA & sB & A1 & B1 & -> & _).
  destruct spine as [|a spine]; [reflexivity|exfalso].
  destruct (applied_head hU ltac:(discriminate)) as (? & ? & ? & ? & ? & hp').
  exact (prod_not_prod wfΣ hInj hp').
Qed.

Lemma tred_lookup_template ds kn : tred_lookup ds kn = template_lookup ds kn.
Proof. induction ds as [|[n d] ds IH]; cbn; [reflexivity|]. destruct (eqb n kn); [reflexivity|exact IH]. Qed.

Theorem typed_const c u targs : LazyEngineFrag.tpos (trans w) (Ast.mkApps (Ast.tConst c u) targs) ->
  exists cb, tred_constant decls c = Some cb.
Proof.
  intros hp. destruct (tpos_spine_origin hp eq_refl I) as (h & spine & eh & _ & [[_ [U hU]]]).
  rw (tred_const_inv eh) in hU. destruct (inversion_tConst (wfΣ := wfΣ) hU) as [decl [_ [hd _]]].
  pose proof (StagedAgree.agree_declared_constant wfΣ translated c decl hd) as E.
  unfold tred_constant. rw tred_lookup_template E. eexists; reflexivity.
Qed.

Theorem typed_fix_arg mfix i df targs x :
  LazyEngineFrag.tpos (trans w) (Ast.mkApps (Ast.tFix mfix i) targs) -> nth_error mfix i = Some df ->
  tred_fix_relevance mfix i = Some Relevant -> nth_error targs df.(TemplateBasicAst.rarg) = Some x ->
  tred_isConstruct_app x = false -> LazyEngineFrag.bad_shape LazyReadbackWhnf.NKfix x -> False.
Proof.
  intros hp ed _ ex hnc bad. destruct (tpos_spine_origin hp eq_refl I) as (h & spine & eh & es & [[[U hU] _]]).
  destruct (tred_fix_inv eh) as [mfix0 [-> ->]]. subst targs.
  rw nth_error_map in ed. destruct (nth_error mfix0 i) as [d0|] eqn:ed0; cbn in ed; [|discriminate]. injection ed as <-.
  cbn in ex. rw nth_error_map in ex. destruct (nth_error spine (rarg d0)) as [a|] eqn:ea; cbn in ex; [|discriminate].
  injection ex as <-.
  destruct (fix_argument_inductive wfΣ hInj hU ed0 ea) as (I & u & l & md & id & ha & hd & fin).
  destruct (origin_bad_shape ha bad) as [H|[H|[H|[H|[(j & n & v & m & E)|(_ & mfix & idx & sp & E)]]]]];
    try solve [exact (shape_not_ind ha ltac:(tauto))].
  - rw E in hnc. rw tred_construct_head_trans in hnc. discriminate.
  - rw E in ha. exact (cofix_not_inductive wfΣ hInj ha hd fin).
Qed.

Lemma declared_inductive_same {ind md id md' id'} :
  declared_inductive Σ ind md id -> declared_inductive Σ ind md' id' -> md = md' /\ id = id'.
Proof.
  intros d d'. unshelve eapply declared_inductive_to_gen in d, d'; tea.
  exact (declared_inductive_inj d' d).
Qed.

Lemma constructor_args_length {Γ0 ind k u args T md id cd} :
  declared_constructor Σ (ind, k) md id cd -> typing Σ Γ0 (tConstruct ind k u args) T ->
  #|args| = (md.(ind_npars) + context_assumptions cd.(cstr_args))%nat.
Proof.
  intros constructor typed.
  pose proof (walk := ComputationalSoundness.constructor_telescope_typing wfΣ constructor typed).
  pose proof (sizes := ctx_inst_length walk).
  rw context_assumptions_rev /cstr_telescope context_assumptions_app !context_assumptions_subst_instance in sizes.
  destruct (on_declared_inductive (wfΣ := wfΣ) (proj1 constructor)) as [block body].
  pose proof (count := onNpars block). lia.
Qed.

Theorem typed_proj pr c targs :
  LazyEngineFrag.tpos (trans w) (Ast.mkApps (Ast.tProj pr c) targs) ->
  ~ LazyReflect.head_step decls (trans_local Γ) (Ast.tProj pr c) ->
  LazyEngineFrag.bad_shape LazyReadbackWhnf.NKproj c -> False.
Proof.
  intros hp hns bad. destruct (tpos_spine_origin hp eq_refl I) as (h & spine & eh & _ & [[_ [U hU]]]).
  destruct (tred_proj_inv eh) as (u & pars & s & c0 & -> & ->).
  destruct (inversion_tProj (wfΣ := wfΣ) hU) as [md [id [cd [pd [dp [_ [hc [hlen _]]]]]]]].
  destruct (origin_bad_shape hc bad) as [H|[H|[H|[H|[(j & n & v & m & E)|(Hk & _)]]]]];
    [exact (shape_not_ind hc ltac:(tauto))..| |exact (Hk eq_refl)].
  subst c0. pose proof (construct_typed_ind wfΣ hInj hc) as ej. subst j.
  destruct (inversion_tConstruct (wfΣ := wfΣ) hc) as [md' [id' [cd' [_ [dc _]]]]].
  destruct (declared_inductive_same (proj1 (proj1 dp)) (proj1 dc)) as [<- <-].
  destruct (on_declared_projection dp) as [[_ ectors] [[[_ hps] _] _]].
  pose proof (proj2 dc) as hn. rw ectors in hn. destruct n as [|n]; [|destruct n; discriminate].
  cbn in hn. injection hn as <-.
  pose proof (constructor_args_length dc hc) as hm.
  pose proof (on_projs_all _ _ _ _ _ _ hps) as hplen.
  destruct dp as [_ [hpd hnp]].
  assert (hlt : (proj_npars pr + proj_arg pr < #|map trans m|)%nat).
  { rw length_map. apply nth_error_Some_length in hpd. lia. }
  destruct (nth_error (map trans m) (proj_npars pr + proj_arg pr)) as [arg|] eqn:ea;
    [|apply nth_error_None in ea; lia].
  apply hns. cbn [trans]. exact (LazyReflect.hs_proj decls (trans_local Γ) pr v (map trans m) arg ea).
Qed.

Lemma view_go_nth ind u md id pars : forall brs k ctxs n br,
  LazyFrontOk.view_go ind u md id pars k brs = Some ctxs -> nth_error brs n = Some br ->
  exists cd F, nth_error id.(Ast.Env.ind_ctors) (k + n) = Some cd /\
    LazyFront.lz_fields_context ind u md cd pars br.(Ast.bcontext) = Some F.
Proof.
  induction brs as [|b brs IH]; intros k ctxs n br E En; [destruct n; discriminate|].
  cbn in E. destruct (nth_error _ k) as [cd|] eqn:Ecd; [|discriminate].
  destruct (LazyFront.lz_fields_context _ _ _ _ _ _) as [F|] eqn:EF; [|discriminate].
  destruct (LazyFrontOk.view_go _ _ _ _ _ _ brs) as [rest|] eqn:Er; [|discriminate].
  destruct n as [|n]; cbn in En.
  - injection En as <-. exists cd, F. rw Nat.add_0_r. auto.
  - destruct (IH (S k) rest n br Er En) as (cd' & F' & H1 & H2). exists cd', F'. rw -Nat.add_succ_comm. auto.
Qed.

Lemma nassum_trans_local Δ : LazyReflect.nassum_b (LazyReflect.bodies (trans_local Δ)) = context_assumptions Δ.
Proof.
  induction Δ as [|d Δ IH]; [reflexivity|]. destruct d as [na [b|] ty]; cbn; rw ?IH; reflexivity.
Qed.

Theorem typed_case ci p c brs targs :
  LazyEngineFrag.tpos (trans w) (Ast.mkApps (Ast.tCase ci p c brs) targs) ->
  LazyFront.is_frozen (LazyFront.case_view decls ci p brs) = false ->
  ~ LazyReflect.head_step decls (trans_local Γ) (Ast.tCase ci p c brs) ->
  LazyEngineFrag.bad_shape LazyReadbackWhnf.NKcase c -> False.
Proof.
  intros hp hfz hns bad. destruct (tpos_spine_origin hp eq_refl I) as (h & spine & eh & _ & [[_ [U hU]]]).
  destruct (tred_case_inv eh) as (p0 & c0 & brs0 & -> & -> & -> & ->).
  destruct (ComputationalSoundness.annotated_case_parts hU) as [ps [md [id [hdecl [_ [hc [side branches]]]]]]].
  destruct (origin_bad_shape hc bad) as [H|[H|[H|[H|[(j & n & v & m & E)|(_ & mfix & idx & sp & E)]]]]];
    [exact (shape_not_ind hc ltac:(tauto))..| |rw E in hU; exact (ComputationalSoundness.cofix_case_scrutinee_absurd wfΣ hInj hU)].
  subst c0. pose proof (construct_typed_ind wfΣ hInj hc) as ej. subst j.
  destruct (inversion_tConstruct (wfΣ := wfΣ) hc) as [md' [id' [cd [_ [dc _]]]]].
  destruct (declared_inductive_same hdecl (proj1 dc)) as [<- <-].
  rw LazyFrontOk.case_view_go in hfz.
  destruct (tred_inductive decls (ci_ind ci)) as [[md1 id1]|] eqn:Eind; [|discriminate].
  destruct (Ast.Env.ind_relevance id1) eqn:Erel; [|discriminate].
  match type of hfz with LazyFront.is_frozen ?v = false => destruct v as [ctxs|] eqn:Ev; [|discriminate] end.
  destruct side as [eq_npars _ _ _ _ _ _ _ _ _ _ _]. destruct branches as [_ brs_ty].
  destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty (proj2 dc)) as [br0 [ebr0 [eqctx _]]].
  assert (ebr : nth_error (map tred_erased_branch brs0) n = Some (tred_erased_branch br0)) by (rw nth_error_map ebr0; reflexivity).
  destruct (view_go_nth _ _ _ _ _ _ _ _ _ _ Ev ebr) as (cd1 & F & ecd1 & eF). cbn in ecd1.
  destruct (tred_inductive_trans translated Eind) as [md2 [id2 [hd2 [eblock ebody]]]].
  destruct (declared_inductive_same hdecl hd2) as [<- <-].
  destruct (tred_translated_body _ _ _ _ _ _ ebody) as [ectors _].
  rw ectors nth_error_map (proj2 dc) in ecd1. cbn in ecd1. injection ecd1 as <-.
  set (cd1 := trans_constructor_body _ _ _ _ cd) in *.
  assert (ecd1' : nth_error (Ast.Env.ind_ctors id1) n = Some cd1) by (rw ectors nth_error_map (proj2 dc); reflexivity).
  pose proof (LazyFrontOk.tred_branch_context_some (ci_ind ci) md1 cd1 (puinst p0)
    (LazyFront.lz_param_rels #|Ast.pparams (tred_erased_predicate p0)| #|LazyFront.case_indices (tred_erased_predicate p0)|)
    (Ast.pparams (tred_erased_predicate p0)) (Ast.bcontext (tred_erased_branch br0))
    ltac:(rw LazyFrontOk.length_lz_param_rels; reflexivity)) as Esome.
  rw LazyFront.lz_fields_context_eq in eF. rw eF in Esome.
  destruct (tred_branch_context (ci_ind ci) md1 cd1 (puinst p0) (Ast.pparams (tred_erased_predicate p0))
    (Ast.bcontext (tred_erased_branch br0))) as [fields|] eqn:Efields; [|discriminate].
  pose proof (tred_branch_context_trans eblock cd (puinst p0) (pparams p0) _ fields Efields) as Efs.
  assert (hassum : LazyReflect.nassum_b (LazyReflect.bodies fields) = context_assumptions cd.(cstr_args)).
  { rw Efs nassum_trans_local.
    change (case_branch_context_gen (ci_ind ci) md (pparams p0) (puinst p0) (map decl_name (bcontext br0)) cd)
      with (case_branch_context (ci_ind ci) md p0 (forget_types (bcontext br0)) cd).
    rw (case_branch_context_assumptions_alpha _ _ _ _ _ eqctx).
    rw (eq_context_upto_names_context_assumptions _ _ eqctx) cstr_branch_context_assumptions. reflexivity. }
  pose proof (constructor_args_length dc hc) as hm.
  assert (hle : (ci_npar ci <= #|map trans m|)%nat) by (rw length_map; lia).
  pose proof (LazyReflect.tred_context_values_exists fields (skipn (ci_npar ci) (map trans m))
    ltac:(rw length_skipn length_map hassum; lia)) as Evals.
  apply hns. cbn [trans].
  exact (LazyReflect.hs_iota decls (trans_local Γ) ci (tred_erased_predicate p0) n v (map trans m) (map tred_erased_branch brs0)
    md1 id1 cd1 (tred_erased_branch br0) fields _ Eind Erel ecd1' ebr Efields hle Evals).
Qed.

End TypedObl.

(** ** (2) The fragment: erasures of typed terms are [pfrag] *)

Lemma nassum_map_context f (Δ : Ast.Env.context) :
  LazyReflect.nassum_b (LazyReflect.bodies (TemplateBasicAst.map_context f Δ)) = LazyReflect.nassum_b (LazyReflect.bodies Δ).
Proof. induction Δ as [|[na [b|] ty] Δ IH]; cbn; rw ?IH; reflexivity. Qed.

Lemma tred_inductive_template ds ind : tred_inductive ds ind = template_inductive ds ind.
Proof. unfold tred_inductive, template_inductive. rw tred_lookup_template. destruct (template_lookup ds _); reflexivity. Qed.

Lemma length_abstract_block_context kn n b u Δ : #|abstract_block_context kn n b u Δ| = #|Δ|.
Proof. unfold abstract_block_context. now rw mapi_length. Qed.

Lemma skipn_nth_cons {A} (l : list A) k x : nth_error l k = Some x -> skipn k l = x :: skipn (S k) l.
Proof. induction l as [|a l IH] in k |- *; destruct k; cbn; intros H; try discriminate; [congruence|auto]. Qed.

Section CaseReady.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

(** The unconditional [case_shape_ready]: every match of a typed term,
    relevant or not, is [case_ready] (WP-D1 review, Change 2). *)
Theorem case_ready_typed ci (p : predicate term) (brs : list (branch term)) md id :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_kelim) <> None -> wf_predicate md id p -> wf_branches id brs ->
  LazyReflect.case_ready decls ci (tred_erased_predicate p) (map tred_erased_branch brs) = true.
Proof.
  intros hd eliminable [hnpars hpctx] hbrs.
  destruct (StagedAgree.agree_declared_inductive wfΣ translated hd eliminable) as [rmd [rid [[eblock ebody] einductive]]].
  destruct (tred_translated_block _ _ _ eblock) as [eparams _].
  destruct (tred_translated_body _ _ _ _ _ _ ebody) as [ectors [_ eindices]].
  destruct (on_declared_inductive (wfΣ := wfΣ) hd) as [block _].
  pose proof (onNpars block) as count.
  unfold LazyReflect.case_ready. rw tred_inductive_template einductive.
  assert (hvals : forall u, LazyReflect.is_some (tred_parameter_values rmd u (map trans (pparams p))) = true).
  { intros u. unfold tred_parameter_values. rw LazyReflect.is_some_tred_context_values nassum_map_context eparams
      nassum_trans_local length_map hnpars count. apply Nat.eqb_refl. }
  apply andb_true_intro. split.
  - unfold tred_predicate_context. cbn [tred_erased_predicate Ast.puinst Ast.pparams Ast.pcontext].
    specialize (hvals (puinst p)). destruct (tred_parameter_values _ _ _) as [values|]; [|discriminate]. cbn.
    unfold forget_types in hpctx. destruct (pcontext p) as [|self names]; cbn in hpctx; [inversion hpctx|].
    inversion hpctx as [|? ? ? ? _ hnames]; subst. cbn [map].
    destruct (tred_context_names _ _) eqn:En; [reflexivity|exfalso].
    pose proof (LazyFrontOk.tred_context_names_some (map decl_name names)
      (tred_subst_context values 0 (TemplateBasicAst.map_context (subst_instance (puinst p)) (Ast.Env.ind_indices rid)))) as E.
    rw En in E. cbn in E. symmetry in E. apply Nat.eqb_neq in E. apply E.
    rw LazyFrontOk.length_tred_subst_context. unfold TemplateBasicAst.map_context. rw !length_map eindices.
    unfold trans_local. rw length_map. pose proof (Forall2_length hnames) as hl. rw ?length_map in hl. exact hl.
  - unfold wf_branches in hbrs.
    assert (H : forall k, Forall2 wf_branch (skipn k (ind_ctors id)) brs ->
      LazyReflect.brs_ready (ci_ind ci) rmd rid (puinst p) (map trans (pparams p)) k (map tred_erased_branch brs) = true).
    { clear hbrs. induction brs as [|br brs IH]; intros k hk; [reflexivity|].
      cbn [map LazyReflect.brs_ready]. rw ectors nth_error_map.
      destruct (nth_error (ind_ctors id) k) as [cd|] eqn:ecd.
      2:{ apply nth_error_None in ecd. rw skipn_all2 in hk; [exact ecd|]. inversion hk. }
      rw (skipn_nth_cons _ _ _ ecd) in hk. inversion hk as [|? ? ? ? hbr hrest]; subst. cbn [option_map].
      apply andb_true_intro. split; [|apply IH; exact hrest].
      unfold tred_branch_context. specialize (hvals (puinst p)).
      destruct (tred_parameter_values _ _ _) as [values|]; [|discriminate]. cbn.
      rw LazyFrontOk.tred_context_names_some LazyFrontOk.length_tred_subst_context.
      apply Nat.eqb_eq. unfold wf_branch, wf_branch_gen, forget_types in hbr. pose proof (Forall2_length hbr) as hl.
      rw !length_map LazyFrontOk.length_tred_subst_context length_abstract_block_context. unfold trans_local.
      rw !length_map in hl |- *. exact hl. }
    exact (H 0 hbrs).
Qed.

End CaseReady.

Lemma pfrag_tApp Σ0 f l : LazyFrontOk.pfrag Σ0 (Ast.tApp f l) =
  (negb (Ast.isApp f) && match l with [] => false | _ => true end) && LazyFrontOk.pfrag Σ0 f && forallb (LazyFrontOk.pfrag Σ0) l.
Proof.
  unfold LazyFrontOk.pfrag, LazyFrontOk.pnode. cbn [LazyAstLemmas.htest LazyReflect.rnode LazyAstLemmas.napp_node].
  destruct (negb (Ast.isApp f)), l, (LazyAstLemmas.htest _ f); reflexivity.
Qed.

Lemma pfrag_mkApps_intro Σ0 f args : LazyFrontOk.pfrag Σ0 f = true -> Forall (fun a => LazyFrontOk.pfrag Σ0 a = true) args ->
  LazyFrontOk.pfrag Σ0 (Ast.mkApps f args) = true.
Proof.
  intros hf ha. destruct args as [|a args]; [exact hf|]. apply forallb_Forall in ha.
  destruct (Ast.isApp f) eqn:Ef.
  - destruct f; try discriminate. cbn [Ast.mkApps]. rw pfrag_tApp in hf. rw pfrag_tApp.
    move/andP: hf => [/andP [/andP [hn hne] hf] hl]. rw hn hf forallb_app hl ha. destruct args0; reflexivity.
  - rw LazyAstLemmas.mkApps_tApp_normal; [exact Ef|discriminate|]. rw pfrag_tApp hf ha Ef. reflexivity.
Qed.

Section PfragEqs.
Variable Σ0 : Ast.Env.global_declarations.
Local Abbreviation pf := (LazyFrontOk.pfrag Σ0).

Ltac peq := unfold LazyFrontOk.pfrag, LazyFrontOk.pnode; cbn [LazyAstLemmas.htest LazyReflect.rnode];
  rw ?andb_true_r; fold (LazyFrontOk.pfrag Σ0); try reflexivity.

Lemma pf_rel n : pf (Ast.tRel n) = true. Proof. peq. Qed.
Lemma pf_sort s : pf (Ast.tSort s) = true. Proof. peq. Qed.
Lemma pf_const c u : pf (Ast.tConst c u) = true. Proof. peq. Qed.
Lemma pf_ind i u : pf (Ast.tInd i u) = true. Proof. peq. Qed.
Lemma pf_construct i k u : pf (Ast.tConstruct i k u) = true. Proof. peq. Qed.
Lemma pf_prod na A B : pf (Ast.tProd na A B) = pf A && pf B. Proof. peq. Qed.
Lemma pf_lambda na A B : pf (Ast.tLambda na A B) = pf A && pf B. Proof. peq. Qed.
Lemma pf_letin na b A t : pf (Ast.tLetIn na b A t) = pf b && pf A && pf t. Proof. peq. Qed.
Lemma pf_proj p c : pf (Ast.tProj p c) = pf c. Proof. peq. Qed.
Lemma pf_case ci p c brs : pf (Ast.tCase ci p c brs) =
  LazyReflect.case_ready Σ0 ci p brs && (forallb pf p.(Ast.pparams) && pf p.(Ast.preturn) &&
    option_default (forallb pf) p.(Ast.pinvert) true && pf c && forallb (fun br => pf br.(Ast.bbody)) brs).
Proof. peq. Qed.
Lemma pf_fix mfix i : pf (Ast.tFix mfix i) =
  (Nat.ltb i #|mfix| && forallb (fun d => LazyReflect.is_some (tred_telescope_binder d.(TemplateBasicAst.rarg) d.(TemplateBasicAst.dtype))) mfix) &&
  forallb (fun d => pf d.(TemplateBasicAst.dtype) && pf d.(TemplateBasicAst.dbody)) mfix.
Proof. peq. Qed.
Lemma pf_cofix mfix i : pf (Ast.tCoFix mfix i) =
  match mfix with [] => false | _ => true end && forallb (fun d => pf d.(TemplateBasicAst.dtype) && pf d.(TemplateBasicAst.dbody)) mfix.
Proof. peq. Qed.
Lemma pf_array u arr d ty : pf (Ast.tArray u arr d ty) = forallb pf arr && pf d && pf ty.
Proof. peq. Qed.
End PfragEqs.

Section PfragTrans.

Theorem pfrag_trans {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) Γ t A :
  typing Σ Γ t A -> forall decls, trans_global_decls Σ.1.(declarations) = Some decls ->
  LazyFrontOk.pfrag decls (trans t) = true.
Proof.
  intro h.
  set (P := fun (Σ : global_env_ext) (Γ : context) (t T : term) => forall decls,
    trans_global_decls Σ.1.(declarations) = Some decls -> LazyFrontOk.pfrag decls (trans t) = true).
  set (Pj := fun (Σ : global_env_ext) (Γ : context) (j : judgment) => forall decls,
    trans_global_decls Σ.1.(declarations) = Some decls ->
    option_default (fun t => LazyFrontOk.pfrag decls (trans t) = true) (j_term j) True /\
    LazyFrontOk.pfrag decls (trans (j_typ j)) = true).
  change (P Σ Γ t A).
  revert Σ wfΣ Γ t A h.
  apply (typing_ind_env P Pj (fun _ _ => unit)); subst P Pj; cbn beta; intros.
  1:{ destruct X as [htm [s [[_ hs] _]]]. split; [|exact (hs _ H)].
      destruct (j_term j); cbn in *; [exact (htm.2 _ H)|exact I]. }
  1: exact tt.
  all: try (cbn [trans]; first [apply pf_rel|apply pf_sort|apply pf_const]; fail).
  all: match goal with Ht : trans_global_decls _ = Some _ |- _ =>
    repeat match goal with IH : forall decls : TE.global_declarations, trans_global_decls _ = Some decls -> _ |- _ =>
      specialize (IH _ Ht) end end.
  all: cbn [j_term j_typ option_default] in *.
  - (* prod *) cbn [trans]. rw pf_prod. match goal with H : _ /\ _ |- _ => rw (proj2 H) end. rw H1. reflexivity.
  - (* lambda *) cbn [trans]. rw pf_lambda. match goal with H : _ /\ _ |- _ => rw (proj2 H) end. rw H2. reflexivity.
  - (* let *) cbn [trans]. rw pf_letin. match goal with H : _ /\ _ |- _ => rw (proj1 H) (proj2 H) end. rw H2. reflexivity.
  - (* app *) cbn [trans]. apply pfrag_mkApps_intro; [exact H2|constructor; [exact H3|constructor]].
  - (* ind *) cbn [trans]. apply pfrag_mkApps_intro; [apply pf_ind|].
    apply Forall_map. apply All_Forall.
    exact (All_impl (ctx_inst_ready (Q := fun t => forall decls, trans_global_decls _ = Some decls -> LazyFrontOk.pfrag decls (trans t) = true) X0) (fun a h => h _ H1)).
  - (* construct *) cbn [trans]. apply pfrag_mkApps_intro; [apply pf_construct|].
    apply Forall_map. apply All_Forall.
    exact (All_impl (ctx_inst_ready (Q := fun t => forall decls, trans_global_decls _ = Some decls -> LazyFrontOk.pfrag decls (trans t) = true) X0) (fun a h => h _ H1)).
  - (* case *) rw tred_trans_case pf_case. assert (hk : ind_kelim idecl <> None) by (intros e; rw e in H5; discriminate H5).
    rw (case_ready_typed wfΣ (StagedAgree.agree_trans H14) ci p brs mdecl idecl isdecl hk H1 H9).
    pose proof (ctx_inst_ready (Q := fun t => forall decls, trans_global_decls _ = Some decls -> LazyFrontOk.pfrag decls (trans t) = true) X2) as hargs.
    apply All_app in hargs as [hpars hinds].
    pose proof (All2i_ready _ _ _ (All2i_impl X4 (fun i cd br x => (x, x.2.2.1.2)))) as hbrs.
    cbn [tred_erased_predicate Ast.pparams Ast.preturn Ast.pinvert option_default]. rw H3 H7 H11.
    rw !forallb_map. cbn [tred_erased_branch Ast.bbody].
    rw (All_forallb _ _ (All_impl hpars (fun a h => h _ H14))) (All_forallb _ _ (All_impl hinds (fun a h => h _ H14)))
      (All_forallb _ _ (All_impl hbrs (fun a h => h _ H14))). reflexivity.
  - (* proj *) cbn [trans]. rw pf_proj. exact H1.
  - (* fix *) rw tred_trans_fix pf_fix.
    assert (hlt : Nat.ltb n #|map tred_erased_def mfix| = true).
    { apply Nat.ltb_lt. rw length_map. apply nth_error_Some_length in H0. exact H0. }
    rw hlt /=. apply andb_true_intro. split.
    + apply forallb_forall. intros d' hd'. apply in_map_iff in hd' as [d [<- hd]]. cbn.
      apply In_nth_error in hd as [k hk]. destruct (wf_fixpoint_binder H2 hk) as [na e].
      rw tred_telescope_binder_trans e. reflexivity.
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact (All_mix X0 X2)|]. intros d [ht hb].
      cbn. specialize (ht _ H3). specialize (hb _ H3). cbn in ht, hb. rw (proj2 ht) (proj1 hb). reflexivity.
  - (* cofix *) rw tred_trans_cofix pf_cofix. destruct mfix as [|d0 mfix']; [destruct n; discriminate|].
    cbn [map]. change (forallb (fun d => LazyFrontOk.pfrag decls (TemplateBasicAst.dtype d) && LazyFrontOk.pfrag decls (TemplateBasicAst.dbody d))
      (map tred_erased_def (d0 :: mfix')) = true).
    rw forallb_map. apply All_forallb. eapply All_impl; [exact (All_mix X0 X2)|]. intros d [ht hb].
    cbn. specialize (ht _ H3). specialize (hb _ H3). cbn in ht, hb. rw (proj2 ht) (proj1 hb). reflexivity.
  - (* prim: literals are leaves, an array's components by induction *)
    match goal with h : primitive_typing_hyps ?T _ _ _ |- _ =>
      tryif unify T (@typing cf gc) then fail else destruct h end;
      cbn [trans trans_prim projT2]; try reflexivity.
    rw pf_array forallb_map. rewrite !andb_true_iff. repeat split; [apply All_forallb; eapply All_impl; [exact hvalue|]; cbn; intros x hx|..]; eauto.
  - (* cumul *) assumption.
Qed.

Definition lifts_inductives (Σ' Σ0 : global_env) : Prop :=
  forall ind md id, declared_inductive Σ' ind md id -> id.(ind_kelim) <> None -> declared_inductive Σ0 ind md id.

(** The environment the term is typed in need not be [Σ0]: it must only
    declare its eliminable inductives as [Σ0] does (the constructors' field
    let-bodies are typed in [arities_env], whose own block has no
    eliminator). *)
Theorem pfrag_trans_gen {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ0 : global_env_ext} (wfΣ0 : wf Σ0) {decls}
  (translated : trans_global_decls Σ0.1.(declarations) = Some decls) {Σ : global_env_ext} (wfΣ : wf Σ) Γ t A :
  typing Σ Γ t A -> lifts_inductives Σ.1 Σ0.1 -> LazyFrontOk.pfrag decls (trans t) = true.
Proof.
  intro h.
  set (P := fun (Σ : global_env_ext) (Γ : context) (t T : term) =>
    lifts_inductives Σ.1 Σ0.1 -> LazyFrontOk.pfrag decls (trans t) = true).
  set (Pj := fun (Σ : global_env_ext) (Γ : context) (j : judgment) =>
    lifts_inductives Σ.1 Σ0.1 ->
    option_default (fun t => LazyFrontOk.pfrag decls (trans t) = true) (j_term j) True /\
    LazyFrontOk.pfrag decls (trans (j_typ j)) = true).
  change (P Σ Γ t A).
  revert Σ wfΣ Γ t A h.
  apply (typing_ind_env P Pj (fun _ _ => unit)); subst P Pj; cbn beta; intros.
  1:{ destruct X as [htm [s [[_ hs] _]]]. split; [|exact (hs H)].
      destruct (j_term j); cbn in *; [exact (htm.2 H)|exact I]. }
  1: exact tt.
  all: try (cbn [trans]; first [apply pf_rel|apply pf_sort|apply pf_const]; fail).
  all: match goal with Ht : lifts_inductives _ _ |- _ =>
    repeat match goal with IH : lifts_inductives _ _ -> _ |- _ => specialize (IH Ht) end end.
  all: cbn [j_term j_typ option_default] in *.
  - (* prod *) cbn [trans]. rw pf_prod. match goal with H : _ /\ _ |- _ => rw (proj2 H) end. rw H1. reflexivity.
  - (* lambda *) cbn [trans]. rw pf_lambda. match goal with H : _ /\ _ |- _ => rw (proj2 H) end. rw H2. reflexivity.
  - (* let *) cbn [trans]. rw pf_letin. match goal with H : _ /\ _ |- _ => rw (proj1 H) (proj2 H) end. rw H2. reflexivity.
  - (* app *) cbn [trans]. apply pfrag_mkApps_intro; [exact H2|constructor; [exact H3|constructor]].
  - (* ind *) cbn [trans]. apply pfrag_mkApps_intro; [apply pf_ind|].
    apply Forall_map. apply All_Forall.
    exact (All_impl (ctx_inst_ready (Q := fun t => lifts_inductives _ Σ0.1 -> LazyFrontOk.pfrag decls (trans t) = true) X0) (fun a h => h H1)).
  - (* construct *) cbn [trans]. apply pfrag_mkApps_intro; [apply pf_construct|].
    apply Forall_map. apply All_Forall.
    exact (All_impl (ctx_inst_ready (Q := fun t => lifts_inductives _ Σ0.1 -> LazyFrontOk.pfrag decls (trans t) = true) X0) (fun a h => h H1)).
  - (* case *) rw tred_trans_case pf_case. assert (hk : ind_kelim idecl <> None) by (intros e; rw e in H5; discriminate H5).
    rw (case_ready_typed wfΣ0 (StagedAgree.agree_trans translated) ci p brs mdecl idecl (H14 _ _ _ isdecl hk) hk H1 H9).
    pose proof (ctx_inst_ready (Q := fun t => lifts_inductives _ Σ0.1 -> LazyFrontOk.pfrag decls (trans t) = true) X2) as hargs.
    apply All_app in hargs as [hpars hinds].
    pose proof (All2i_ready _ _ _ (All2i_impl X4 (fun i cd br x => (x, x.2.2.1.2)))) as hbrs.
    cbn [tred_erased_predicate Ast.pparams Ast.preturn Ast.pinvert option_default]. rw H3 H7 H11.
    rw !forallb_map. cbn [tred_erased_branch Ast.bbody].
    rw (All_forallb _ _ (All_impl hpars (fun a h => h H14))) (All_forallb _ _ (All_impl hinds (fun a h => h H14)))
      (All_forallb _ _ (All_impl hbrs (fun a h => h H14))). reflexivity.
  - (* proj *) cbn [trans]. rw pf_proj. exact H1.
  - (* fix *) rw tred_trans_fix pf_fix.
    assert (hlt : Nat.ltb n #|map tred_erased_def mfix| = true).
    { apply Nat.ltb_lt. rw length_map. apply nth_error_Some_length in H0. exact H0. }
    rw hlt /=. apply andb_true_intro. split.
    + apply forallb_forall. intros d' hd'. apply in_map_iff in hd' as [d [<- hd]]. cbn.
      apply In_nth_error in hd as [k hk]. destruct (wf_fixpoint_binder H2 hk) as [na e].
      rw tred_telescope_binder_trans e. reflexivity.
    + rw forallb_map. apply All_forallb. eapply All_impl; [exact (All_mix X0 X2)|]. intros d [ht hb].
      cbn. specialize (ht H3). specialize (hb H3). cbn in ht, hb. rw (proj2 ht) (proj1 hb). reflexivity.
  - (* cofix *) rw tred_trans_cofix pf_cofix. destruct mfix as [|d0 mfix']; [destruct n; discriminate|].
    cbn [map]. change (forallb (fun d => LazyFrontOk.pfrag decls (TemplateBasicAst.dtype d) && LazyFrontOk.pfrag decls (TemplateBasicAst.dbody d))
      (map tred_erased_def (d0 :: mfix')) = true).
    rw forallb_map. apply All_forallb. eapply All_impl; [exact (All_mix X0 X2)|]. intros d [ht hb].
    cbn. specialize (ht H3). specialize (hb H3). cbn in ht, hb. rw (proj2 ht) (proj1 hb). reflexivity.
  - (* prim: literals are leaves, an array's components by induction *)
    match goal with h : primitive_typing_hyps ?T _ _ _ |- _ =>
      tryif unify T (@typing cf gc) then fail else destruct h end;
      cbn [trans trans_prim projT2]; try reflexivity.
    rw pf_array forallb_map. rewrite !andb_true_iff. repeat split; [apply All_forallb; eapply All_impl; [exact hvalue|]; cbn; intros x hx|..]; eauto.
  - (* cumul *) assumption.
Qed.

End PfragTrans.

(** R1 (WP-D2's statement). *)
Corollary pfrag_typed {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls) :
  forall φ Γ t A, typing (Σ.1, φ) Γ t A -> LazyFrontOk.pfrag decls (trans t) = true.
Proof.
  intros φ Γ t A h.
  refine (pfrag_trans_gen (Σ0 := (StagedAgree.agree_prefix_global translated, φ))
    (StagedAgree.agree_prefix_wf wfΣ translated) (StagedAgree.agree_prefix_translated translated)
    (Σ := (Σ.1, φ)) wfΣ Γ t A h _).
  intros ind md id d k. exact (StagedAgree.agree_prefix_inductive translated ind md id d (inl k)).
Qed.

(** [pfrag_trans]'s argument order, under the agreement. *)
Corollary pfrag_agree {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) Γ t A :
  typing Σ Γ t A -> forall decls, StagedAgree.env_agree Σ.1.(declarations) decls ->
  LazyFrontOk.pfrag decls (trans t) = true.
Proof. intros h decls translated. destruct Σ as [Σ1 φ]. exact (pfrag_typed wfΣ translated φ Γ t A h). Qed.

(** ** (2b) The constructors' field let-bodies (WP-D2's [HR1a])

    They are typed in [arities_env] of the prefix that declares the block
    (well formed: [wf_arities_env]); that environment declares the
    eliminable inductives of [Σ] only (the block's own arities have no
    eliminator), so [pfrag_trans_gen] applies. *)

Section Cargs.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}.

Lemma find_inductive_decl {univs retro Σd kn md} :
  on_global_decls (lift_typing typing) univs retro Σd -> In (kn, InductiveDecl md) Σd ->
  ∥ ∑ Σpre, (forall x, In x Σpre -> In x Σd) × on_global_decls (lift_typing typing) univs retro Σpre ×
    on_global_decls_data (lift_typing typing) univs retro Σpre kn (InductiveDecl md) ∥.
Proof.
  induction 1 as [|Σd kn' d ond IH dat]; intros hin; [destruct hin|].
  destruct hin as [e|hin'].
  - injection e as -> ->. constructor. exists Σd. split; [intros x hx; right; exact hx|]. split; assumption.
  - destruct (IH hin') as [[Σpre [hsub [o1 o2]]]]. constructor. exists Σpre.
    split; [intros x hx; right; exact (hsub x hx)|]. split; assumption.
Qed.

Lemma sorts_local_ctx_let {Σa : global_env_ext} {Γ0} : forall pre d post us b,
  sorts_local_ctx (lift_typing typing) Σa Γ0 (pre ++ d :: post) us -> decl_body d = Some b ->
  ∑ Γ' T, typing Σa Γ' b T.
Proof.
  induction pre as [|d0 pre IH]; intros d post us b h e.
  - destruct d as [na [b'|] ty s]; cbn in e; [|discriminate]. injection e as ->.
    cbn in h. destruct h as [_ hj]. eexists _, _. exact hj.1.
  - destruct d0 as [na [b'|] ty s]; cbn in h.
    + exact (IH _ _ _ _ h.1 e).
    + destruct us as [|u us]; [destruct h|]. exact (IH _ _ _ _ h.1 e).
Qed.

Theorem pfrag_cargs {Σ : global_env_ext} (wfΣ : wf Σ) {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls) :
  forall ind md id cd pre d post b, declared_inductive Σ.1 ind md id -> In cd id.(ind_ctors) ->
  cstr_args cd = pre ++ d :: post -> decl_body d = Some b -> LazyFrontOk.pfrag decls (trans b) = true.
Proof.
  intros ind md id cd pre d post b hdecl hcd eargs eb.
  assert (inhabited : id.(ind_ctors) <> []) by (intros e; rw e in hcd; destruct hcd).
  destruct (StagedAgree.agree_prefix_inductive translated ind md id hdecl (inr inhabited)) as [hmd hid].
  pose proof (wfΣ0 := StagedAgree.agree_prefix_wf wfΣ translated).
  destruct wfΣ0 as [hu hdecls] eqn:EwfΣ.
  destruct (find_inductive_decl hdecls hmd) as [[Σpre [hsub [opre dat]]]].
  pose proof (kn_fresh _ _ _ _ _ _ dat) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ dat) as hudecl.
  pose proof (on_global_decl_d _ _ _ _ _ _ dat) as hon.
  cbn in hon.
  set (Σp := (mk_global_env (universes Σ.1) Σpre (retroknowledge Σ.1), ind_universes md)) in *.
  pose proof (wf_arities_env (kn := inductive_mind ind) hu opre hfresh hudecl hon) as wfar.
  pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives hon) hid) as hbody.
  pose proof (onConstructors hbody) as hctors.
  apply In_nth_error in hcd as [k hk].
  destruct (All2_nth_error_Some _ _ hctors hk) as [cu [_ honc]].
  pose proof (on_cargs honc) as hargs. rw eargs in hargs.
  destruct (sorts_local_ctx_let _ _ _ _ _ hargs eb) as [Γ' [T hb]].
  refine (pfrag_trans_gen (Σ0 := (StagedAgree.agree_prefix_global translated, Σ.2))
    (StagedAgree.agree_prefix_wf wfΣ translated) (StagedAgree.agree_prefix_translated translated) wfar Γ' b T hb _).
  intros ind' md' id' [hmd' hid'] hk'. cbn in hmd'. destruct hmd' as [e|hin].
  - injection e as e1 e2. subst md'. exfalso. apply hk'. cbn in hid'.
    rw nth_error_map in hid'. destruct (nth_error (ind_bodies md) (inductive_ind ind')) as [o|]; cbn in hid'; [|discriminate].
    injection hid' as <-. reflexivity.
  - split; [exact (hsub _ hin)|exact hid'].
Qed.

End Cargs.
