(* Distributed under the terms of the MIT license. *)
(** * ValueTreeRoot.v — urp-u7root: the root assembly of the domain induction (WP-U7f3c)

    [LAZY_URP_NOFUEL.md] §2.9 (3), §3 WP-U7f3c/U7f4.  Gate [lazy/gates/WP-urp-u7root.md].

    §1 The op facts of [ValueTreeDomain]'s interface at [wit := ValueTreeGood.gwit Q], each the
       Iface's own [H_*_spec] text instantiated (no copy), from the [ValueTreeGood*] theorems
       under the op-side premises ([HS], [hInjA], [snA], [refuel Q], [vp_delta Q = false],
       [sn : SN Σ]); the verdict facts from [ValueTreeVerdict.vtypes_lazy]/[vcompare_lazy]
       ([hNorm]).
    §2 The root: the loaded values ([ValueTreeGoodUnfold.load_gwit]: [refuel Q], [gwit]s of the
       goals) give the top [Dcompare]'s invariant and [Ext] ([ValueTreeDomain.top_compare]), hence
       its domain ([compare_call_dom]); with the load's domain
       ([ValueTableSN.load_domain_typed]) the fuel-free lazy comparison is DEFINED on every typed
       problem ([value_compare_p_lazy_total]).
    §3 The engine statement U7f4 consumes: [lazy_verdicts : partial_engine_verdicts
       lazy_engine_assumptions value_compare_p_lazy], [lazy_engine_assumptions] the §2.7 (iv) shape
       [forall φ, ∥SN (Σ.1, φ)∥ /\ ∥Property1 (Σ.1, φ)∥]; the verdict half is
       [ValueTreeLazy.template_direct_verdict_p_lazy]. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionAgreements TemplateConversionFoundations
  TemplateDirectConversionModel.
From IL2 Require ILLazyMachine.
From MetaRocq.Lazy Require EngineSpec Red1aK PartialLazy ValueCall ValueDriverTree ValueTreeEngine VGInstance VGReduct
  ValueTreeDomain ValueTreeVerdict ValueTreeGood ValueTreeGoodOps ValueTreeGoodInject ValueTreeGoodDcons
  ValueTreeGoodUnfold ValueTreeGoodView ValueTreeGoodViewExact ValueTreeGoodPlugX ValueTableSN ValueTreeLazy
  ValueDirectModel TemplateSyntacticShortcut ValueTree ValueInstance ValueTreeEager.
From Partial Require Import Partial.

Set Default Goal Selector "!".
Import ListNotations.

(** ** 1. The op facts at [wit := gwit Q] *)

Section Ops.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hInjA : forall φ, ∥ Property1 (Σ.1, φ) ∥.
Hypothesis snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Variable Q : VGInstance.vprog.
Hypothesis Hrf : ValueTreeVerdict.refuel Q.
(** The instance (WP-urp-u7f4): the lazy one ([vp_delta Q = false]) or the eager one ([Q] an eager
    program, read as a [VGInstance] program at δ on, with [erefuel]). *)
Hypothesis Hinst : VGInstance.vp_delta Q = false \/
  exists Pe, Q = ValueTree.to_vg Pe /\ ValueTreeVerdict.erefuel Pe.
Hypothesis sn : EngineSpec.SN Σ.
Hypothesis hNorm : TypingCertificates.DeepNormalizationIn Σ.
Local Abbreviation gw := (ValueTreeGood.gwit (Σ := Σ) (declarations := declarations) Q).

Theorem H_whnf_ok : ValueTreeDomain.H_whnf_spec (Σ := Σ) Q gw.
Proof.
  intros Γ v r h. destruct (ValueTreeGood.H_whnf_ok_g HS hInjA snA Q Hrf sn Γ v r h) as [D R].
  split; [exact D|]. intros w hw. exact (proj1 (R w hw)).
Qed.

Theorem H_view_ok : ValueTreeDomain.H_view_spec (Σ := Σ) (declarations := declarations) Q gw.
Proof. exact (ValueTreeGoodViewExact.H_view_ok_g HS hInjA snA Q Hrf sn hNorm). Qed.

Theorem H_wit_lift_ok : ValueTreeDomain.H_wit_lift_spec (Σ := Σ) gw.
Proof. exact (ValueTreeGood.H_wit_lift_ok_g HS Q). Qed.

Theorem H_fresh_ok : ValueTreeDomain.H_fresh_spec (Σ := Σ) (declarations := declarations) Q gw.
Proof. exact (ValueTreeGood.H_fresh_ok_g Q). Qed.

Theorem H_unfold1_ok : ValueTreeDomain.H_unfold1_spec (Σ := Σ) Q gw.
Proof.
  destruct Hinst as [Hdl|(Pe & -> & _)].
  - exact (ValueTreeGoodUnfold.H_unfold1_ok_g HS hInjA snA Q Hrf Hdl sn).
  - exact (ValueTreeGoodUnfold.H_unfold1_ok_e (ValueTree.to_vg Pe) _ eq_refl).
Qed.

Theorem H_bare_ok : ValueTreeDomain.H_bare_spec Q gw.
Proof. exact (ValueTreeGoodUnfold.H_bare_ok_g Q). Qed.

Theorem H_apply_ok : ValueTreeDomain.H_apply_spec (Σ := Σ) Q gw.
Proof.
  intros Γ f args A v vs ht hv hvs.
  exact (ValueTreeGood.H_apply_ok_g HS hInjA snA hNorm Q Hrf sn Γ f args A v vs ht hv hvs).
Qed.

Theorem H_plug_ok : ValueTreeDomain.H_plug_spec (Σ := Σ) (declarations := declarations) Q gw.
Proof. exact (ValueTreeGoodPlugX.H_plug_ok_g' HS hInjA snA Q Hrf hNorm sn). Qed.

Theorem H_inject_ok : ValueTreeDomain.H_inject_spec (Σ := Σ) (declarations := declarations) Q gw.
Proof. exact (ValueTreeGoodInject.H_inject_ok_g HS hInjA snA Q Hrf hNorm sn). Qed.

Theorem H_dinject_ok : ValueTreeDomain.H_dinject_spec (Σ := Σ) (declarations := declarations) Q gw.
Proof. exact (ValueTreeGoodInject.H_dinject_ok_g_any HS hInjA snA Q Hrf hNorm sn). Qed.

Theorem H_tele_ok : ValueTreeDomain.H_tele_spec Q gw.
Proof. exact (ValueTreeGoodOps.H_tele_ok_g Q Hrf). Qed.

Theorem H_dconst_ok : ValueTreeDomain.H_dconst_spec Q gw.
Proof. exact (ValueTreeGoodOps.H_dconst_ok_g Q Hrf). Qed.

Theorem H_dproj_ok : ValueTreeDomain.H_dproj_spec Q gw.
Proof. exact (ValueTreeGoodOps.H_dproj_ok_g Q Hrf). Qed.

Theorem H_dcons_ok : ValueTreeDomain.H_dcons_spec Q gw.
Proof. exact (ValueTreeGoodDcons.H_dcons_ok_g Q Hrf). Qed.

Theorem H_handle_ok : ValueTreeDomain.H_handle_spec Q gw.
Proof. exact (ValueTreeGoodView.H_handle_ok_g Q Hrf). Qed.

Hypothesis hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ.
Hypothesis snk : Red1aK.SN_k Σ.
Context {hH : LazyHeads Σ}.
Local Abbreviation universes := (TemplateConversion.template_universes Σ).

Theorem H_vtypes_ok oracle : ValueTreeDomain.H_vtypes_spec (Σ := Σ) (declarations := declarations) Q gw universes oracle.
Proof.
  apply (ValueTreeDomain.H_vtypes_sub Q gw _ (ValueTreeGood.gwit_rwit Q) universes oracle).
  destruct Hinst as [Hdl|(Pe & -> & He)].
  - exact (ValueTreeVerdict.vtypes_lazy HS hNorm Q Hrf Hdl oracle).
  - exact (ValueTreeVerdict.vtypes_eager HS hNorm Pe He oracle).
Qed.

Theorem H_vcompare_ok oracle : ValueTreeDomain.H_vcompare_spec (Σ := Σ) (declarations := declarations) Q gw universes oracle.
Proof.
  apply (ValueTreeDomain.H_vcompare_sub Q gw _ (ValueTreeGood.gwit_rwit Q) universes oracle).
  destruct Hinst as [Hdl|(Pe & -> & He)].
  - exact (ValueTreeVerdict.vcompare_lazy HS hNorm Q Hrf Hdl oracle).
  - exact (ValueTreeVerdict.vcompare_eager HS hNorm Pe He oracle).
Qed.

Lemma hU_ok : forall u u', universes.(TemplateConversion.template_instance_compare) u u' = Some true ->
  PCUICEquality.cmp_universe_instance (compare_universe Σ Conv) u u'.
Proof. exact TemplateConversionAgreements.TemplateConversionGlobalPositive.template_constraint_instance_accepts. Qed.

(** The domain induction at [wit := gwit Q]: every invariant call is defined, with its post-condition. *)
Theorem dr_total_g oracle m c g Γ E :
  ValueTreeTotal.InvT (ValueTreeDomain.wfΣ HS) hNorm (ValueTreeDomain.hInj HS) hComparison snk gw
    (ValueTreeDomain.case_below (Σ := Σ) (declarations := declarations) Q gw)
    (ValueTreeDomain.blk_below (Σ := Σ) Q gw) (ValueTreeDomain.case_lets Q) m c g Γ E ->
  ValueTreeDomain.Ext (Σ := Σ) (declarations := declarations) Q gw c Γ ->
  PartialLazy.domain ValueTreeEngine.ebody (ValueCall.Cdr universes oracle m (ValueCall.strip_lazy Q) c) /\
  forall v, PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cdr universes oracle m (ValueCall.strip_lazy Q) c) v ->
    ValueTreeDomain.PostC (Σ := Σ) Q gw c Γ v.
Proof.
  exact (ValueTreeDomain.dr_total HS snk hNorm hComparison Q gw (ValueTreeGood.gwit_rwit Q) (ValueTreeGood.gwit_retype Q)
    H_whnf_ok H_view_ok H_wit_lift_ok H_fresh_ok H_unfold1_ok H_bare_ok H_apply_ok H_plug_ok
    H_inject_ok H_dinject_ok universes oracle (H_vtypes_ok oracle) (H_vcompare_ok oracle)
    H_dconst_ok H_tele_ok H_handle_ok H_dproj_ok H_dcons_ok hU_ok m c g Γ E).
Qed.

(** The top call at [wit := gwit Q] ([ValueTreeDomain.top_compare]). *)
Theorem top_compare_g oracle Γv Γ vA s vt vu rA sA rt ru :
  ValueTreeDomain.ctx_rel (Σ := Σ) (declarations := declarations) Q gw Γv Γ ->
  gw Γ vA rA -> typing Σ Γ rA (tSort sA) -> Sort.is_sprop s = Sort.is_sprop sA ->
  gw Γ vt rt -> gw Γ vu ru -> typing Σ Γ rt rA -> typing Σ Γ ru rA ->
  PartialLazy.domain ValueTreeEngine.ebody (ValueCall.Cdr universes oracle true (ValueCall.strip_lazy Q) (ValueCall.Dcompare Γv vA s vt vu)) /\
  forall v, PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cdr universes oracle true (ValueCall.strip_lazy Q) (ValueCall.Dcompare Γv vA s vt vu)) v ->
    ValueTreeDomain.PostC (Σ := Σ) Q gw (ValueCall.Dcompare Γv vA s vt vu) Γ v.
Proof.
  exact (ValueTreeDomain.top_compare HS snk hNorm hComparison Q gw (ValueTreeGood.gwit_rwit Q) (ValueTreeGood.gwit_retype Q)
    H_whnf_ok H_view_ok H_wit_lift_ok H_fresh_ok H_unfold1_ok H_bare_ok H_apply_ok H_plug_ok
    H_inject_ok H_dinject_ok universes oracle (H_vtypes_ok oracle) (H_vcompare_ok oracle)
    H_dconst_ok H_tele_ok H_handle_ok H_dproj_ok H_dcons_ok hU_ok Γv Γ vA s vt vu rA sA rt ru).
Qed.

End Ops.

(** ** 2. The root *)

Lemma trans_mapi_types (Γ : context) k :
  mapi_rec (fun j d => Ast.lift (S j) 0 d.(TemplateBasicAst.decl_type)) (trans_local Γ) k =
  map trans (mapi_rec (fun j d => lift (S j) 0 d.(decl_type)) Γ k).
Proof.
  induction Γ as [|d Γ ih] in k |- *; cbn; [reflexivity|].
  rewrite ih, TemplateConversionFoundations.TemplateConversionTranslation.trans_lift. reflexivity.
Qed.

(** [ValueDriverVerdict.trans_value_goals] (stated there inside the fuelled functor). *)
Lemma trans_value_goals Γ A t u :
  ValueDriverTree.value_goals (trans_local Γ) (trans A) (trans t) (trans u) =
  map trans (A :: t :: u :: mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ).
Proof. unfold ValueDriverTree.value_goals, mapi. cbn [map]. rewrite trans_mapi_types. reflexivity. Qed.

Section Root.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hNorm : TypingCertificates.DeepNormalizationIn Σ.
Hypothesis hInjA : forall φ, ∥ Property1 (Σ.1, φ) ∥.
Hypothesis snA : forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥.
Hypothesis sn : EngineSpec.SN Σ.
Hypothesis hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ.
Hypothesis snk : Red1aK.SN_k Σ.
Context {hH : LazyHeads Σ}.
Local Abbreviation universes := (TemplateConversion.template_universes Σ).

Lemma hyps_typed_rec (Γ l : context) k :
  (forall i d, nth_error l i = Some d -> ∑ A, typing Σ Γ (lift (S (k + i)) 0 d.(decl_type)) A) ->
  ∑ As, All2 (fun t A => typing Σ Γ t A) (mapi_rec (fun j d => lift (S j) 0 d.(decl_type)) l k) As.
Proof.
  induction l as [|d l ih] in k |- *; intro typed.
  - exists []. constructor.
  - destruct (typed 0 d eq_refl) as [A0 t0]. rewrite Nat.add_0_r in t0.
    destruct (ih (S k)) as [As all].
    { intros i e found. destruct (typed (S i) e found) as [A1 t1].
      exists A1. rewrite (Nat.add_succ_r k i) in t1. exact t1. }
    exists (A0 :: As). cbn. constructor; [exact t0|exact all].
Qed.

Lemma hyps_typed (Γ : context) (wf : wf_local Σ Γ) :
  ∑ As, All2 (fun t A => typing Σ Γ t A) (mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ) As.
Proof.
  apply hyps_typed_rec. intros i d found.
  destruct (annotated_typing_boundary (wfΣ := fst HS) (type_Rel Σ Γ i d wf found)) as [s typed].
  exists (tSort s). exact typed.
Qed.

(** A loaded witness, convertible to the goal [t] (at some type), is convertible to it at any type of [t]. *)
Lemma conv_at {Γ r t B T} : cumulSpec0 typing Σ Γ Conv r t B -> typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t r T.
Proof. intros c ht. exact (PCUICAlphaAdmissible.conv_retarget (wfΣ := fst HS) (cumul_Sym _ _ _ Conv _ _ _ c) ht). Qed.

Lemma Forall2_nth' {X Y} (R : X -> Y -> Prop) l l' i a b :
  Forall2 R l l' -> nth_error l i = Some a -> nth_error l' i = Some b -> R a b.
Proof.
  intro all. induction all in i |- *; destruct i; cbn; try discriminate.
  - intros e1 e2. injection e1 as <-. injection e2 as <-. assumption.
  - apply IHall.
Qed.

(** The top call of a loaded problem is defined: [load_gwit] gives [refuel Q] and the goals'
    [gwit]s, which are the top [Dcompare]'s invariant and [Ext] ([top_compare_g]). *)
(** [erefuel] reads the program's strip only. *)
Lemma erefuel_strip {Pe Pe'} : ValueCall.strip_eager Pe = ValueCall.strip_eager Pe' ->
  ValueTreeVerdict.erefuel Pe' -> ValueTreeVerdict.erefuel Pe.
Proof.
  intros E H N0. destruct (H N0) as (P' & h1 & h2 & h3). exists P'. split; [exact h1|]. split; [|exact h3].
  rewrite h2. symmetry. exact E.
Qed.

Theorem compare_call_dom delta oracle Γ A s t u P vs :
  typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
  PartialLazy.graph ValueTreeEngine.ebody (ValueCall.Cload delta declarations (trans_local Γ)
    (ValueDriverTree.value_goals (trans_local Γ) (trans A) (trans t) (trans u))) (Some (P, vs)) ->
  exists vA vt vu hyps, vs = vA :: vt :: vu :: hyps /\
    PartialLazy.domain ValueTreeEngine.ebody (ValueCall.Cdr universes oracle true P (ValueCall.Dcompare hyps vA s vt vu)).
Proof.
  intros sorted left right h. pose proof HS as (wfΣ & hInj & translated).
  rewrite trans_value_goals in h.
  pose proof (wfΓ := typing_wf_local left).
  destruct (hyps_typed Γ wfΓ) as [As typedH].
  destruct (ValueTreeGoodUnfold.load_gwit HS sn delta Γ _ (tSort s :: A :: A :: As) P vs wfΓ
     (All2_cons sorted (All2_cons left (All2_cons right typedH))) h) as (Q & EP & Hdl & Hpe & Hrf & Hc & Hw).
  assert (Hinst : VGInstance.vp_delta Q = false \/ exists Pe, Q = ValueTree.to_vg Pe /\ ValueTreeVerdict.erefuel Pe).
  { destruct delta; [right|left; exact Hdl].
    destruct (Hpe eq_refl) as (Pe & EQ). destruct (ValueTreeVerdict.erefuel_of_load _ _ _ _ _ h) as (Pe' & E' & R').
    exists Pe. split; [exact EQ|]. apply (erefuel_strip (Pe' := Pe')); [|exact R'].
    rewrite E', <- EP, EQ. reflexivity. }
  subst P.
  inversion Hw as [|vA ? vs1 ? HA Hw1]; subst. inversion Hw1 as [|vt ? vs2 ? Ht Hw2]; subst.
  inversion Hw2 as [|vu ? hyps ? Hu Hw3]; subst.
  exists vA, vt, vu, hyps. split; [reflexivity|].
  destruct HA as (rA & wA & [(BA & cA)]). destruct Ht as (rt & wt & [(Bt & ct)]). destruct Hu as (ru & wu & [(Bu & cu)]).
  pose proof (cA' := conv_at cA sorted).
  pose proof (tA := (cumul_typing wfΣ _ Conv _ _ _ cA').2).
  pose proof (tt := type_Cumul _ _ _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ (conv_at ct left)).2 tA cA').
  pose proof (tu := type_Cumul _ _ _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ (conv_at cu right)).2 tA cA').
  refine (proj1 (top_compare_g HS hInjA snA Q Hrf Hinst sn hNorm hComparison snk oracle hyps Γ vA s vt vu rA s rt ru _ wA tA eq_refl
    wt wu tt tu)).
  split; [rewrite (Forall2_length Hw3), mapi_length; reflexivity|]. split; [exact Hc|]. split; [constructor; exact wfΓ|].
  intros i v decl e1 e2.
  assert (Ei : nth_error (mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ) i = Some (lift0 (S i) decl.(decl_type)))
    by (rewrite nth_error_mapi, e2; reflexivity).
  destruct (Forall2_nth' _ _ _ _ _ _ Hw3 e1 Ei) as (r & wr & [(B & cr)]).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) (type_Rel Σ Γ i decl wfΓ e2)) as [s0 typed].
  exists r, s0. split; [exact wr|]. constructor. exact (conv_at cr typed).
Qed.

(** The fuel-free comparison, at either instance, is defined on every typed problem. *)
Theorem value_compare_pw_total delta Γ A s t u :
  typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
  exists result, ValueTreeEngine.value_compare_pw delta ValueDirectModel.kernel_oracle declarations universes
    (trans_local Γ) (trans A) s (trans t) (trans u) ↦ result.
Proof.
  intros sorted left right. pose proof HS as (wfΣ & hInj & translated).
  unfold ValueTreeEngine.value_compare_pw.
  destruct (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s (trans t) (trans u));
    [exists (Some true); apply hasdef_ret|].
  destruct (Sort.is_sprop s); [exists (Some true); apply hasdef_ret|].
  pose proof (wfΓ := typing_wf_local left).
  destruct (hyps_typed Γ wfΓ) as [As typedH].
  pose proof (DL := ValueTableSN.load_domain_typed wfΣ hInjA snA translated delta Γ _ (tSort s :: A :: A :: As) wfΓ
     (All2_cons sorted (All2_cons left (All2_cons right typedH)))).
  rewrite <- trans_value_goals in DL.
  set (cl := ValueCall.Cload delta declarations (trans_local Γ) (ValueDriverTree.value_goals (trans_local Γ) (trans A) (trans t) (trans u))) in *.
  pose proof (GL := PartialLazy.computational_pfix_fast_graph ValueTreeEngine.ebody ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast cl DL).
  set (r := value (PartialLazy.computational_pfix_fast ValueTreeEngine.ebody ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast cl) DL) in GL.
  pose proof (HL := proj1 (PartialLazy.computational_pfix_fast_graph_iff ValueTreeEngine.ebody ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast cl r) GL).
  destruct r as [[P vs]|] eqn:Er.
  - destruct (compare_call_dom delta ValueDirectModel.kernel_oracle Γ A s t u P vs sorted left right GL)
      as (vA & vt & vu & hyps & -> & DC).
    set (cc := ValueCall.Cdr universes ValueDirectModel.kernel_oracle true P (ValueCall.Dcompare hyps vA s vt vu)) in *.
    pose proof (GC := PartialLazy.computational_pfix_fast_graph ValueTreeEngine.ebody ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast cc DC).
    exists (value (PartialLazy.computational_pfix_fast ValueTreeEngine.ebody ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast cc) DC).
    eapply hasdef_bind; [exact HL|].
    exact (proj1 (PartialLazy.computational_pfix_fast_graph_iff ValueTreeEngine.ebody ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast cc _) GC).
  - exists None. eapply hasdef_bind; [exact HL|]. apply hasdef_ret.
Qed.

(** The fuel-free lazy comparison is defined on every typed problem. *)
Theorem value_compare_p_lazy_total Γ A s t u :
  typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
  exists result, ValueTreeEngine.value_compare_p_lazy declarations universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ result.
Proof. exact (value_compare_pw_total false Γ A s t u). Qed.

(** The fuel-free eager comparison is defined on every typed problem. *)
Theorem value_compare_p_eager_total Γ A s t u :
  typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
  exists result, ValueTreeEngine.value_compare_p_eager declarations universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ result.
Proof. exact (value_compare_pw_total true Γ A s t u). Qed.

End Root.

(** ** 3. The engine statement (U7f4)

    The fuel-free lazy engine's assumptions (LAZY_URP_NOFUEL §2.7 (iv)): strong normalisation and
    [Property1] at every universe context of the environment.  Its verdicts in U3's
    [partial_engine_verdicts] shape: definedness ([value_compare_p_lazy_total]) and the verdict of
    every answer ([ValueTreeLazy.template_direct_verdict_p_lazy]). *)
Definition lazy_engine_assumptions : ValueDirectModel.engine_assumption :=
  fun cf gc Σ => @Red1aK.sn_k_assumptions cf gc Σ /\ ∥ @GuardRed1Stable cf gc ∥.

(** The assumptions at the problem's own universe context: [SN_k], and [SN] at every one ([SN_k_SN]). *)
Lemma engine_assumptions_split {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} :
  lazy_engine_assumptions cf gc Σ ->
  (forall φ, ∥ EngineSpec.SN (Σ.1, φ) ∥) * (forall φ, ∥ Property1 (Σ.1, φ) ∥) * ∥ EngineSpec.SN Σ ∥ * ∥ Red1aK.SN_k Σ ∥.
Proof.
  intros [assumed _]. split; [split; [split|]|].
  - exact (Red1aK.sn_k_assumptions_sn assumed).
  - intros φ; exact (proj2 (assumed φ)).
  - destruct Σ as [Σ1 φ]. exact (Red1aK.sn_k_assumptions_sn assumed φ).
  - destruct Σ as [Σ1 φ]. exact (proj1 (assumed φ)).
Qed.

(** Under the engines' agreement ([StagedAgree.env_agree]: also a staged environment). *)
Theorem lazy_verdicts_lazy : ValueDirectModel.lazy_engine_verdicts lazy_engine_assumptions ValueTreeEngine.value_compare_p_lazy.
Proof.
  intros cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated Γ A s t u sorted left right.
  pose proof (Build_LazyHeads _ _ _ (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison)) as hH.
  destruct (engine_assumptions_split assumed) as [[[snA hInjA] [sn]] [snk]].
  destruct (value_compare_p_lazy_total (wfΣ, (hInj, translated)) hNorm hInjA snA sn hComparison snk Γ A s t u sorted left right)
    as [result computed].
  exists result. split; [exact computed|]. intros answer ->.
  exact (ValueTreeLazy.template_direct_verdict_p_lazy wfΣ hInj hNorm hComparison translated sorted left right computed).
Qed.

(** The guard stability is the second component of the assumptions.  (PR #8: the engine takes the
    quotient steps itself, WP-Q Q4; no decline.) *)
Theorem lazy_verdicts_agree : ValueDirectModel.agree_engine_verdicts lazy_engine_assumptions
  ValueTreeEngine.value_compare_p_lazy.
Proof. exact (ValueDirectModel.lazy_agree_verdicts _ _ (fun _ _ _ a => proj2 a) lazy_verdicts_lazy). Qed.

Theorem lazy_verdicts : ValueDirectModel.partial_engine_verdicts lazy_engine_assumptions
  ValueTreeEngine.value_compare_p_lazy.
Proof. exact (ValueDirectModel.agree_completed_verdicts _ _ lazy_verdicts_agree). Qed.

(** The staged calls (constructor types of an inductive block): the same engine on the completed
    declarations below the pending block. *)
Theorem staged_lazy_verdicts : ValueDirectModel.staged_partial_engine_verdicts lazy_engine_assumptions
  (ValueDirectModel.staged_view_comparator ValueTreeEngine.value_compare_p_lazy).
Proof. exact (ValueDirectModel.agree_staged_verdicts _ _ lazy_verdicts_agree). Qed.

(** The eager engine's verdicts, under the SAME assumptions ([lazy_engine_assumptions]: one definition
    for both fuel-free engines). *)
(** Under the engines' agreement ([StagedAgree.env_agree]: also a staged environment). *)
Theorem eager_verdicts_lazy : ValueDirectModel.lazy_engine_verdicts lazy_engine_assumptions ValueTreeEngine.value_compare_p_eager.
Proof.
  intros cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated Γ A s t u sorted left right.
  pose proof (Build_LazyHeads _ _ _ (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison)) as hH.
  destruct (engine_assumptions_split assumed) as [[[snA hInjA] [sn]] [snk]].
  destruct (value_compare_p_eager_total (wfΣ, (hInj, translated)) hNorm hInjA snA sn hComparison snk Γ A s t u sorted left right)
    as [result computed].
  exists result. split; [exact computed|]. intros answer ->.
  exact (ValueTreeEager.template_direct_verdict_p_eager wfΣ hInj hNorm hComparison translated sorted left right computed).
Qed.

(** The guard stability is the second component of the assumptions.  (PR #8: the engine takes the
    quotient steps itself, WP-Q Q4; no decline.) *)
Theorem eager_verdicts_agree : ValueDirectModel.agree_engine_verdicts lazy_engine_assumptions
  ValueTreeEngine.value_compare_p_eager.
Proof. exact (ValueDirectModel.lazy_agree_verdicts _ _ (fun _ _ _ a => proj2 a) eager_verdicts_lazy). Qed.

Theorem eager_verdicts : ValueDirectModel.partial_engine_verdicts lazy_engine_assumptions
  ValueTreeEngine.value_compare_p_eager.
Proof. exact (ValueDirectModel.agree_completed_verdicts _ _ eager_verdicts_agree). Qed.

(** The staged calls (constructor types of an inductive block): the same engine on the completed
    declarations below the pending block. *)
Theorem staged_eager_verdicts : ValueDirectModel.staged_partial_engine_verdicts lazy_engine_assumptions
  (ValueDirectModel.staged_view_comparator ValueTreeEngine.value_compare_p_eager).
Proof. exact (ValueDirectModel.agree_staged_verdicts _ _ eager_verdicts_agree). Qed.
