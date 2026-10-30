(* Distributed under the terms of the MIT license. *)
(** * VGNbRed.v — δ-free reflection and the frozen witness at δ off (WP-V2 §15, R1)

    - ([canon_ired_nd], [reds_origin_nb], [reds_lift_nb'] removed in GF-1: no callers.)
    - [frozen_erase_nb], [frozen_origin_nb]: [ValueFrozen]'s bridges at the
      stripped environment (typing stays at [Σ]). *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyReadback LazyReadbackFacts LazyReflect LazyFrontOk.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization ValueOrigin ValueRep
  Red1aMeta LazyNbDefs VGNbDefs.
From MetaRocq.Lazy Require VGFrozen ValueWhnf Red1aSpine VGSpine LazyNb VGNb VGRename.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Stubs.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma reds_nb_incl' {Γ t u} : reds_a (nb Σ) (nbc Γ) t u -> reds_a Σ Γ t u.
Proof using gcc wfΣ. exact (VGNb.reds_nb_incl Σ). Qed.

End Stubs.

(** ** 2. Frozen terms at δ off *)

Section FrozenNb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

(** [Normalization.whne_s_origin] at the stripped environment: the erased
    neutral lives at [(nb_t decls, nbc_t (trans_local Γ))], typing at [Σ]. *)
Theorem whne_s_origin_nb Γ u A :
  typing Σ Γ u A -> whne_t (nb_t decls) (nbc_t (trans_local Γ)) (trans u) -> whne_s (nb Σ) (nbc Γ) u.
Proof.
  intros h ne. remember (trans u) as raw eqn:e. symmetry in e.
  induction ne in u, A, h, e |- *.
  - (* rel *)
    rewrite (tred_rel_inv e). apply EngineSpec.ws_rel. apply trans_decl_body_none. rewrite VGNb.trans_local_nbc. assumption.
  - (* const *)
    rewrite (tred_const_inv e).
    destruct (tred_constant_trans (VGNb.translated_nb Σ decls translated) e0) as [decl [declared <-]].
    eapply EngineSpec.ws_const; [exact declared|]. cbn in e1.
    destruct (cst_body decl); [discriminate|reflexivity].
  - (* application *)
    destruct (tred_spine u) as [hd [spine [-> nh]]].
    rewrite trans_mkApps in e.
    destruct (tred_trans_nonapp hd nh) as [[[i [ui [l ->]]]|[i [k [ui [l ->]]]]]|nth].
    + cbn [trans] in e. pose proof (f_equal tred_head e) as eh.
      rewrite !tred_head_mkApps in eh. cbn in eh. subst f. exfalso. exact (whne_t_not_ind (args := []) ne).
    + cbn [trans] in e. pose proof (f_equal tred_head e) as eh.
      rewrite !tred_head_mkApps in eh. cbn in eh. subst f. exfalso. exact (whne_t_not_construct (args := []) ne).
    + destruct spine as [|x spine].
      { cbn in e. exfalso. rewrite e in nth. discriminate. }
      rewrite (tred_mkApps_nonapp (trans hd) (map (fun a => trans a.(aa_arg)) (x :: spine)) nth ltac:(discriminate)) in e. injection e as ef ea.
      destruct (annotated_mkApps_head h) as [U hU].
      pose proof (IHne _ _ hU ef) as hne.
      apply whne_s_mkApps; [exact hne|exact nh|].
      rewrite <- ef, (tred_isFix_trans_nonapp _ nh) in e0. destruct hd; try exact I; discriminate.
  - (* case *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [_ [ec _]]]]]].
    destruct (tred_inductive_trans (VGNb.translated_nb Σ decls translated) e0) as [mdecl [idecl [declared [_ body]]]].
    destruct (tred_translated_body _ _ _ _ _ _ body) as [_ [erel _]].
    eapply EngineSpec.ws_case; [exact declared|congruence|].
    exact (IHne _ _ (typing_case_scrutinee h) (eq_sym ec)).
  - (* irrelevant case *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> _]]]].
    destruct (tred_inductive_trans (VGNb.translated_nb Σ decls translated) e0) as [mdecl [idecl [declared [_ body]]]].
    destruct (tred_translated_body _ _ _ _ _ _ body) as [_ [erel _]].
    eapply EngineSpec.ws_case_irrel; [exact declared|congruence].
  - (* projection *)
    destruct (tred_proj_inv e) as [ui [pars [s [c0 [-> ec]]]]].
    destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    apply EngineSpec.ws_proj. exact (IHne _ _ hc (eq_sym ec)).
  - (* projection of a cofixpoint *)
    destruct (tred_proj_inv e) as [ui [pars [s [c0 [-> ec]]]]].
    destruct (trans_spine_view (eq_refl : Ast.isApp (Ast.tCoFix mfix idx) = false) (eq_sym ec))
      as [hd [spine [-> [nh [[[eh _]|[i [u [l [_ ef]]]]]|[i [k [u [l [_ ef]]]]]]]]]];
      try discriminate ef.
    destruct (tred_cofix_inv eh) as [mfix0 [-> _]].
    apply EngineSpec.ws_proj_cofix.
  - (* undefined fixpoint *)
    destruct (tred_fix_inv e) as [mfix0 [-> ->]].
    apply EngineSpec.ws_fix_undef. rewrite tred_trans_unfold_fix in e0.
    destruct (unfold_fix mfix0 idx); [discriminate|reflexivity].
  - (* short fixpoint spine *)
    destruct (trans_fix_spine e) as [mfix0 [spine [-> [-> ->]]]].
    destruct (tred_unfold_trans e0) as [fn0 unf].
    eapply EngineSpec.ws_fix_short; [exact unf|].
    rewrite nth_error_map in e1. rewrite nth_error_map.
    destruct (nth_error spine narg); [discriminate|reflexivity].
  - (* stuck fixpoint spine *)
    destruct (trans_fix_spine e) as [mfix0 [spine [-> [-> ->]]]].
    destruct (tred_unfold_trans e0) as [fn0 unf].
    rewrite nth_error_map in e1.
    destruct (nth_error spine narg) as [x|] eqn:sel; cbn in e1; [|discriminate].
    injection e1 as ea.
    eapply EngineSpec.ws_fix_stuck; [exact unf| |].
    + rewrite nth_error_map, sel. reflexivity.
    + exact (IHne _ _ (spine_argument_typing h sel).1 ea).
  - (* fixpoint on an irrelevant argument *)
    destruct (trans_fix_spine e) as [mfix0 [spine [-> [-> ->]]]].
    destruct (tred_unfold_trans e0) as [fn0 unf].
    rewrite nth_error_map in e1.
    destruct (nth_error spine narg) as [x|] eqn:sel; cbn in e1; [|discriminate].
    eapply EngineSpec.ws_fix_irrel; [exact unf|exact sel|].
    pose proof unf as unf'. unfold unfold_fix in unf'.
    destruct (nth_error mfix0 idx) as [d|] eqn:declared; [|discriminate].
    injection unf' as en _. subst narg.
    destruct (spine_argument_typing h sel) as [ha hdom].
    destruct (fix_argument_binder wfΣ hInj h declared sel ha hdom) as [na [binder rel]].
    rewrite tred_fix_relevance_trans, declared, binder in n; cbn in n.
    destruct (relevance_of_sort (aa_sdom x)) eqn:r; [|reflexivity].
    exfalso. apply n. now rewrite rel.
Qed.

(** [VGFrozen.frozen_erase] at δ off: a term frozen in the stripped
    environment erases to a frozen erased term there. *)
Theorem frozen_erase_nb Γ u A :
  typing Σ Γ u A -> VGSpine.frozen (Σ := nb Σ) (nbc Γ) u ->
  VGFrozen.fne_t (nb_t decls) (nbc_t (trans_local Γ)) (trans u).
Proof.
  intros h [ne co]. induction ne in A, h, co |- *.
  - (* rel *) apply VGFrozen.fn_rel. rewrite <- VGNb.trans_local_nbc. unfold trans_local. rewrite nth_error_map.
    destruct (nth_error (nbc Γ) i) as [d|]; cbn in e |- *; [|discriminate]. injection e as e. rewrite e. reflexivity.
  - (* const *)
    destruct (tred_constant decls c) as [cb|] eqn:Ec.
    + apply (VGFrozen.fn_const _ _ _ _ (LazyNbDefs.nb_cb cb)); [rewrite LazyNb.tred_constant_nb, Ec; reflexivity|reflexivity].
    + exfalso. destruct (VGNb.declared_constant_nb Σ c decl d) as [d0 [hd0 _]].
      rewrite (constant_tred wfΣ translated hd0) in Ec. discriminate.
  - (* app *)
    pose proof (IHne _ (annotated_app_head h) (fun c => co (ValueWhnf.vch_app _ _ _ _ _ _ _ _ _ c))) as hf.
    cbn [trans].
    destruct (trans f) eqn:ef; cbn [Ast.mkApps];
      try (apply VGFrozen.fn_app; [exact hf|rewrite <- ef; exact (isFixApp_trans_isFix e)|discriminate]).
    destruct (VGFrozen.fne_t_app_inv hf) as [(hg & nfx & nl)|(m & i & -> & nl)].
    + apply VGFrozen.fn_app; [exact hg|exact nfx|]. destruct args; [contradiction|discriminate].
    + exfalso. exact (isFixApp_trans_fix e nl ef).
  - (* case *)
    destruct (inductive_tred wfΣ translated (proj1 (VGNb.declared_inductive_nb Σ _ _ _) d) (StagedAgree.case_kelim wfΣ h (proj1 (VGNb.declared_inductive_nb Σ _ _ _) d))) as [md [id [found rel]]].
    cbn [trans]. eapply VGFrozen.fn_case; [rewrite LazyNb.tred_inductive_nb; exact found|congruence|].
    exact (IHne _ (typing_case_scrutinee h) (fun c0 => co (ValueWhnf.vch_case _ _ _ _ _ _ _ _ d e c0))).
  - (* irrelevant case *)
    destruct (inductive_tred wfΣ translated (proj1 (VGNb.declared_inductive_nb Σ _ _ _) d) (StagedAgree.case_kelim wfΣ h (proj1 (VGNb.declared_inductive_nb Σ _ _ _) d))) as [md [id [found rel]]].
    cbn [trans]. eapply VGFrozen.fn_case_irrel; [rewrite LazyNb.tred_inductive_nb; exact found|congruence].
  - (* projection *)
    destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    cbn [trans]. apply VGFrozen.fn_proj. exact (IHne _ hc (fun c0 => co (ValueWhnf.vch_proj _ _ _ _ _ _ _ c0))).
  - (* projection of a cofixpoint *)
    exfalso. exact (co (ValueWhnf.vch_proj_cofix _ _ _ _ _ _ _ _ _)).
  - (* undefined fixpoint *)
    rewrite tred_trans_fix. apply VGFrozen.fn_fix_undef. rewrite tred_trans_unfold_fix, e. reflexivity.
  - (* short *)
    rewrite trans_fix_app. rewrite nth_error_map in e0.
    destruct (nth_error args narg) as [x|] eqn:sel; cbn in e0; [discriminate|].
    apply (VGFrozen.fn_fix_short _ _ _ _ _ narg (trans fn)); [rewrite tred_trans_unfold_fix, e; reflexivity|].
    rewrite nth_error_map, sel. reflexivity.
  - (* stuck *)
    rewrite trans_fix_app. rewrite nth_error_map in e0.
    destruct (nth_error args narg) as [x|] eqn:sel; cbn in e0; [|discriminate]. injection e0 as <-.
    pose proof (VGFrozen.fix_arg_relevance wfΣ hInj h e sel) as Er.
    destruct (Red1aSpine.rel_cases x.(aa_sdom)) as [R|R].
    + apply (VGFrozen.fn_fix_stuck _ _ _ _ _ narg (trans fn) (trans (aa_arg x))).
      * rewrite tred_trans_unfold_fix, e. reflexivity.
      * rewrite nth_error_map, sel. reflexivity.
      * rewrite Er, R. reflexivity.
      * exact (IHne _ (spine_argument_typing h sel).1 (fun c0 => co (ValueWhnf.vch_fix _ _ _ _ _ _ _ _ e sel R c0))).
    + apply (VGFrozen.fn_fix_irrel _ _ _ _ _ narg (trans fn) (trans (aa_arg x))).
      * rewrite tred_trans_unfold_fix, e. reflexivity.
      * rewrite nth_error_map, sel. reflexivity.
      * rewrite Er, R. discriminate.
  - (* irrelevant fixpoint *)
    rewrite trans_fix_app. apply (VGFrozen.fn_fix_irrel _ _ _ _ _ narg (trans fn) (trans (aa_arg a))).
    + rewrite tred_trans_unfold_fix, e. reflexivity.
    + rewrite nth_error_map, e0. reflexivity.
    + rewrite (VGFrozen.fix_arg_relevance wfΣ hInj h e e0).
      match goal with H : relevance_of_sort _ = Irrelevant |- _ => rewrite H end.
      discriminate.
Qed.

(** [VGFrozen.frozen_origin] at δ off. *)
Theorem frozen_origin_nb Γ u A :
  typing Σ Γ u A -> VGFrozen.fne_t (nb_t decls) (nbc_t (trans_local Γ)) (trans u) ->
  VGSpine.frozen (Σ := nb Σ) (nbc Γ) u.
Proof.
  intros h fz. split.
  - exact (whne_s_origin_nb Γ u A h (VGFrozen.fne_whne _ _ _ fz)).
  - intros ch. exact (VGFrozen.fne_nocofix wfΣ hInj translated (nb_t decls) (LazyNb.tred_inductive_nb decls) _ Γ u A h fz
      (VGNb.vcofix_nb Σ Γ (nbc Γ) u ch)).
Qed.

End FrozenNb.

Section FlexNb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A typed δ-flexible head is frozen at δ off. *)
Theorem flex_frozen_nb Γ u A : typing Σ Γ u A -> ValueOrigin.vflex_head Σ Γ u ->
  VGSpine.frozen (Σ := nb Σ) (nbc Γ) u.
Proof.
  intros h Hf. split; [exact (VGNb.vflex_whne_nb Σ wfΣ Γ u A h Hf)|].
  intros ch. exact (VGNb.vflex_no_cofix Σ Γ u Hf _ _ ch).
Qed.

(** A frozen term stays frozen at δ off. *)
Theorem whne_frozen_nb Γ u A : typing Σ Γ u A -> Red1aSpine.frozen (Σ := Σ) Γ u ->
  VGSpine.frozen (Σ := nb Σ) (nbc Γ) u.
Proof using gcc wfΣ.
  intros _ [ne co]. split; [exact (VGNb.whne_s_nb Σ Γ u ne)|].
  intros ch. exact (co (VGNb.vcofix_nb Σ Γ (nbc Γ) u ch)).
Qed.

End FlexNb.
