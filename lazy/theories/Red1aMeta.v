(* Distributed under the terms of the MIT license. *)
(** * Red1aMeta.v — the small [red1a] metatheory of WP-V3 run 4

    - **M-e** ([whnf_s_erasure]): weak-head normality of typed annotated
      terms depends only on the erasure: two typed terms with one
      erasure are [whnf_s] together.  The annotations [whnf_s] reads are
      the fixpoint argument nodes' [aa_sdom] ([ws_fix_irrel]); on typed
      spines their relevance is the declared binder's
      ([fix_argument_binder]), which the erasure keeps.  Proof: the
      converse of C3's [whnf_s_origin] ([whnf_s_erase]: [whnf_s] of a
      typed term is [whnf_t] of its erasure), then [whnf_s_origin].
    - **M-a** ([red1a_lift], below).
    - **M-c**: [Red1aCtx.v] (the witness context carried existentially). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity
  PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization ValueRep.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** 1. The declarations, erased *)

Lemma lookup_tred {ds ds' kn d} : trans_global_decls ds = Some ds' -> lookup_global ds kn = Some d ->
  ∑ d', (tred_lookup ds' kn = Some d') × (trans_global_decl kn d = Some d').
Proof.
  induction ds as [|[kn0 d0] ds ih] in ds' |- *; unfold trans_global_decls; cbn; [discriminate|].
  destruct (trans_global_decl kn0 d0) as [g|] eqn:g_eq; cbn; [|discriminate].
  destruct (map_option_out _) as [tl|] eqn:tl_eq; [|discriminate].
  intros e. injection e as <-. cbn.
  destruct (eqb kn kn0) eqn:E1.
  - apply ReflectEq.eqb_eq in E1. subst kn0. rewrite eqb_refl.
    intros E. injection E as <-. exists g. split; [reflexivity|exact g_eq].
  - destruct (eqb kn0 kn) eqn:E2.
    + apply ReflectEq.eqb_eq in E2. subst kn0. rewrite eqb_refl in E1. discriminate.
    + intros H. exact (ih tl tl_eq H).
Qed.

Lemma map_option_out_nth {A B} (f : A -> option B) l l' i x :
  map_option_out (map f l) = Some l' -> nth_error l i = Some x ->
  ∑ y, (nth_error l' i = Some y) × (f x = Some y).
Proof.
  induction l as [|a l ih] in l', i |- *; cbn; [destruct i; discriminate|].
  destruct (f a) as [fa|] eqn:Ea; [|discriminate].
  destruct (map_option_out (map f l)) as [tl|] eqn:Etl; [|discriminate].
  intros e. injection e as <-. destruct i as [|i]; cbn.
  - intros E. injection E as <-. exists fa. split; [reflexivity|exact Ea].
  - intros sel. exact (ih tl i eq_refl sel).
Qed.

Section Env.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

Lemma tred_lookup_is_template ds kn : tred_lookup ds kn = TemplateConversion.template_lookup ds kn.
Proof. induction ds as [|[n d] ds IH]; cbn; [reflexivity|]. destruct (eqb n kn); [reflexivity|exact IH]. Qed.

Lemma constant_tred {c decl} : declared_constant Σ c decl ->
  tred_constant decls c = Some (trans_constant_body decl).
Proof.
  intros d. unfold tred_constant. rewrite tred_lookup_is_template.
  rewrite (StagedAgree.agree_declared_constant wfΣ translated c decl d). reflexivity.
Qed.

(** An eliminable inductive (the pending block of a staged environment has
    no eliminator, [StagedAgree]). *)
Lemma inductive_tred {ind mdecl idecl} : declared_inductive Σ ind mdecl idecl -> idecl.(ind_kelim) <> None ->
  ∑ md id, (tred_inductive decls ind = Some (md, id)) × (id.(Ast.Env.ind_relevance) = idecl.(ind_relevance)).
Proof.
  intros d eliminable. pose proof (declared_inductive_to_gen (wfΣ := wfΣ) d) as [dm sel].
  unfold declared_minductive_gen, lookup_env in dm.
  destruct (StagedAgree.agree_lookup_fwd wfΣ translated _ _ dm) as [[d' [tr found]]|[md0 [same _]]];
    [|injection same as ->; destruct (StagedAgree.agree_arities_body _ _ _ sel) as [id0 [_ ->]];
      exfalso; apply eliminable; reflexivity].
  rewrite <- tred_lookup_is_template in found. cbn in tr.
  destruct (trans_minductive_body (inductive_mind ind) mdecl) as [md'|] eqn:block; cbn in tr; [|discriminate].
  injection tr as <-.
  pose proof block as block'. unfold trans_minductive_body in block'.
  destruct (map_option_out _) as [bodies|] eqn:bodies_eq; [|discriminate].
  injection block' as <-.
  destruct (map_option_out_nth _ _ _ _ _ bodies_eq sel) as [id' [sel' tr']].
  exists {| Ast.Env.ind_finite := ind_finite mdecl; Ast.Env.ind_npars := ind_npars mdecl;
            Ast.Env.ind_params := trans_local (ind_params mdecl); Ast.Env.ind_bodies := bodies;
            Ast.Env.ind_universes := ind_universes mdecl; Ast.Env.ind_variance := ind_variance mdecl |}, id'.
  split.
  - unfold tred_inductive. rewrite found. cbn. rewrite sel'. reflexivity.
  - exact (fst (snd (tred_translated_body _ _ _ _ _ _ tr'))).
Qed.

End Env.

(** ** 2. M-e: [whnf_s] of a typed term is [whnf_t] of its erasure *)

Lemma whne_t_app_inv {decls Γt g l} : whne_t decls Γt (Ast.tApp g l) ->
  (whne_t decls Γt g × (tred_isFix g = false) × (l <> [])) + (∑ m i, (g = Ast.tFix m i) × (l <> [])).
Proof.
  intros h. remember (Ast.tApp g l) as x eqn:ex. destruct h; try discriminate ex.
  - injection ex as -> ->. left. split; [exact h|]. split; assumption.
  - destruct args as [|a args]; [discriminate|]. cbn in ex. injection ex as <- <-. right. eexists _, _. split; [reflexivity|discriminate].
  - destruct args as [|b args]; [discriminate|]. cbn in ex. injection ex as <- <-. right. eexists _, _. split; [reflexivity|discriminate].
  - destruct args as [|b args]; [discriminate|]. cbn in ex. injection ex as <- <-. right. eexists _, _. split; [reflexivity|discriminate].
Qed.

Lemma isFixApp_trans_fix {f m i l} : PCUICNormalSyntax.isFixApp f = false -> l <> [] ->
  trans f = Ast.tApp (Ast.tFix m i) l -> False.
Proof.
  intros nf nl e. assert (e' : trans f = Ast.mkApps (Ast.tFix m i) l) by (rewrite e; destruct l; [congruence|reflexivity]).
  destruct (trans_fix_spine e') as [m0 [spine [-> _]]].
  rewrite (isFixApp_mkApps_nonapp (tFix m0 i) spine eq_refl) in nf. discriminate.
Qed.

Lemma isFixApp_trans_isFix {f} : PCUICNormalSyntax.isFixApp f = false -> tred_isFix (trans f) = false.
Proof.
  intros nf. destruct (trans f) eqn:e; try reflexivity.
  destruct (tred_fix_inv e) as [m0 [-> _]]. discriminate.
Qed.

Section Erase.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

Lemma trans_fix_app mfix idx (args : list app_annot) :
  trans (mkApps (tFix mfix idx) args) = Ast.mkApps (Ast.tFix (map tred_erased_def mfix) idx) (map (fun a => trans a.(aa_arg)) args).
Proof. rewrite trans_mkApps. reflexivity. Qed.

Theorem whne_s_erase Γ u A :
  typing Σ Γ u A -> EngineSpec.whne_s Σ Γ u -> whne_t decls (trans_local Γ) (trans u).
Proof.
  intros h ne. induction ne in A, h |- *.
  - (* rel *) apply wt_rel. unfold trans_local. rewrite nth_error_map.
    destruct (nth_error Γ i) as [d|]; cbn in e |- *; [|discriminate]. injection e as e. rewrite e. reflexivity.
  - (* const *) eapply wt_const; [exact (constant_tred wfΣ translated d)|]. cbn. rewrite e. reflexivity.
  - (* app *)
    pose proof (IHne _ (annotated_app_head h)) as hf. cbn [trans].
    destruct (trans f) eqn:ef; cbn [Ast.mkApps];
      try (apply wt_app; [exact hf|rewrite <- ef; exact (isFixApp_trans_isFix e)|discriminate]).
    destruct (whne_t_app_inv hf) as [(hg & nfx & nl)|(m & i & -> & nl)].
    + apply wt_app; [exact hg|exact nfx|]. destruct args; [contradiction|discriminate].
    + exfalso. exact (isFixApp_trans_fix e nl ef).
  - (* case *)
    destruct (inductive_tred wfΣ translated d (StagedAgree.case_kelim wfΣ h d)) as [md [id [found rel]]].
    cbn [trans]. eapply wt_case; [exact found|congruence|].
    exact (IHne _ (typing_case_scrutinee h)).
  - (* irrelevant case *)
    destruct (inductive_tred wfΣ translated d (StagedAgree.case_kelim wfΣ h d)) as [md [id [found rel]]].
    cbn [trans]. eapply wt_case_irrel; [exact found|congruence].
  - (* projection *)
    destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    cbn [trans]. apply wt_proj. exact (IHne _ hc).
  - (* projection of a cofixpoint *)
    cbn [trans]. rewrite trans_mkApps. apply wt_proj_cofix.
  - (* undefined fixpoint *)
    rewrite tred_trans_fix. apply wt_fix_undef. rewrite tred_trans_unfold_fix, e. reflexivity.
  - (* short *)
    rewrite trans_fix_app. rewrite nth_error_map in e0.
    destruct (nth_error args narg) as [x|] eqn:sel; cbn in e0; [discriminate|].
    apply (wt_fix_short _ _ _ _ _ narg (trans fn)); [rewrite tred_trans_unfold_fix, e; reflexivity|].
    rewrite nth_error_map, sel. reflexivity.
  - (* stuck *)
    rewrite trans_fix_app. rewrite nth_error_map in e0.
    destruct (nth_error args narg) as [x|] eqn:sel; cbn in e0; [|discriminate]. injection e0 as <-.
    apply (wt_fix_stuck _ _ _ _ _ narg (trans fn) (trans (aa_arg x))).
    + rewrite tred_trans_unfold_fix, e. reflexivity.
    + rewrite nth_error_map, sel. reflexivity.
    + exact (IHne _ (spine_argument_typing h sel).1).
  - (* irrelevant fixpoint *)
    rewrite trans_fix_app. apply (wt_fix_irrel _ _ _ _ _ narg (trans fn) (trans (aa_arg a))).
    + rewrite tred_trans_unfold_fix, e. reflexivity.
    + rewrite nth_error_map, e0. reflexivity.
    + pose proof e as unf'. unfold unfold_fix in unf'.
      destruct (nth_error mfix idx) as [d|] eqn:declared; [|discriminate].
      injection unf' as en _. subst narg.
      destruct (spine_argument_typing h e0) as [ha hdom].
      destruct (fix_argument_binder wfΣ hInj h declared e0 ha hdom) as [na [binder rel]].
      rewrite tred_fix_relevance_trans, declared, binder. cbn. rewrite rel. match goal with H : relevance_of_sort _ = Irrelevant |- _ => rewrite H end. discriminate.
Qed.

Theorem whnf_s_erase Γ u A :
  typing Σ Γ u A -> EngineSpec.whnf_s Σ Γ u -> whnf_t decls (trans_local Γ) (trans u).
Proof.
  intros h nf. destruct nf.
  - apply wft_ne. exact (whne_s_erase Γ t A h w).
  - apply wft_sort.
  - apply wft_prod.
  - apply wft_lambda.
  - apply wft_ind.
  - apply wft_construct.
  - exact (wft_cofix _ _ (map tred_erased_def mfix) idx []).
  - rewrite trans_mkApps. apply wft_cofix.
Qed.

(** **M-e**: two typed terms with one erasure are weak-head normal together. *)
Theorem whnf_s_erasure {Γ t w A B} : typing Σ Γ t A -> typing Σ Γ w B -> trans t = trans w ->
  EngineSpec.whnf_s Σ Γ w -> EngineSpec.whnf_s Σ Γ t.
Proof.
  intros ht hw e nf. apply (whnf_s_origin wfΣ hInj translated Γ t A ht). rewrite e.
  exact (whnf_s_erase Γ w B hw nf).
Qed.

End Erase.
