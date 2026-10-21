(* Distributed under the terms of the MIT license. *)
(** * ValueWhnf.v — the instance's [whnf] with the cofixpoint step (G12, v6.4)

    [vwhnfc n P v]: force [v]; then, at most [n] times, if the forced
    value's readback has a projected cofixpoint at the bottom of its spine
    ([ValueCofix.credex]), force the thunk of the unfolded code.  The
    kernel's `whd_stack` with `knr`'s [FCoFix] row under [Zproj]
    (`cClosure.ml:1900-1910`); the departure (readback + re-evaluation of
    the frames from their codes) is discussed in [ValueCofix].

    Part A: a typed term with a projected cofixpoint at the bottom of its
    spine ([vcofix_head], the spec's [cofix_head], constructor for
    constructor) has an erasure on which [tcredex] fires — the
    completeness half that [head_exposed] needs at the loop's exit. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontOk LazyReflect.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization ValueRep ValueOrigin
  Red1aMeta ValueCofix.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** A. [cofix_head] fires [tcredex] *)

(** The spec's [cofix_head] (v6.7: the case rule on a relevant inductive). *)
Inductive vcofix_head {cf : checker_flags} (Σ : global_env_ext) (Γ : context) : term -> Type :=
| vch_proj_cofix p u pars s mfix idx args :
    vcofix_head Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
| vch_app na sA sB A B f a : vcofix_head Σ Γ f -> vcofix_head Σ Γ (tApp na sA sB A B f a)
| vch_case ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
    vcofix_head Σ Γ c -> vcofix_head Σ Γ (tCase ci p c brs)
| vch_proj p u pars s c : vcofix_head Σ Γ c -> vcofix_head Σ Γ (tProj p u pars s c)
| vch_fix mfix idx args narg fn arg :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some arg ->
    isSortRel arg.(aa_sdom) Relevant ->
    vcofix_head Σ Γ arg.(aa_arg) -> vcofix_head Σ Γ (mkApps (tFix mfix idx) args).

Section Fires.
Context {decls : Ast.Env.global_declarations}.

Lemma tgo_nth l k a : nth_error l k = Some a -> tcredex decls a <> None -> tgo decls l k <> None.
Proof.
  induction l as [|b l IH] in k |- *; intros E H; [destruct k; discriminate|]. destruct k as [|k]; cbn in E |- *.
  - injection E as ->. destruct (tcredex decls a); [discriminate|contradiction].
  - destruct (tgo decls l k) eqn:Eg; [discriminate|]. exfalso. exact (IH k E H Eg).
Qed.

Lemma tgo_app l l' k : tgo decls l k <> None -> tgo decls (l ++ l') k <> None.
Proof.
  induction l as [|b l IH] in k |- *; intros H; [destruct k; contradiction|]. destruct k as [|k]; cbn in H |- *.
  - destruct (tcredex decls b); [discriminate|contradiction].
  - destruct (tgo decls l k) eqn:Eg; [|contradiction]. destruct (tgo decls (l ++ l') k) eqn:Eg'; [discriminate|].
    exfalso. exact (IH k ltac:(rewrite Eg; discriminate) Eg').
Qed.

(** One more argument keeps a redex. *)
Lemma tcredex_mkApp g a : tcredex decls g <> None -> tcredex decls (Ast.mkApps g [a]) <> None.
Proof.
  intros H. destruct g; try (cbn in H; contradiction).
  - (* app *) cbn [Ast.mkApps app]. destruct (is_tfix g) eqn:Ef.
    + destruct g; try discriminate. rewrite tcredex_app_fix in H |- *.
      destruct (fix_rel_t mfix idx); [|contradiction]. destruct (nth_error mfix idx); [|contradiction].
      destruct (tgo decls args (TemplateBasicAst.rarg d)) eqn:Eg; [|contradiction].
      pose proof (tgo_app args [a] (TemplateBasicAst.rarg d) ltac:(rewrite Eg; discriminate)) as H'.
      destruct (tgo decls (args ++ [a]) _); [discriminate|contradiction].
    + rewrite tcredex_app_nonfix in H |- * by exact Ef. destruct (tcredex decls g); [discriminate|contradiction].
  - (* case *) cbn [Ast.mkApps]. rewrite tcredex_app_nonfix by reflexivity. destruct (tcredex decls _); [discriminate|contradiction].
  - (* proj *) cbn [Ast.mkApps]. rewrite tcredex_app_nonfix by reflexivity. destruct (tcredex decls _); [discriminate|contradiction].
Qed.

End Fires.

Section FiresTyped.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

Theorem cofix_head_fires Γ u A : typing Σ Γ u A -> vcofix_head Σ Γ u -> tcredex decls (trans u) <> None.
Proof.
  intros h ch. induction ch in A, h |- *.
  - (* projected cofixpoint *)
    destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    destruct (annotated_mkApps_head hc) as [U hU].
    destruct (inversion_tCoFix hU) as [decl [_ [_ [Edecl _]]]].
    cbn [trans]. rewrite trans_mkApps, tred_trans_cofix. cbn [tcredex].
    assert (Hu : tred_unfold true (map tred_erased_def mfix) idx <> None).
    { unfold tred_unfold. rewrite nth_error_map, Edecl. discriminate. }
    destruct args as [|a args]; cbn [map Ast.mkApps tcofix_unf].
    + destruct (tred_unfold true _ idx); [discriminate|contradiction].
    + destruct (tred_unfold true _ idx); [discriminate|contradiction].
  - (* application *)
    cbn [trans]. apply tcredex_mkApp. exact (IHch _ (annotated_app_head h)).
  - (* relevant case *)
    pose proof (typing_case_scrutinee h) as hc.
    pose proof (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' wfΣ translated h)) as Hr.
    cbn [trans] in Hr |- *. unfold LazyReflect.rfrag in Hr. cbn [LazyAstLemmas.htest LazyReflect.rnode] in Hr.
    apply andb_prop in Hr as [Hready _].
    destruct (LazyFrontOk.case_view_relevance _ _ _ _ Hready) as (md & id & Ei & Erel).
    destruct (inductive_tred wfΣ translated d) as [md' [id' [Ei' Erel']]].
    rewrite Ei in Ei'. injection Ei' as <- <-.
    cbn [tcredex]. destruct (LazyFront.case_view decls _ _ _) as [cv|]; cbn [LazyFront.is_frozen] in Erel.
    + specialize (IHch _ hc). destruct (tcredex decls (trans c)); [discriminate|contradiction].
    + rewrite Erel' in Erel. congruence.
  - (* projection *)
    destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    cbn [trans tcredex]. destruct (tcofix_unf (trans c)); [discriminate|].
    specialize (IHch _ hc). destruct (tcredex decls (trans c)); [discriminate|contradiction].
  - (* fixpoint on a relevant recursive argument *)
    destruct (spine_argument_typing h e0) as [ha hdom].
    pose proof e as unf'. unfold unfold_fix in unf'.
    destruct (nth_error mfix idx) as [dd|] eqn:declared; [|discriminate].
    injection unf' as en _. subst narg.
    destruct (fix_argument_binder wfΣ hInj h declared e0 ha hdom) as [na [binder rel]].
    rewrite trans_fix_app. destruct args as [|a0 args0]; [destruct (rarg dd); discriminate|].
    cbn [map Ast.mkApps]. rewrite tcredex_app_fix.
    assert (Er : fix_rel_t (map tred_erased_def mfix) idx = true).
    { unfold fix_rel_t. rewrite tred_fix_relevance_trans, declared, binder. cbn. rewrite rel.
      match goal with H : relevance_of_sort _ = Relevant |- _ => rewrite H end; reflexivity. }
    rewrite Er, nth_error_map, declared. cbn [option_map].
    assert (Eg : tgo decls (map (fun a => trans (aa_arg a)) (a0 :: args0)) (rarg dd) <> None).
    { apply (tgo_nth _ _ (trans (aa_arg arg))); [rewrite nth_error_map, e0; reflexivity|exact (IHch _ ha)]. }
    cbn [tred_erased_def TemplateBasicAst.rarg]. destruct (tgo _ _ _); [discriminate|contradiction].
Qed.

End FiresTyped.
