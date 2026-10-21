(* Distributed under the terms of the MIT license. *)
(** * ValueFrozen.v — the witness of a neutral weak-head value is frozen (WP-V3, [view_holds] (a))

    [Red1aSpine] decomposes the reductions of a FROZEN term ([whne_s], no
    projected cofixpoint at the bottom).  The witness [r] of a held
    weak-head value is such a term when the value is neutral; it is not
    the held term [t] (a reduct of it) nor the readback, but its code is
    the value's decoding [tdec], which differs from the readback [trbw]
    only off the spine.  The route, through the erased terms:

    - [fne_t]: [whne_t] at the erased level with the projected cofixpoint
      excluded at the spine positions (relevant cases, relevant recursive
      arguments), i.e. the erasure of [frozen];
    - [frozen_erase]: a typed frozen term has an [fne_t] erasure;
    - [frozen_origin]: a typed term with an [fne_t] erasure is frozen
      ([whne_s_origin], and [fne_t] has no [tcredex] redex, so no
      [cofix_head] by [cofix_head_fires]);
    - [tdec_fne] (in [ValueView]'s setting): the image of a forced value's
      decoding is [fne_t] when the image of its readback is. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity
  PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require EngineSpec LazyFront.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization ValueRep
  Red1aMeta ValueCofix.
From MetaRocq.Lazy Require ValueWhnf Red1aSpine.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** 1. Frozen erased terms *)

Section FneT.
Context (decls : Ast.Env.global_declarations) (Γ : Ast.Env.context).

Inductive fne_t : Ast.term -> Type :=
| fn_rel i :
    option_map TemplateBasicAst.decl_body (nth_error Γ i) = Some None -> fne_t (Ast.tRel i)
| fn_const c u cb :
    tred_constant decls c = Some cb -> cb.(Ast.Env.cst_body) = None -> fne_t (Ast.tConst c u)
| fn_app f args :
    fne_t f -> tred_isFix f = false -> args <> [] -> fne_t (Ast.tApp f args)
| fn_case ci p c brs md id :
    tred_inductive decls ci.(ci_ind) = Some (md, id) -> id.(Ast.Env.ind_relevance) = Relevant ->
    fne_t c -> fne_t (Ast.tCase ci p c brs)
| fn_case_irrel ci p c brs md id :
    tred_inductive decls ci.(ci_ind) = Some (md, id) -> id.(Ast.Env.ind_relevance) = Irrelevant ->
    fne_t (Ast.tCase ci p c brs)
| fn_proj p c :
    fne_t c -> fne_t (Ast.tProj p c)
| fn_fix_undef mfix idx :
    tred_unfold false mfix idx = None -> fne_t (Ast.tFix mfix idx)
| fn_fix_short mfix idx args narg fn :
    tred_unfold false mfix idx = Some (narg, fn) -> nth_error args narg = None ->
    fne_t (Ast.mkApps (Ast.tFix mfix idx) args)
| fn_fix_stuck mfix idx args narg fn a :
    tred_unfold false mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
    tred_fix_relevance mfix idx = Some Relevant -> fne_t a ->
    fne_t (Ast.mkApps (Ast.tFix mfix idx) args)
| fn_fix_irrel mfix idx args narg fn a :
    tred_unfold false mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
    tred_fix_relevance mfix idx <> Some Relevant ->
    fne_t (Ast.mkApps (Ast.tFix mfix idx) args).

Lemma fne_whne t : fne_t t -> whne_t decls Γ t.
Proof.
  induction 1.
  - exact (wt_rel _ _ _ e).
  - exact (wt_const _ _ _ _ _ e e0).
  - exact (wt_app _ _ _ _ IHX e n).
  - exact (wt_case _ _ _ _ _ _ _ _ e e0 IHX).
  - exact (wt_case_irrel _ _ _ _ _ _ _ _ e e0).
  - exact (wt_proj _ _ _ _ IHX).
  - exact (wt_fix_undef _ _ _ _ e).
  - exact (wt_fix_short _ _ _ _ _ _ _ e e0).
  - exact (wt_fix_stuck _ _ _ _ _ _ _ _ e e0 IHX).
  - exact (wt_fix_irrel _ _ _ _ _ _ _ _ e e0 n).
Qed.

Lemma tgo_none_short l k : nth_error l k = None -> tgo decls l k = None.
Proof.
  induction l as [|a l IH] in k |- *; intros E; [reflexivity|]. destruct k as [|k]; [discriminate|].
  cbn. rewrite (IH k E). reflexivity.
Qed.

Lemma tgo_none_nth l k a : nth_error l k = Some a -> tcredex decls a = None -> tgo decls l k = None.
Proof.
  induction l as [|b l IH] in k |- *; intros E Ha; [destruct k; discriminate|]. destruct k as [|k].
  - cbn in E. injection E as <-. cbn. rewrite Ha. reflexivity.
  - cbn. rewrite (IH k E Ha). reflexivity.
Qed.

Lemma fne_cofix m i : fne_t (Ast.tCoFix m i) -> False.
Proof.
  intros h. remember (Ast.tCoFix m i) as x eqn:Ex. destruct h; try discriminate; destruct args; discriminate.
Qed.

Lemma fne_not_cofix_unf c : fne_t c -> tcofix_unf c = None.
Proof.
  intros H. destruct H; try reflexivity.
  all: try (destruct args; reflexivity).
  destruct f; try reflexivity. exfalso. exact (fne_cofix _ _ H).
Qed.

(** A frozen erased term has no projected cofixpoint at the bottom. *)
Theorem fne_tcredex t : fne_t t -> tcredex decls t = None.
Proof.
  induction 1.
  - reflexivity.
  - reflexivity.
  - cbn. destruct f; try (rewrite IHX; reflexivity). discriminate.
  - cbn. destruct (LazyFront.case_view decls ci p brs); [rewrite IHX; reflexivity|reflexivity].
  - cbn. unfold LazyFront.case_view, LazyFront.lz_inductive. rewrite e, e0. reflexivity.
  - cbn. rewrite (fne_not_cofix_unf _ X), IHX. reflexivity.
  - reflexivity.
  - destruct args as [|a args]; [reflexivity|]. cbn [Ast.mkApps]. rewrite tcredex_app_fix.
    destruct (fix_rel_t mfix idx) eqn:Er; [|reflexivity].
    unfold tred_unfold in e. destruct (nth_error mfix idx) as [d|]; [|reflexivity]. injection e as <- _.
    rewrite (tgo_none_short (a :: args) _ e0). reflexivity.
  - destruct args as [|b args]; [destruct narg; discriminate|]. cbn [Ast.mkApps]. rewrite tcredex_app_fix.
    destruct (fix_rel_t mfix idx) eqn:Er; [|reflexivity].
    unfold tred_unfold in e. destruct (nth_error mfix idx) as [d|]; [|reflexivity]. injection e as <- _.
    rewrite (tgo_none_nth (b :: args) _ a e0 IHX). reflexivity.
  - destruct args as [|b args]; [destruct narg; discriminate|]. cbn [Ast.mkApps]. rewrite tcredex_app_fix.
    unfold fix_rel_t. destruct (tred_fix_relevance mfix idx) as [[]|]; try reflexivity. contradiction.
Qed.

End FneT.

(** ** 2. Frozen typed terms and frozen erasures *)

Section Typed.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some decls).

Lemma fne_t_app_inv {Γt g l} : fne_t decls Γt (Ast.tApp g l) ->
  (fne_t decls Γt g × (tred_isFix g = false) × (l <> [])) + (∑ m i, (g = Ast.tFix m i) × (l <> [])).
Proof.
  intros h. remember (Ast.tApp g l) as x eqn:ex. destruct h; try discriminate ex.
  - injection ex as -> ->. left. split; [exact h|]. split; assumption.
  - destruct args as [|a args]; [discriminate|]. cbn in ex. injection ex as <- <-. right. eexists _, _. split; [reflexivity|discriminate].
  - destruct args as [|b args]; [discriminate|]. cbn in ex. injection ex as <- <-. right. eexists _, _. split; [reflexivity|discriminate].
  - destruct args as [|b args]; [discriminate|]. cbn in ex. injection ex as <- <-. right. eexists _, _. split; [reflexivity|discriminate].
Qed.

Lemma fix_arg_relevance {Γ mfix idx args T narg fn a} :
  typing Σ Γ (mkApps (tFix mfix idx) args) T -> unfold_fix mfix idx = Some (narg, fn) ->
  nth_error args narg = Some a ->
  tred_fix_relevance (map tred_erased_def mfix) idx = Some (relevance_of_sort a.(aa_sdom)).
Proof.
  intros h e e0. pose proof e as unf'. unfold unfold_fix in unf'.
  destruct (nth_error mfix idx) as [d|] eqn:declared; [|discriminate].
  injection unf' as en _. subst narg.
  destruct (spine_argument_typing h e0) as [ha hdom].
  destruct (fix_argument_binder wfΣ hInj h declared e0 ha hdom) as [na [binder rel]].
  rewrite tred_fix_relevance_trans, declared, binder. cbn. rewrite rel. reflexivity.
Qed.

Theorem frozen_erase Γ u A :
  typing Σ Γ u A -> Red1aSpine.frozen (Σ := Σ) Γ u -> fne_t decls (trans_local Γ) (trans u).
Proof.
  intros h [ne co]. induction ne in A, h, co |- *.
  - (* rel *) apply fn_rel. unfold trans_local. rewrite nth_error_map.
    destruct (nth_error Γ i) as [d|]; cbn in e |- *; [|discriminate]. injection e as e. rewrite e. reflexivity.
  - (* const *) eapply fn_const; [exact (constant_tred wfΣ translated d)|]. cbn. rewrite e. reflexivity.
  - (* app *)
    pose proof (IHne _ (annotated_app_head h) (fun c => co (ValueWhnf.vch_app _ _ _ _ _ _ _ _ _ c))) as hf.
    cbn [trans].
    destruct (trans f) eqn:ef; cbn [Ast.mkApps];
      try (apply fn_app; [exact hf|rewrite <- ef; exact (isFixApp_trans_isFix e)|discriminate]).
    destruct (fne_t_app_inv hf) as [(hg & nfx & nl)|(m & i & -> & nl)].
    + apply fn_app; [exact hg|exact nfx|]. destruct args; [contradiction|discriminate].
    + exfalso. exact (isFixApp_trans_fix e nl ef).
  - (* case *)
    destruct (inductive_tred wfΣ translated d) as [md [id [found rel]]].
    cbn [trans]. eapply fn_case; [exact found|congruence|].
    exact (IHne _ (typing_case_scrutinee h) (fun c0 => co (ValueWhnf.vch_case _ _ _ _ _ _ _ _ d e c0))).
  - (* irrelevant case *)
    destruct (inductive_tred wfΣ translated d) as [md [id [found rel]]].
    cbn [trans]. eapply fn_case_irrel; [exact found|congruence].
  - (* projection *)
    destruct (inversion_tProj (wfΣ := wfΣ) h) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    cbn [trans]. apply fn_proj. exact (IHne _ hc (fun c0 => co (ValueWhnf.vch_proj _ _ _ _ _ _ _ c0))).
  - (* projection of a cofixpoint *)
    exfalso. exact (co (ValueWhnf.vch_proj_cofix _ _ _ _ _ _ _ _ _)).
  - (* undefined fixpoint *)
    rewrite tred_trans_fix. apply fn_fix_undef. rewrite tred_trans_unfold_fix, e. reflexivity.
  - (* short *)
    rewrite trans_fix_app. rewrite nth_error_map in e0.
    destruct (nth_error args narg) as [x|] eqn:sel; cbn in e0; [discriminate|].
    apply (fn_fix_short _ _ _ _ _ narg (trans fn)); [rewrite tred_trans_unfold_fix, e; reflexivity|].
    rewrite nth_error_map, sel. reflexivity.
  - (* stuck *)
    rewrite trans_fix_app. rewrite nth_error_map in e0.
    destruct (nth_error args narg) as [x|] eqn:sel; cbn in e0; [|discriminate]. injection e0 as <-.
    pose proof (fix_arg_relevance h e sel) as Er.
    destruct (Red1aSpine.rel_cases x.(aa_sdom)) as [R|R].
    + apply (fn_fix_stuck _ _ _ _ _ narg (trans fn) (trans (aa_arg x))).
      * rewrite tred_trans_unfold_fix, e. reflexivity.
      * rewrite nth_error_map, sel. reflexivity.
      * rewrite Er, R. reflexivity.
      * exact (IHne _ (spine_argument_typing h sel).1 (fun c0 => co (ValueWhnf.vch_fix _ _ _ _ _ _ _ _ e sel R c0))).
    + apply (fn_fix_irrel _ _ _ _ _ narg (trans fn) (trans (aa_arg x))).
      * rewrite tred_trans_unfold_fix, e. reflexivity.
      * rewrite nth_error_map, sel. reflexivity.
      * rewrite Er, R. discriminate.
  - (* irrelevant fixpoint *)
    rewrite trans_fix_app. apply (fn_fix_irrel _ _ _ _ _ narg (trans fn) (trans (aa_arg a))).
    + rewrite tred_trans_unfold_fix, e. reflexivity.
    + rewrite nth_error_map, e0. reflexivity.
    + rewrite (fix_arg_relevance h e e0). match goal with H : relevance_of_sort _ = Irrelevant |- _ => rewrite H end.
      discriminate.
Qed.

Theorem frozen_origin Γ u A :
  typing Σ Γ u A -> fne_t decls (trans_local Γ) (trans u) -> Red1aSpine.frozen (Σ := Σ) Γ u.
Proof.
  intros h fz. split.
  - exact (whne_s_origin wfΣ hInj translated Γ u A h (fne_whne _ _ _ fz)).
  - intros ch. exact (ValueWhnf.cofix_head_fires wfΣ hInj translated Γ u A h ch (fne_tcredex _ _ _ fz)).
Qed.

End Typed.
