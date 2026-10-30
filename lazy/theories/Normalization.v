(* Distributed under the terms of the MIT license. *)
(** * Normalization.v — the SN transport and the head bridge (WP-C3)

    (i) [acc_red1t]: under [SN], the erasure of a typed term is accessible
        for [red1t], the reduction the lazy engine's IL reflects into (WP-D1).
        Each [red1t] step of an erasure lifts to a [red1a] step of a typed
        origin ([origin_syntactic], with [origin_ready_of_typing]), which
        preserves the type ([red1a_cumul], [cumul_typing]).
    (ii) [whnf_t], weak-head normality modulo the driver's heads on ERASED
        terms, and [whnf_s_origin]: an erasure in [whnf_t] has a typed
        origin in [whnf_s].  [whnf_t] is what the engine's readback produces
        (WP-D3); [whnf_s] is what [reduce_origin] (L1) promises.
    (iii) [head_ready_of_whnf_s]: the erasure of a [whnf_s] term is
        [template_head_ready], the syntactic readiness the driver's proofs
        consume ([TemplateConversionSimulations.TemplateConversionReadiness.v]). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity
  PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require PCUICFixArgumentRelevance TemplateConversionSimulations.
From MetaRocq.LazyLegacy Require TemplateConversionSimulationsFuel.
Import PCUICFixArgumentRelevance TemplateConversionSimulations.TemplateConversionReadiness
  TemplateConversionSimulationsFuel.TemplateConversionReadiness.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Abbreviation red1a := EngineSpec.red1a.
Abbreviation SN := EngineSpec.SN.
Abbreviation whne_s := EngineSpec.whne_s.
Abbreviation whnf_s := EngineSpec.whnf_s.

(** ** (i) The SN transport *)

Section Transport.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

(** Subject reduction for one [red1a] step. *)
Lemma red1a_typing {Γ t u A} : typing Σ Γ t A -> red1a Σ Γ t u -> typing Σ Γ u A.
Proof.
  intros h r. exact (cumul_typing wfΣ _ _ _ _ _ (red1a_cumul wfΣ hInj Γ t u A h r)).2.
Qed.

(** A [red1t] step of the erasure of a typed term is the erasure of a
    [red1a] step to a term of the same type. *)
Lemma red1t_origin {Γ t A raw'} : typing Σ Γ t A ->
  red1t decls (trans_local Γ) (trans t) raw' ->
  ∑ u, (trans u = raw') × red1a Σ Γ t u × typing Σ Γ u A.
Proof.
  intros h step.
  destruct (origin_syntactic translated Γ t raw' (origin_ready_of_typing wfΣ hInj Γ t A h) step)
    as [u [e r]].
  exists u. exact (e, (r, red1a_typing h r)).
Qed.

Theorem acc_red1t (sn : SN Σ) Γ t A :
  typing Σ Γ t A ->
  Acc (fun r r' => ∥ red1t decls (trans_local Γ) r' r ∥) (trans t).
Proof.
  intro h. pose proof (sn Γ t A h) as acc.
  induction acc as [t _ IH] in A, h |- *.
  constructor. intros raw' [step].
  destruct (red1t_origin h step) as [u [<- [r hu]]].
  exact (IH u (sq r) A hu).
Qed.
End Transport.

(** ** (ii) Weak-head normality of erased terms *)

Definition tred_isFix (t : Ast.term) : bool :=
  match t with Ast.tFix _ _ => true | _ => false end.

Section WhnfT.
Context (decls : Ast.Env.global_declarations) (Γ : Ast.Env.context).

(** Neutral erased terms: [whne_s] read on the erasure, with the
    declarations and the context erased.  The fix rules read the erased
    declared type's binder ([tred_fix_relevance]) where [whne_s] reads the
    argument node's [aa_sdom]; a fixpoint whose binder is not [Some Relevant]
    is blocked, as in the IL ([fix_rel_ok], [rel_ok_binder None = false]). *)
Inductive whne_t : Ast.term -> Type :=
| wt_rel i :
    option_map TemplateBasicAst.decl_body (nth_error Γ i) = Some None -> whne_t (Ast.tRel i)
| wt_const c u cb :
    tred_constant decls c = Some cb -> cb.(Ast.Env.cst_body) = None -> whne_t (Ast.tConst c u)
| wt_app f args :
    whne_t f -> tred_isFix f = false -> args <> [] -> whne_t (Ast.tApp f args)
| wt_case ci p c brs md id :
    tred_inductive decls ci.(ci_ind) = Some (md, id) -> id.(Ast.Env.ind_relevance) = Relevant ->
    whne_t c -> whne_t (Ast.tCase ci p c brs)
(** The driver's head: a case on an irrelevant inductive. *)
| wt_case_irrel ci p c brs md id :
    tred_inductive decls ci.(ci_ind) = Some (md, id) -> id.(Ast.Env.ind_relevance) = Irrelevant ->
    whne_t (Ast.tCase ci p c brs)
| wt_proj p c :
    whne_t c -> whne_t (Ast.tProj p c)
(** The driver's other head: a projection of a cofixpoint. *)
| wt_proj_cofix p mfix idx args :
    whne_t (Ast.tProj p (Ast.mkApps (Ast.tCoFix mfix idx) args))
| wt_fix_undef mfix idx :
    tred_unfold false mfix idx = None -> whne_t (Ast.tFix mfix idx)
| wt_fix_short mfix idx args narg fn :
    tred_unfold false mfix idx = Some (narg, fn) -> nth_error args narg = None ->
    whne_t (Ast.mkApps (Ast.tFix mfix idx) args)
| wt_fix_stuck mfix idx args narg fn a :
    tred_unfold false mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
    whne_t a -> whne_t (Ast.mkApps (Ast.tFix mfix idx) args)
| wt_fix_irrel mfix idx args narg fn a :
    tred_unfold false mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
    tred_fix_relevance mfix idx <> Some Relevant ->
    whne_t (Ast.mkApps (Ast.tFix mfix idx) args).

Inductive whnf_t : Ast.term -> Type :=
| wft_ne t : whne_t t -> whnf_t t
| wft_sort s : whnf_t (Ast.tSort s)
| wft_prod na A B : whnf_t (Ast.tProd na A B)
| wft_lambda na A t : whnf_t (Ast.tLambda na A t)
| wft_ind i u args : whnf_t (Ast.mkApps (Ast.tInd i u) args)
| wft_construct i k u args : whnf_t (Ast.mkApps (Ast.tConstruct i k u) args)
| wft_cofix mfix idx args : whnf_t (Ast.mkApps (Ast.tCoFix mfix idx) args).

End WhnfT.

(** *** Erased shapes *)

Lemma tred_head_nonapp t : Ast.isApp t = false -> tred_head t = t.
Proof. destruct t; try discriminate; reflexivity. Qed.

Lemma whne_t_head_shape {decls Γt t} : whne_t decls Γt t ->
  match tred_head t with Ast.tInd _ _ | Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => False | _ => True end.
Proof.
  induction 1; cbn; try exact I; rw ?tred_head_mkApps; cbn; try exact I.
  destruct f; cbn in *; try exact I; assumption.
Qed.

Lemma whne_t_not_ind {decls Γt i u args} : whne_t decls Γt (Ast.mkApps (Ast.tInd i u) args) -> False.
Proof. intro h. pose proof (whne_t_head_shape h) as s. rw tred_head_mkApps in s. exact s. Qed.

Lemma whne_t_not_construct {decls Γt i k u args} :
  whne_t decls Γt (Ast.mkApps (Ast.tConstruct i k u) args) -> False.
Proof. intro h. pose proof (whne_t_head_shape h) as s. rw tred_head_mkApps in s. exact s. Qed.

Lemma tred_ind_inv {t i u} : trans t = Ast.tInd i u -> t = tInd i u [].
Proof.
  intro e. destruct t; cbn [trans] in e; try discriminate e.
  all: try (match type of e with trans_prim _ ?p = _ => destruct p as [? []]; discriminate e end).
  all: try (match type of e with Ast.mkApps _ [_] = _ =>
    apply (f_equal Ast.isApp) in e; rw tred_mkApps_cons_isApp in e; discriminate e end).
  all: destruct args; cbn in e; try discriminate e;
    try (apply (f_equal Ast.isApp) in e; rw tred_mkApps_cons_isApp in e; discriminate e).
  injection e as -> ->. reflexivity.
Qed.

Lemma tred_construct_inv {t i k u} : trans t = Ast.tConstruct i k u -> t = tConstruct i k u [].
Proof.
  intro e. destruct t; cbn [trans] in e; try discriminate e.
  all: try (match type of e with trans_prim _ ?p = _ => destruct p as [? []]; discriminate e end).
  all: try (match type of e with Ast.mkApps _ [_] = _ =>
    apply (f_equal Ast.isApp) in e; rw tred_mkApps_cons_isApp in e; discriminate e end).
  all: destruct args; cbn in e; try discriminate e;
    try (apply (f_equal Ast.isApp) in e; rw tred_mkApps_cons_isApp in e; discriminate e).
  injection e as -> -> ->. reflexivity.
Qed.

(** The erasure of a spine whose erased head is [h]: the annotated head is
    [h]'s origin, or a saturated node whose erased spine head is [h]. *)
Lemma trans_spine_view {t f args} : Ast.isApp f = false ->
  trans t = Ast.mkApps f args ->
  ∑ h spine, (t = mkApps h spine) × (isApp h = false) ×
    ((trans h = f × map (fun a => trans a.(aa_arg)) spine = args) +
     (∑ i u l, h = tInd i u l × f = Ast.tInd i u) +
     (∑ i k u l, h = tConstruct i k u l × f = Ast.tConstruct i k u)).
Proof.
  intros nf e. destruct (tred_spine t) as [h [spine [-> nh]]].
  exists h, spine. split; [reflexivity|]. split; [exact nh|].
  rw trans_mkApps in e.
  destruct (tred_trans_nonapp h nh) as [[[i [u [l ->]]]|[i [k [u [l ->]]]]]|nth].
  - left; right. exists i, u, l. split; [reflexivity|].
    cbn [trans] in e.
    apply (f_equal tred_head) in e. rw !tred_head_mkApps in e. cbn in e.
    rw tred_head_nonapp in e; [exact nf|]. now symmetry.
  - right. exists i, k, u, l. split; [reflexivity|].
    cbn [trans] in e.
    apply (f_equal tred_head) in e. rw !tred_head_mkApps in e. cbn in e.
    rw tred_head_nonapp in e; [exact nf|]. now symmetry.
  - left; left. destruct (tred_mkApps_inj _ _ _ _ nth nf e) as [e1 e2]. exact (e1, e2).
Qed.

(** *** Typed spines *)

Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

Lemma saturated_spine {Γ h spine T} : typing Σ Γ (mkApps h spine) T ->
  (∑ i u l, h = tInd i u l) + (∑ i k u l, h = tConstruct i k u l) -> spine = [].
Proof.
  intros typed shape. destruct spine as [|x spine]; [reflexivity|exfalso].
  cbn in typed. destruct (annotated_mkApps_head typed) as [U hU].
  pose proof (annotated_app_head hU) as hp.
  destruct shape as [[i [u [l ->]]]|[i [k [u [l ->]]]]].
  - exact (ind_not_prod wfΣ hInj hp).
  - exact (construct_not_prod wfΣ hInj hp).
Qed.

Lemma isFixApp_mkApps_nonapp h spine : isApp h = false ->
  isFixApp (mkApps h spine) = match h with tFix _ _ => true | _ => false end.
Proof.
  intro nh. unfold isFixApp. rw head_mkApps. destruct h; try discriminate; reflexivity.
Qed.

Lemma whne_s_mkApps {Γ h spine} : whne_s Σ Γ h -> isApp h = false ->
  match h with tFix _ _ => False | _ => True end -> whne_s Σ Γ (mkApps h spine).
Proof.
  intros hne nh nfix. induction spine as [|x spine IH] using rev_ind; [exact hne|].
  rw mkApps_app. cbn. apply EngineSpec.ws_app; [exact IH|].
  rw isFixApp_mkApps_nonapp; [exact nh|]. destruct h; try reflexivity. contradiction.
Qed.

Lemma tred_isFix_trans_nonapp h : isApp h = false ->
  tred_isFix (trans h) = match h with tFix _ _ => true | _ => false end.
Proof.
  intro nh. destruct h; try discriminate; try reflexivity.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - destruct prim as [? []]; reflexivity.
Qed.

Lemma trans_decl_body_none {Γ i} :
  option_map TemplateBasicAst.decl_body (nth_error (trans_local Γ) i) = Some None ->
  option_map decl_body (nth_error Γ i) = Some None.
Proof.
  unfold trans_local. rw nth_error_map.
  destruct (nth_error Γ i) as [d|]; cbn; [|discriminate].
  destruct (decl_body d); cbn; [discriminate|reflexivity].
Qed.

(** The fix rules: the erased spine is the erasure of an annotated fixpoint
    spine. *)
Lemma trans_fix_spine {t mfix idx args} :
  trans t = Ast.mkApps (Ast.tFix mfix idx) args ->
  ∑ mfix0 spine, (t = mkApps (tFix mfix0 idx) spine) × (mfix = map tred_erased_def mfix0) ×
    (args = map (fun a => trans a.(aa_arg)) spine).
Proof.
  intro e. destruct (trans_spine_view (eq_refl : Ast.isApp (Ast.tFix mfix idx) = false) e)
    as [h [spine [-> [nh [[[eh es]|[i [u [l [_ ef]]]]]|[i [k [u [l [_ ef]]]]]]]]]];
    try discriminate ef.
  destruct (tred_fix_inv eh) as [mfix0 [-> em]].
  exists mfix0, spine. repeat split; [exact em|now symmetry].
Qed.

Lemma tred_unfold_trans {mfix0 idx narg fn} :
  tred_unfold false (map tred_erased_def mfix0) idx = Some (narg, fn) ->
  ∑ fn0, unfold_fix mfix0 idx = Some (narg, fn0).
Proof.
  rw tred_trans_unfold_fix. destruct (unfold_fix mfix0 idx) as [[n f]|]; cbn; [|discriminate].
  intro e. injection e as -> _. now exists f.
Qed.

Theorem whne_s_origin Γ u A :
  typing Σ Γ u A -> whne_t decls (trans_local Γ) (trans u) -> whne_s Σ Γ u.
Proof.
  intros h ne. remember (trans u) as raw eqn:e. symmetry in e.
  induction ne in u, A, h, e |- *.
  - (* rel *)
    rw (tred_rel_inv e). apply EngineSpec.ws_rel. now apply trans_decl_body_none.
  - (* const *)
    rw (tred_const_inv e).
    destruct (tred_constant_trans translated e0) as [decl [declared <-]].
    eapply EngineSpec.ws_const; [exact declared|]. cbn in e1.
    destruct (cst_body decl); [discriminate|reflexivity].
  - (* application *)
    destruct (tred_spine u) as [hd [spine [-> nh]]].
    rw trans_mkApps in e.
    destruct (tred_trans_nonapp hd nh) as [[[i [ui [l ->]]]|[i [k [ui [l ->]]]]]|nth].
    + cbn [trans] in e. pose proof (f_equal tred_head e) as eh.
      rw !tred_head_mkApps in eh. cbn in eh. subst f. exfalso. exact (whne_t_not_ind (args := []) ne).
    + cbn [trans] in e. pose proof (f_equal tred_head e) as eh.
      rw !tred_head_mkApps in eh. cbn in eh. subst f. exfalso. exact (whne_t_not_construct (args := []) ne).
    + destruct spine as [|x spine].
      { cbn in e. exfalso. rw e in nth. discriminate. }
      rw (tred_mkApps_nonapp (trans hd) (map (fun a => trans a.(aa_arg)) (x :: spine)) nth ltac:(discriminate)) in e. injection e as ef ea.
      destruct (annotated_mkApps_head h) as [U hU].
      pose proof (IHne _ _ hU ef) as hne.
      apply whne_s_mkApps; [exact hne|exact nh|].
      rw -ef (tred_isFix_trans_nonapp _ nh) in e0. destruct hd; try exact I; discriminate.
  - (* case *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [_ [ec _]]]]]].
    destruct (tred_inductive_trans translated e0) as [mdecl [idecl [declared [_ body]]]].
    destruct (tred_translated_body _ _ _ _ _ _ body) as [_ [erel _]].
    eapply EngineSpec.ws_case; [exact declared|congruence|].
    exact (IHne _ _ (typing_case_scrutinee h) (eq_sym ec)).
  - (* irrelevant case *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> _]]]].
    destruct (tred_inductive_trans translated e0) as [mdecl [idecl [declared [_ body]]]].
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
    apply EngineSpec.ws_fix_undef. rw tred_trans_unfold_fix in e0.
    destruct (unfold_fix mfix0 idx); [discriminate|reflexivity].
  - (* short fixpoint spine *)
    destruct (trans_fix_spine e) as [mfix0 [spine [-> [-> ->]]]].
    destruct (tred_unfold_trans e0) as [fn0 unf].
    eapply EngineSpec.ws_fix_short; [exact unf|].
    rw nth_error_map in e1. rw nth_error_map.
    destruct (nth_error spine narg); [discriminate|reflexivity].
  - (* stuck fixpoint spine *)
    destruct (trans_fix_spine e) as [mfix0 [spine [-> [-> ->]]]].
    destruct (tred_unfold_trans e0) as [fn0 unf].
    rw nth_error_map in e1.
    destruct (nth_error spine narg) as [x|] eqn:sel; cbn in e1; [|discriminate].
    injection e1 as ea.
    eapply EngineSpec.ws_fix_stuck; [exact unf| |].
    + rw nth_error_map sel. reflexivity.
    + exact (IHne _ _ (spine_argument_typing h sel).1 ea).
  - (* fixpoint on an irrelevant argument *)
    destruct (trans_fix_spine e) as [mfix0 [spine [-> [-> ->]]]].
    destruct (tred_unfold_trans e0) as [fn0 unf].
    rw nth_error_map in e1.
    destruct (nth_error spine narg) as [x|] eqn:sel; cbn in e1; [|discriminate].
    eapply EngineSpec.ws_fix_irrel; [exact unf|exact sel|].
    pose proof unf as unf'. unfold unfold_fix in unf'.
    destruct (nth_error mfix0 idx) as [d|] eqn:declared; [|discriminate].
    injection unf' as en _. subst narg.
    destruct (spine_argument_typing h sel) as [ha hdom].
    destruct (fix_argument_binder wfΣ hInj h declared sel ha hdom) as [na [binder rel]].
    rw tred_fix_relevance_trans declared binder /= in n.
    destruct (relevance_of_sort (aa_sdom x)) eqn:r; [|reflexivity].
    exfalso. apply n. now rw rel.
Qed.

Theorem whnf_s_origin Γ u A :
  typing Σ Γ u A -> whnf_t decls (trans_local Γ) (trans u) -> whnf_s Σ Γ u.
Proof.
  intros h nf. remember (trans u) as raw eqn:e. symmetry in e.
  destruct nf.
  - apply EngineSpec.wf_ne. subst t. exact (whne_s_origin Γ u A h w).
  - destruct u; cbn [trans] in e; try discriminate e;
      try (match type of e with trans_prim _ ?p = _ => destruct p as [? []]; discriminate e end);
      try (match type of e with Ast.mkApps _ [_] = _ =>
        apply (f_equal Ast.isApp) in e; rw tred_mkApps_cons_isApp in e; discriminate e end);
      try (destruct args; cbn in e; try discriminate e;
        apply (f_equal Ast.isApp) in e; rw tred_mkApps_cons_isApp in e; discriminate e).
    apply EngineSpec.wf_sort.
  - destruct (tred_prod_inv e) as [? [? [? [? [-> _]]]]]. apply EngineSpec.wf_prod.
  - destruct (tred_lambda_inv e) as [? [? [? [? [? [-> _]]]]]]. apply EngineSpec.wf_lambda.
  - destruct (trans_spine_view (eq_refl : Ast.isApp (Ast.tInd i u0) = false) e)
      as [hd [spine [-> [nh [[[eh _]|[i' [u' [l [-> _]]]]]|[i' [k [u' [l [_ ef]]]]]]]]]];
      try discriminate ef.
    + rw (tred_ind_inv eh) in h |- *.
      rw (saturated_spine h (inl (existT _ _ (existT _ _ (existT _ _ eq_refl))))).
      apply EngineSpec.wf_ind.
    + rw (saturated_spine h (inl (existT _ _ (existT _ _ (existT _ _ eq_refl))))).
      apply EngineSpec.wf_ind.
  - destruct (trans_spine_view (eq_refl : Ast.isApp (Ast.tConstruct i k u0) = false) e)
      as [hd [spine [-> [nh [[[eh _]|[i' [u' [l [_ ef]]]]]|[i' [k' [u' [l [-> _]]]]]]]]]];
      try discriminate ef.
    + rw (tred_construct_inv eh) in h |- *.
      rw (saturated_spine h (inr (existT _ _ (existT _ _ (existT _ _ (existT _ _ eq_refl)))))).
      apply EngineSpec.wf_construct.
    + rw (saturated_spine h (inr (existT _ _ (existT _ _ (existT _ _ (existT _ _ eq_refl)))))).
      apply EngineSpec.wf_construct.
  - destruct (trans_spine_view (eq_refl : Ast.isApp (Ast.tCoFix mfix idx) = false) e)
      as [hd [spine [-> [nh [[[eh _]|[i [u' [l [_ ef]]]]]|[i [k [u' [l [_ ef]]]]]]]]]];
      try discriminate ef.
    destruct (tred_cofix_inv eh) as [mfix0 [-> _]].
    apply EngineSpec.wf_cofix_app.
Qed.

End Typed.

(** ** (iii) Erased [whnf_s] terms are ready for the driver *)

Lemma head_ready_of_whne_s {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {Γ u} :
  whne_s Σ Γ u -> template_head_ready (trans u) /\ Ast.isLambda (trans u) = false.
Proof.
  induction 1; cbn [trans].
  all: try solve [split; [exact I|reflexivity]].
  - (* application *)
    destruct IHX as [ready nl].
    destruct (trans f) eqn:ef; cbn in ready, nl |- *; try contradiction; try discriminate;
      try solve [repeat split; try assumption; discriminate].
    destruct ready as [nap [nonempty [rf nlf]]]. repeat split; try assumption.
    destruct args; discriminate.
  - destruct IHX as [ready _]. split; [exact ready|reflexivity].
  - split; [|reflexivity]. cbn. rw trans_mkApps.
    apply template_head_ready_mkApps; reflexivity.
  - rw trans_mkApps. split.
    + apply template_head_ready_mkApps; reflexivity.
    + destruct args; reflexivity.
  - rw trans_mkApps. split.
    + apply template_head_ready_mkApps; reflexivity.
    + destruct args; reflexivity.
  - rw trans_mkApps. split.
    + apply template_head_ready_mkApps; reflexivity.
    + destruct args; reflexivity.
Qed.

Theorem head_ready_of_whnf_s {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {Γ u} :
  whnf_s Σ Γ u -> template_head_ready (trans u).
Proof.
  destruct 1; cbn [trans].
  1: exact (proj1 (head_ready_of_whne_s w)).
  all: try exact I.
  all: rw ?trans_mkApps; apply template_head_ready_mkApps; reflexivity.
Qed.
