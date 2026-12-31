(* Distributed under the terms of the MIT license. *)

(** Typed binder renaming for syntax with dependent local contexts. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCases
  PCUICLiftSubst PCUICCtxInst PCUICUnivSubst PCUICConversionBoundary PCUICGlobalEnv
  PCUICConversionChain PCUICWfUniverses PCUICCaseInstantiation PCUICContextSubst
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine PCUICAnnotatedBeta
  PCUICCumulativitySpec PCUICAlphaAdmissible PCUICGuardSpecification PCUICWeakeningTyp
  PCUICClosedTyp PCUICContextConversionTyp PCUICSigmaCalculus PCUICClosed.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICContextConversionTyp
  PCUICWeakeningTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICUniverseComparison
  PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckEliminations
  TemplateCaseContextTransport TemplateConversionFoundations TemplateConversionSimulations
  PCUICConversionCongruence TemplateCaseTyping.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** * Case spine congruence *)

Section Syntax.
Context {cf : checker_flags} (Σ : global_env_ext).

Local Abbreviation same_term := (eq_term empty_global_env Σ).
Local Abbreviation same_context := (All2 (eq_decl empty_global_env Σ)).

Local Lemma case_name_eq_term_napp t t' n :
  same_term t t' ->
  eq_term_upto_univ_napp empty_global_env (eq_universe Σ) (eq_sort Σ) n t t'.
Proof.
  eapply eq_term_upto_univ_empty_impl; intros ? ? e; exact e.
Qed.

Local Lemma case_name_sort_fold Γ Γ' s :
  same_context Γ Γ' ->
  it_sort_of_prod Γ s = it_sort_of_prod Γ' s.
Proof.
  intro h; induction h as [|d d' Γ Γ' hd h ih] in s |- *; [reflexivity|].
  destruct hd; cbn in *; subst; apply ih.
Qed.

Local Lemma case_name_product_fold Γ Γ' s T T' :
  same_context Γ Γ' -> same_term T T' ->
  same_term (it_mkProd_or_LetIn Γ s T) (it_mkProd_or_LetIn Γ' s T').
Proof.
  intro h; induction h as [|d d' Γ Γ' hd h ih] in s, T, T' |- *;
    intro hT; [exact hT|].
  destruct hd; cbn in *; subst; apply ih; constructor; try reflexivity; assumption.
Qed.

Local Lemma case_name_lambda_fold Γ Γ' s T T' t t' :
  same_context Γ Γ' -> same_term T T' -> same_term t t' ->
  same_term (it_mkLambda_or_LetIn Γ T s t) (it_mkLambda_or_LetIn Γ' T' s t').
Proof.
  intro h; induction h as [|d d' Γ Γ' hd h ih] in s, T, T', t, t' |- *;
    intros hT ht; [exact ht|].
  destruct hd; cbn in *; subst; apply ih.
  - constructor; try reflexivity; assumption.
  - constructor; try reflexivity; assumption.
  - apply eq_term_subst; [constructor; [assumption|constructor]|exact hT].
  - constructor; try reflexivity; assumption.
Qed.

Local Lemma case_name_spine_tel Γ Γ' s T T' σ σ' args args' :
  same_context Γ Γ' -> same_term T T' ->
  All2 same_term σ σ' -> All2 same_term args args' ->
  eq_spine same_term (eq_sort Σ)
    (app_spine_tel Γ s T σ args) (app_spine_tel Γ' s T' σ' args').
Proof.
  intros hΓ hT. induction hΓ as [|d d' Γ Γ' hd h ih] in σ, σ', args, args' |- *;
    intros hσ hargs; [constructor|].
  destruct hd; cbn in *; subst.
  - depelim hargs; [constructor|]. constructor.
    + repeat split; try reflexivity.
      * assumption.
      * assert (tail : same_context (List.rev Γ) (List.rev Γ')) by now apply All2_rev.
        rw (case_name_sort_fold _ _ _ tail). reflexivity.
      * apply eq_term_subst; assumption.
      * apply eq_term_subst; [exact hσ|].
        apply case_name_product_fold; [now apply All2_rev|exact hT].
      * assumption.
    + apply ih; [now constructor|assumption].
  - apply ih; [constructor|assumption].
    + apply eq_term_subst; assumption.
    + exact hσ.
Qed.

Local Lemma case_name_spine Γ Γ' s T T' args args' :
  same_context Γ Γ' -> same_term T T' -> All2 same_term args args' ->
  eq_spine same_term (eq_sort Σ)
    (app_spine Γ s T args) (app_spine Γ' s T' args').
Proof.
  intros hΓ hT argsOk. unfold app_spine.
  apply case_name_spine_tel; try assumption; [now apply All2_rev|constructor].
Qed.

Local Lemma case_name_apps t t' args args' :
  same_term t t' -> eq_spine same_term (eq_sort Σ) args args' ->
  same_term (mkApps t args) (mkApps t' args').
Proof.
  intros ht hargs. induction hargs as [|a a' args args' h hargs ih] in t, t', ht |- *; [exact ht|].
  apply ih. destruct h as [[names] [[doms] [[codoms] [dom [cod arg]]]]].
  constructor; try assumption. now apply case_name_eq_term_napp.
Qed.

Local Lemma case_name_subst_context Γ Γ' s s' k :
  same_context Γ Γ' -> All2 same_term s s' ->
  same_context (subst_context s k Γ) (subst_context s' k Γ').
Proof.
  intros hΓ hs. induction hΓ as [|d d' Γ Γ' hd h ih]; [constructor|].
  rw !subst_context_snoc -(All2_length h). constructor; [|exact ih].
  destruct hd; cbn in *; subst; constructor; try assumption; try reflexivity;
    now apply eq_term_subst.
Qed.

Local Lemma case_name_lift_context Γ Γ' n k :
  same_context Γ Γ' ->
  same_context (lift_context n k Γ) (lift_context n k Γ').
Proof.
  intro hΓ. induction hΓ as [|d d' Γ Γ' hd h ih]; [constructor|].
  rw !lift_context_snoc0 -(All2_length h). constructor; [|exact ih].
  destruct hd; cbn in *; subst; constructor; try assumption; try reflexivity;
    now apply eq_term_lift.
Qed.

Local Lemma case_name_context Γ Γ' :
  eq_context_upto_names Γ Γ' -> same_context Γ Γ'.
Proof.
  intro h. eapply All2_impl; [exact h|].
  intros d d' hd. destruct hd; constructor; try assumption; reflexivity.
Qed.

Local Lemma case_name_inst_context params params' u Γ Γ' :
  All2 same_term params params' -> eq_context_upto_names Γ Γ' ->
  same_context (inst_case_context params u Γ) (inst_case_context params' u Γ').
Proof.
  intros pars ctx. unfold inst_case_context.
  apply case_name_subst_context; [|now apply All2_rev].
  apply case_name_context.
  pose proof (inst_case_context_alpha [] u _ _ ctx) as aligned.
  now rewrite /inst_case_context !subst0_context in aligned.
Qed.

Local Lemma case_name_predicate_context ci md id (p p' : predicate term) :
  p.(puinst) = p'.(puinst) -> All2 same_term p.(pparams) p'.(pparams) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci md id) ->
  eq_context_upto_names p'.(pcontext) (ind_predicate_context ci md id) ->
  eq_context_upto_names p.(pcontext) p'.(pcontext) ->
  same_context (case_predicate_context ci md id p) (case_predicate_context ci md id p').
Proof.
  intros inst pars cache cache' same.
  rewrite (case_predicate_context_eq cache) (case_predicate_context_eq cache').
  unfold inst_case_predicate_context. rw inst. now apply case_name_inst_context.
Qed.

Local Lemma case_name_motive Γ Γ' (p p' : predicate term) :
  same_context Γ Γ' -> p.(psort) = p'.(psort) ->
  same_term p.(preturn) p'.(preturn) ->
  same_term (case_motive Γ p) (case_motive Γ' p').
Proof.
  intros hΓ sorts hr. unfold case_motive. rw sorts.
  apply case_name_lambda_fold; [exact hΓ|reflexivity|exact hr].
Qed.

Local Lemma case_name_branch_indices (ind : inductive) md (p p' : predicate term) k cd :
  p.(puinst) = p'.(puinst) -> All2 same_term p.(pparams) p'.(pparams) ->
  All2 same_term (branch_type_spine_args ind md p k cd)
    (branch_type_spine_args ind md p' k cd).
Proof.
  intros inst pars. unfold branch_type_spine_args. rewrite <- inst.
  apply All2_app.
  - apply All2_map. apply All2_refl.
    intros a. apply eq_term_subst; [now apply All2_rev|reflexivity].
  - constructor; [|constructor]. constructor.
    + reflexivity.
    + apply All2_app; [|apply All2_refl; intro x; reflexivity].
      apply All2_map. eapply All2_impl; [exact pars|].
      intros a b cmp. now apply eq_term_lift.
Qed.

Local Lemma case_name_branch_result (ci : case_info) md id (p p' : predicate term) br br' k cd :
  p.(puinst) = p'.(puinst) -> All2 same_term p.(pparams) p'.(pparams) ->
  p.(psort) = p'.(psort) -> same_term p.(preturn) p'.(preturn) ->
  same_context (case_predicate_context ci.(ci_ind) md id p)
    (case_predicate_context ci.(ci_ind) md id p') ->
  same_term
    (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
    (case_branch_type ci.(ci_ind) md id p' br'
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2.
Proof.
  intros inst pars sorts hr hctx.
  rewrite !case_branch_type_snd. apply case_name_apps.
  - apply eq_term_lift. now apply case_name_motive.
  - rw sorts. apply case_name_spine; [now apply case_name_lift_context|reflexivity|].
    now apply case_name_branch_indices.
Qed.

End Syntax.

(** * Rebuilding typed cases *)

Import TemplateConversionJoin.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Local Abbreviation same_term := (eq_term empty_global_env Σ).

Local Lemma case_name_walk {Γ args args' tel} :
  ctx_inst (typing Σ) Γ args tel ->
  All2 (join_retypable (Σ := Σ) Γ) args args' ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ args args' tel.
Proof.
  intros h rel.
  apply (conv_ctx_inst_impl (join_telescope h rel)).
  intros a b A conv.
  split; [exact conv|exact (conv_typing wfΣ _ _ _ _ conv)].
Qed.

Local Lemma case_name_parameter_walk Γ ci md id (p : predicate term)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (shape : wf_predicate md id p)
    (walk : ctx_inst (typing Σ) Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md id p.(puinst)))) :
  ctx_inst (typing Σ) Γ p.(pparams) (List.rev md.(ind_params)@[p.(puinst)]).
Proof.
  assert (size : context_assumptions (List.rev (subst_instance p.(puinst) md.(ind_params))) = #|p.(pparams)|).
  { rw context_assumptions_rev context_assumptions_subst_instance.
    rw (onNpars (on_declared_inductive (wfΣ := wfΣ) declared).1).
    exact (eq_sym (proj1 shape)). }
  unfold ind_telescope in walk. rw subst_instance_app_ctx /app_context rev_app_distr in walk.
  destruct (ctx_inst_app_inv walk) as [parameters _].
  now rw size firstn_app firstn_all Nat.sub_diag /= app_nil_r in parameters.
Qed.

Local Lemma case_name_predicate_wf Γ ci md id (p : predicate term)
    (wfΓ : wf_local Σ Γ)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev md.(ind_params)@[p.(puinst)])) :
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p).
Proof.
  rw (case_predicate_context_eq cache).
  eapply (wf_local_alpha_app (wfΣ := wfΣ)).
  - exact (inst_case_context_alpha _ _ _ _ (eq_context_upto_names_sym cache)).
  - exact (direct_predicate_context_wf wfΣ Γ ci.(ci_ind) md id p.(puinst)
      p.(pparams) wfΓ declared instance parameters).
Qed.

Local Lemma case_name_retype Γ t T U s :
  typing Σ Γ t T -> typing Σ Γ T (tSort s) -> typing Σ Γ U (tSort s) ->
  same_term T U -> typing Σ Γ t U.
Proof.
  intros ht hT hU same.
  eapply type_Conv; [exact ht|exact hU|].
  exact (alpha_convSpec0_closed (wfΣ := wfΣ) hT hU same).
Qed.

Local Lemma case_name_branch Γ ci md id (p p' : predicate term) k cd br br'
    (wfΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ci.(ci_ind), k) md id cd)
    (shape' : wf_predicate md id p')
    (cache' : eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (inst : p.(puinst) = p'.(puinst))
    (sorts : p.(psort) = p'.(psort))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev md.(ind_params)@[p.(puinst)]))
    (parameters' : ctx_inst (typing Σ) Γ p'.(pparams) (List.rev md.(ind_params)@[p'.(puinst)]))
    (walk : conv_ctx_inst (typed_conv (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices))
      (p'.(pparams) ++ p'.(pindices)) (List.rev (ind_telescope md id p.(puinst))))
    (returns' : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p' ⊢
      p'.(preturn) : tSort p'.(psort))
    (branch_cache : eq_context_upto_names br.(bcontext) br'.(bcontext))
    (branch_types : same_term
      (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
      (case_branch_type ci.(ci_ind) md id p' br'
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2)
    (body : forall Δ, join_retypable (Σ := Σ) Δ br.(bbody) br'.(bbody)) :
  branch_judgement (Σ := Σ) Γ ci md id p p.(psort)
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd br ->
  branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd br'.
Proof.
  intros [left_cache [left_wf [left_body left_sort]]].
  assert (right_cache : eq_context_upto_names br'.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)).
  { eapply alpha_eq_trans; [exact (eq_context_upto_names_sym branch_cache)|exact left_cache]. }
  assert (instance' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst)) by now rw -inst.
  pose proof (right_wf := recovered_constructor_context_wf wfΣ wfΓ declared instance'
    parameters' (br := br') right_cache).
  pose proof (right_sort := direct_branch_type_sorting wfΣ Γ ci md id p' k cd br' wfΓ
    declared shape' instance' cache' parameters' returns' right_cache right_wf).
  assert (same_instance :
    cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)).
  { rw inst. apply cmp_universe_instance_refl. intro u; reflexivity. }
  pose proof (move := reconstructed_branch_context_conversion wfΣ wfΓ declared
    instance instance' same_instance parameters parameters' walk left_cache right_cache).
  rewrite ?case_branch_type_fst in left_wf |- *.
  refine (right_cache, (right_wf, (_, right_sort))).
  pose proof (reverse_move := conv_ctx_sym (wfΣ := wfΣ) left_wf right_wf move).
  pose proof (old_body := context_conversion_typing (wfΣ := wfΣ)
    reverse_move right_wf left_body).
  pose proof (old_sort := context_conversion_typing (wfΣ := wfΣ)
    reverse_move right_wf left_sort).
  pose proof (new_body := (conv_typing wfΣ _ _ _ _ (body _ _ old_body)).2).
  rewrite sorts in old_sort.
  exact (case_name_retype _ _ _ _ _ new_body old_sort right_sort branch_types).
Qed.

Local Lemma case_name_walk_all2i {A B C : Type}
    {old : nat -> A -> B -> Type} {new : nat -> A -> C -> Type}
    {rel : B -> C -> Type} {n xs ys zs} :
  All2i old n xs ys -> All2 rel ys zs ->
  (forall k x y z, old k x y -> rel y z -> new k x z) ->
  All2i new n xs zs.
Proof.
  intros h. induction h in zs |- *; intros pairs rebuild; depelim pairs;
    constructor; [eapply rebuild|apply IHh]; eauto.
Qed.

Local Lemma case_name_cache_shape {Γ Γ' Δ : context} :
  eq_context_upto_names Γ Γ' ->
  Forall2 (fun na decl => eq_binder_annot na decl.(decl_name)) (forget_types Γ) Δ ->
  Forall2 (fun na decl => eq_binder_annot na decl.(decl_name)) (forget_types Γ') Δ.
Proof.
  intros h. induction h as [|d d' Γ Γ' hd h ih] in Δ |- *.
  - cbn [forget_types] in *. auto.
  - cbn [forget_types map]. intro shape. inversion shape; subst.
    constructor; [|now apply ih].
    destruct hd; unfold eq_binder_annot in *; cbn in *; congruence.
Qed.

Local Lemma case_name_branches_shape {ctors brs brs'} :
  All2 (fun (b b' : branch term) => eq_context_upto_names b.(bcontext) b'.(bcontext))
    brs brs' ->
  Forall2 wf_branch ctors brs -> Forall2 wf_branch ctors brs'.
Proof.
  intros h. induction h in ctors |- *; intro shape; inversion shape; subst; constructor.
  - unfold wf_branch, wf_branch_gen in *; eapply case_name_cache_shape; eassumption.
  - now apply IHh.
Qed.

Lemma case_name_only_conversion Γ ci (p p' : predicate term) c c' brs brs' T
    (left : typing Σ Γ (tCase ci p c brs) T)
    (inst : p.(puinst) = p'.(puinst)) (sorts : p.(psort) = p'.(psort))
    (cache : eq_context_upto_names p.(pcontext) p'.(pcontext))
    (args : All2 (join_retypable (Σ := Σ) Γ) (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices)))
    (pars : All2 same_term p.(pparams) p'.(pparams))
    (inds : All2 same_term p.(pindices) p'.(pindices))
    (ret : forall Δ, join_retypable (Σ := Σ) Δ p.(preturn) p'.(preturn))
    (ret_names : same_term p.(preturn) p'.(preturn))
    (scrutinee : join_retypable (Σ := Σ) Γ c c')
    (branches : All2 (fun (br br' : branch term) =>
      eq_context_upto_names br.(bcontext) br'.(bcontext) ×
      forall Δ, join_retypable (Σ := Σ) Δ br.(bbody) br'.(bbody)) brs brs')
    (same : same_term (tCase ci p c brs) (tCase ci p' c' brs')) :
  Σ ⨾ Γ ⊢ tCase ci p c brs ≡ tCase ci p' c' brs' : T.
Proof.
  pose proof (wfΓ := typing_wf_local left).
  destruct (PCUICAlphaCase.inversion_tCase left) as
    (md & id & idx & ps & declared & hreturn & hc & hside & hbrs & _).
  destruct hside as
    [hnpars shape instance wfPredicate cacheL allowed relevance walk cofinite eta eidx eSort].
  subst idx ps.
  assert (cacheR : eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) md id)).
  { eapply alpha_eq_trans; [exact (eq_context_upto_names_sym cache)|exact cacheL]. }
  have instance' : consistent_instance_ext Σ md.(ind_universes) p'.(puinst) by now rw -inst.
  assert (shape' : wf_predicate md id p').
  { destruct shape as [num names]. split.
    - now rw -(All2_length pars).
    - now apply (case_name_cache_shape cache). }
  have same_instance : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst).
  { rw inst. apply cmp_universe_instance_refl. intro u; reflexivity. }
  assert (tel : wf_local Σ (Γ ,,, ind_telescope md id p.(puinst))).
  { exact (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared instance).1. }
  pose proof (compared := case_name_walk walk args).
  pose proof (walk' := (conv_ctx_inst_subslet (wfΣ := wfΣ) tel compared).1).
  rewrite inst in walk'.
  pose proof (parsL := case_name_parameter_walk Γ ci md id p declared shape walk).
  pose proof (parsR := case_name_parameter_walk Γ ci md id p' declared shape' walk').
  pose proof (wfR := case_name_predicate_wf Γ ci md id p' wfΓ declared instance' cacheR parsR).
  pose proof (pred_move := predicate_context_conversion_from_spines wfΣ declared shape shape'
    instance instance' wfPredicate wfR cacheL cacheR same_instance compared).
  pose proof (returned := context_conversion_typing (wfΣ := wfΣ)
    (conv_ctx_sym wfPredicate wfR pred_move) wfR hreturn).
  pose proof (hreturn' := (conv_typing wfΣ _ _ _ _ (ret _ _ returned)).2).
  rewrite sorts in hreturn'.
  pose proof (typed_scrut := (conv_typing wfΣ _ _ _ _ (scrutinee _ hc)).2).
  pose proof (indT := type_Ind Σ Γ _ _ _ md id (wf_local_c_of_wf_local wfΓ) declared instance walk).
  pose proof (indT' := type_Ind Σ Γ _ _ _ md id (wf_local_c_of_wf_local wfΓ) declared instance' walk').
  rewrite <- inst in indT'.
  assert (head_cmp : same_term
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ci.(ci_ind) p.(puinst) (p'.(pparams) ++ p'.(pindices)))).
  { constructor; [reflexivity|now apply All2_app]. }
  pose proof (hc' := case_name_retype _ _ _ _ _ typed_scrut indT indT' head_cmp).
  rewrite inst in hc'.
  assert (side' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ ci p' p'.(psort) md id p'.(pindices) (case_predicate_context ci.(ci_ind) md id p')).
  { constructor; try assumption; try reflexivity; now rw -sorts. }
  destruct hbrs as [shape_branches typed_branches].
  pose proof (declared_branches := all2i_declared (n := 0) (ctors := id.(ind_ctors)) declared
    (fun i cd found => found) typed_branches).
  assert (typed_branches' : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ ci p' p'.(psort) md id (case_motive (case_predicate_context ci.(ci_ind) md id p') p') brs').
  { constructor.
    - eapply case_name_branches_shape; [|exact shape_branches].
      eapply All2_impl; [exact branches|]. intros b b' rel. exact rel.1.
    - eapply case_name_walk_all2i; [exact declared_branches|exact branches|].
      intros k cd br br' [declared_cd old_judge] [bcache body].
      refine (case_name_branch Γ ci md id p p' k cd br br' wfΓ declared_cd
      shape' cacheR instance inst sorts parsL parsR compared hreturn' bcache _ body old_judge).
      apply case_name_branch_result; try assumption.
      now apply case_name_predicate_context.
  }
  pose proof (rebuilt := type_Case Σ Γ ci p' c' brs' p'.(pindices) p'.(psort) md id
    declared hreturn' hc' (case_side_conditions_c_of side') (case_branch_typing_c_of typed_branches')
    (case_type_sorting (wfΣ := wfΣ) declared hreturn' side' hc')).
  exact (alpha_admissible_pred (wfΣ := wfΣ) (alpha_case (wfΣ := wfΣ))
    _ 0 _ same _ _ _ left rebuilt).
Qed.

End Typing.

(** * Rebuilding typed recursive blocks *)

Import PCUICEnvironment.

Section NameReconstruction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Assumptions of a recursive block form a local context as soon as the
    declared types have been checked, before rebuilding any of its bodies. *)
Local Lemma wf_recursive_prefix Γ ds Δ :
  wf_local Σ (Γ,,, Δ) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
  wf_local Σ (Γ,,, Δ,,, fix_context_gen #|Δ| ds).
Proof.
  intros prefix checked. induction checked as [|d ds h checked ih] in Δ, prefix |- *.
  - exact prefix.
  - destruct h as [_ [s [sorted [[equals relevance]]]]]. cbn in equals, sorted, relevance.
    subst s.
    assert (extended : wf_local Σ
      ((Γ,,, Δ) ,, vass d.(dname) d.(dsort) (lift0 #|Δ| d.(dtype)))).
    { apply All_local_env_snoc; [exact prefix|].
      split; [exact tt|]. exists d.(dsort). split.
      - exact (weakening Σ Γ Δ _ _ wfΣ prefix sorted).
      - exact (box (conj eq_refl relevance)). }
    rw alpha_app_context_fix_context_gen_cons.
    set (next := vass d.(dname) d.(dsort) (lift0 #|Δ| d.(dtype))) in *.
    specialize (ih (Δ ,,, [next])).
    change (wf_local Σ (Γ ,,, (Δ ,,, [next])) ->
      wf_local Σ (Γ ,,, (Δ ,,, [next]) ,,, fix_context_gen (S #|Δ|) ds)) in ih.
    rw !(app_context_assoc Γ Δ [next]) in ih.
    exact (ih extended).
Qed.

Definition recursive_name_component (d e : def sort term) : Type :=
  (forall Γ T, Σ ⨾ Γ ⊢ d.(dtype) : T -> Σ ⨾ Γ ⊢ d.(dtype) ≡ e.(dtype) : T) ×
  (forall Γ T, Σ ⨾ Γ ⊢ d.(dbody) : T -> Σ ⨾ Γ ⊢ d.(dbody) ≡ e.(dbody) : T) ×
  Box (d.(rarg) = e.(rarg)) ×
  Box (eq_binder_annot d.(dname) e.(dname)) ×
  Box (d.(dsort) = e.(dsort)).

(** Rebuild a recursive definition's body in the rebuilt block context. The
    original context gives the conversion of the bodies and the new context
    is obtained by converting the types of the recursive assumptions. *)
Local Lemma rebuild_recursive_block Γ ds es :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ->
  All2 recursive_name_component ds es ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) es ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ×
  conv_mfixpoint (fun Δ a b A => Σ ⨾ Δ ⊢ a ≡ b : A) (eq_sort Σ) Γ ds es.
Proof.
  intros local types bodies paired.
  assert (type_comparisons : All2 (fun d e =>
    (Σ ⨾ Γ ⊢ d.(dtype) ≡ e.(dtype) : tSort d.(dsort)) ×
    (Σ ⨾ Γ ⊢ e.(dtype) : tSort d.(dsort)) ×
    eq_binder_annot d.(dname) e.(dname) ×
    eq_sort Σ d.(dsort) e.(dsort)) ds es).
  { eapply All2_impl; [exact (All2_All_mix_left types paired)|].
    intros d e [typed [type_step [body_step [arg [names sorts]]]]].
    destruct typed as [_ [s [sorted [[equals relevance]]]]]. cbn in equals, sorted.
    subst s. pose proof (type_step _ _ sorted) as compared.
    exact (compared, ((conv_typing wfΣ _ _ _ _ compared).2, (unbox names,
      eq_ind _ (eq_sort Σ d.(dsort)) (eq_sort_refl _) _ (unbox sorts)))). }
  assert (new_types : All (on_def_type (lift_typing1 (typing Σ)) Γ) es).
  { eapply All2_All_right.
    { exact (All2_All_mix_left types (All2_prod _ _ _ _ paired type_comparisons)). }
    intros d e [typed [[_ [_ [_ [[names] [sorts]]]]] [_ [new_sort _]]]].
    destruct typed as [_ [s [sorted [[equals relevance]]]]]. cbn in equals, relevance.
    split; [exact tt|]. exists d.(dsort). split; [exact new_sort|].
    constructor. split; [symmetry; exact sorts|].
    change (d.(dname).(binder_relevance) = e.(dname).(binder_relevance)) in names.
    now rw -names equals. }
  pose proof (alpha_wf_local_fix_context local bodies) as old_local.
  pose proof (wf_recursive_prefix Γ es [] local new_types) as new_local.
  pose proof (alpha_fix_context_cc (wfΣ := wfΣ) old_local type_comparisons) as contexts.
  pose proof (conv_ctx_sym (wfΣ := wfΣ) old_local new_local contexts) as moved.
  assert (len : #|fix_context es| = #|fix_context ds|).
  { rw !fix_context_length. symmetry. exact (All2_length paired). }
  assert (body_comparisons : conv_mfixpoint (fun Δ a b A => Σ ⨾ Δ ⊢ a ≡ b : A)
      (eq_sort Σ) Γ ds es).
  { eapply All2_impl; [exact (All2_All_mix_left bodies (All2_prod _ _ _ _ paired type_comparisons))|].
    intros d e [typed [[type_step [body_step [arg [names sorts]]]] [type_comp [_ [_ sort_comp]]]]].
    exact (type_comp, (body_step _ _ (unlift_TermTyp typed), (arg, (names, box sort_comp)))). }
  split; [exact new_types|split; [|exact body_comparisons]].
  eapply All2_All_right.
  { exact (All2_All_mix_right new_types (All2_All_mix_left bodies body_comparisons)). }
  intros d e [[typed [type_comp [body_comp [arg [names sorts]]]]] checked].
  destruct checked as [_ [s [sorted [[equals relevance]]]]]. cbn in equals, sorted, relevance.
  subst s.
  pose proof (context_conversion_typing (wfΣ := wfΣ) moved new_local
    (conv_typing wfΣ _ _ _ _ body_comp).2) as old_body.
  assert (new_sort : Σ ⨾ Γ,,, fix_context es ⊢ lift0 #|fix_context es| e.(dtype) : tSort e.(dsort)).
  { exact (weakening Σ Γ (fix_context es) _ _ wfΣ new_local sorted). }
  assert (lifted : Σ ⨾ Γ,,, fix_context es ⊢ lift0 #|fix_context es| d.(dtype)
      ≡ lift0 #|fix_context es| e.(dtype) : tSort d.(dsort)).
  { exact (weakening_convSpec0_0 (wfΣ := wfΣ) (Γ' := fix_context es) new_local
      (wf_local_closed_context (wfΣ := wfΣ) local) type_comp). }
  split.
  - eapply type_Conv; [|exact (conv_typing wfΣ _ _ _ _ lifted).2|exact lifted]. now rw len.
  - exists e.(dsort). exact (new_sort, box (conj I relevance)).
Qed.

(** Renaming binder names rebuilds a fixpoint conversion from the conversions
    of its definition types and bodies. An obligation check is supplied by
    the particular guard, because the general guard laws do not transport
    obligations along changes of names. *)
Lemma rebuild_fix_names Γ ds es i T :
  upto_names (tFix ds i) (tFix es i) ->
  (wf_fixpoint_typing Σ ds -> wf_fixpoint_typing Σ es) ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ es) ->
  All2 recursive_name_component ds es ->
  Σ ⨾ Γ ⊢ tFix ds i : T ->
  Σ ⨾ Γ ⊢ tFix ds i ≡ tFix es i : T.
Proof.
  intros same wellformed obligations paired typed.
  destruct (inversion_tFix (wfΣ := wfΣ) typed)
    as [d [local [guard [selected [types [bodies [wff obs]]]]]]].
  destruct (rebuild_recursive_block Γ ds es local types bodies paired)
    as [new_types [new_bodies compared]].
  eapply (conv_retarget (wfΣ := wfΣ)); [|exact typed].
  eapply conv_Fix; try eassumption.
  - exact (fix_guard_eq_term Σ Γ ds es i same guard).
  - exact (wellformed wff).
Qed.

End NameReconstruction.

Section WellformednessNames.
Context {cf : checker_flags}.
Local Definition names_shape_eq :=
  @eq_term cf empty_global_env (global_constraints empty_global_env).
Local Definition names_decl_eq (d e : context_decl) : Type :=
  names_shape_eq d.(decl_type) e.(decl_type) ×
  rel_option names_shape_eq d.(decl_body) e.(decl_body).

Local Lemma upto_names_shape t u : upto_names t u -> names_shape_eq t u.
Proof.
  unfold names_shape_eq, eq_term, upto_names.
  eapply eq_term_upto_univ_empty_impl; intros ? ? ->; reflexivity.
Qed.

Local Lemma lambda_names t u : names_shape_eq t u -> isLambda_up t = isLambda_up u.
Proof.
  unfold names_shape_eq, eq_term.
  induction t in u |- *; intro same; depelim same; cbn [isLambda_up]; eauto.
Qed.

Local Lemma inductive_head_names t u : names_shape_eq t u ->
  option_map (fun v => (fst v).(inductive_mind)) (destInd (strip_up t)) =
  option_map (fun v => (fst v).(inductive_mind)) (destInd (strip_up u)).
Proof.
  unfold names_shape_eq, eq_term.
  induction t in u |- *; intro same; depelim same; cbn [strip_up destInd option_map]; eauto.
Qed.

Local Lemma telescope_names t u Γ Δ :
  names_shape_eq t u ->
  All2 names_decl_eq Γ Δ ->
  let '(Γ', a) := decompose_prod_assum_up Γ t in
  let '(Δ', b) := decompose_prod_assum_up Δ u in
  All2 names_decl_eq Γ' Δ' × names_shape_eq a b.
Proof.
  unfold names_shape_eq, eq_term.
  induction t in u, Γ, Δ |- *; intros same ctx; depelim same;
    cbn [decompose_prod_assum_up];
    try solve [split; [exact ctx|constructor; assumption]].
  - apply IHt. all: assumption.
  - apply IHt2; [assumption|]. constructor; [|exact ctx].
    split; [assumption|constructor].
  - apply IHt3; [assumption|]. constructor; [|exact ctx].
    split; [assumption|constructor; assumption].
Qed.

Local Lemma subst_names_context v w Γ Δ k :
  names_shape_eq v w ->
  All2 names_decl_eq Γ Δ ->
  All2 names_decl_eq (subst_context [v] k Γ) (subst_context [w] k Δ).
Proof.
  intros valued ctx.
  induction ctx as [|d e Γ Δ [ty body] rest ih]; [constructor|].
  rw !subst_context_snoc. unfold snoc.
  rewrite (All2_length rest). constructor; [|exact ih].
  split.
  - now apply eq_term_subst; [constructor; [exact valued|constructor]|].
  - unfold subst_decl. rw -!map_decl_body. destruct body; cbn [option_map]; constructor.
    now apply eq_term_subst; [constructor; [exact valued|constructor]|].
Qed.

Local Lemma smashed_names Γ Δ Γ' Δ' :
  All2 names_decl_eq Γ Δ -> All2 names_decl_eq Γ' Δ' ->
  All2 names_decl_eq (smash_context Γ Γ') (smash_context Δ Δ').
Proof.
  intros acc source. induction source as [|d e Γ' Δ' [ty body] rest ih] in Γ, Δ, acc |- *;
    [exact acc|].
  destruct d as [na [v|] A s], e as [na' [w|] B t]; cbn in body, ty;
    depelim body; cbn [smash_context].
  - apply ih. now apply subst_names_context.
  - apply ih. apply All2_app; [exact acc|].
    constructor; [split; [exact ty|constructor]|constructor].
Qed.

Local Lemma check_fix_def_names d e :
  names_shape_eq d.(dtype) e.(dtype) ->
  d.(rarg) = e.(rarg) ->
  check_one_fix d = check_one_fix e.
Proof.
  intros types arg.
  have telescopes := telescope_names _ _ [] [] types All2_nil.
  destruct (decompose_prod_assum_up [] d.(dtype)) as [Γ a] eqn:left.
  destruct (decompose_prod_assum_up [] e.(dtype)) as [Δ b] eqn:right.
  destruct telescopes as [view _].
  pose proof (All2_rev _ _ _ _ _ (smashed_names [] [] Γ Δ All2_nil view)) as smashed.
  destruct d, e. cbn in left, right, arg |- *. subst rarg0.
  unfold check_one_fix. cbn. rw left right.
  destruct (nth_error (List.rev (smash_context [] Γ)) rarg) as [l|] eqn:found.
  - destruct (All2_nth_error_Some _ _ smashed found) as [r [selected [ty _]]].
    rw selected.
    pose proof (inductive_head_names _ _ ty).
    destruct (destInd (strip_up l.(decl_type))) as [[[kl il] ul]|],
      (destInd (strip_up r.(decl_type))) as [[[kr ir] ur]|]; exact H.
  - assert (selected : nth_error (List.rev (smash_context [] Δ)) rarg = None).
    { apply nth_error_None. apply nth_error_None in found.
      now rw -(All2_length smashed). }
    now rw selected.
Qed.

(** The well-formedness check reads only the recursive positions and the
    heads of the corresponding type domains, with telescope lets expanded. *)
Lemma wf_fixpoint_names Σ ds es i :
  upto_names (tFix ds i) (tFix es i) ->
  wf_fixpoint Σ ds = wf_fixpoint Σ es.
Proof.
  unfold upto_names. intro same. depelim same.
  match goal with H : eq_mfixpoint _ _ _ _ |- _ => rename H into paired end.
  unfold wf_fixpoint, wf_fixpoint_gen.
  assert (view :
    map check_one_fix ds = map check_one_fix es /\
    forallb (isLambda_up ∘ dbody) ds = forallb (isLambda_up ∘ dbody) es).
  { induction paired as [|d e ds es [type [body [[arg] _]]] rest [checks lambdas]];
      [now split|].
    cbn [map forallb]. split.
    - now rw (check_fix_def_names _ _ (upto_names_shape _ _ type) arg) checks.
    - change (isLambda_up d.(dbody) && forallb (isLambda_up ∘ dbody) ds =
        isLambda_up e.(dbody) && forallb (isLambda_up ∘ dbody) es).
      now rw (lambda_names _ _ (upto_names_shape _ _ body)) lambdas. }
  destruct view as [checks lambdas]. now rw checks lambdas.
Qed.

Lemma fix_result_sort_names t u n : upto_names t u ->
  fix_result_sort n t = fix_result_sort n u.
Proof.
  induction t in u, n |- *; intro same; depelim same;
    cbn [fix_result_sort]; try reflexivity; eauto.
  destruct n; [now subst|eauto].
Qed.
Lemma common_fix_result_sort_names (Σ : global_env_ext) ds es i :
  upto_names (tFix ds i) (tFix es i) ->
  common_fix_result_sort Σ ds -> common_fix_result_sort Σ es.
Proof.
  unfold upto_names at 1. intros same [s common]. depelim same.
  match goal with H : eq_mfixpoint _ _ _ _ |- _ => rename H into paired end.
  exists s. induction paired as [|d e ds es [type [body [[arg] sorts]]] rest ih].
  - constructor.
  - inversion common as [|? ? [r [read eq]] tail]; subst.
    constructor; [|exact (ih tail)]. exists r. split; [|exact eq].
    rw -arg -(fix_result_sort_names _ _ _ type). exact read.
Qed.

Lemma wf_fixpoint_typing_names (Σ : global_env_ext) ds es i :
  upto_names (tFix ds i) (tFix es i) ->
  wf_fixpoint_typing Σ ds -> wf_fixpoint_typing Σ es.
Proof.
  intros same [shape sorts]. split.
  - now rw -(wf_fixpoint_names Σ.1 ds es i same).
  - intros disabled. eapply common_fix_result_sort_names;
      [exact same|now apply sorts].
Qed.

End WellformednessNames.
