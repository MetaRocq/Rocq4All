(* Distributed under the terms of the MIT license. *)
(** Typing of computational eliminator reducts, recovered from input typing. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICTyping PCUICCumulativitySpec PCUICLiftSubst PCUICUnivSubst PCUICUnivSubstitutionConv PCUICEquality
  PCUICClosed PCUICContextSubst PCUICCaseInstantiation PCUICAnnotatedBeta
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICSubslet PCUICSubstitution PCUICCtxInst PCUICSubstCongr
  PCUICAnnotatedProjection PCUICAnnotatedSmash PCUICFixTyping
  PCUICBranchInstantiation PCUICIrrelevantIota PCUICAnnotatedSpine PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICEndpointTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalSound PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ComputationalReductionTyping.
Import ComputationalSoundness.

Lemma conv_subslet_head_comparison {cf : checker_flags} {Σ : global_env_ext}
    {Γ a b ss ss' Δ} :
  conv_subslet (Σ := Σ) Γ (a :: ss) (b :: ss') Δ ->
  ∑ T, cumulSpec0 typing Σ Γ Conv a b T.
Proof. intro h. depelim h; eexists; eassumption. Qed.

Lemma constructor_telescope_typing {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ind k u args T md id cd} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)).
Proof.
  intros hd ht. depind ht.
  - assert (mdecl = md /\ idecl = id /\ cdecl = cd) as [-> [-> ->]].
    { pose proof hd as hg. pose proof d as hg'.
      unshelve eapply declared_constructor_to_gen in hg; tea.
      unshelve eapply declared_constructor_to_gen in hg'; tea.
      pose proof (declared_constructor_inj hg' hg). intuition congruence. }
    assumption.
  - eauto.
Qed.

(** Transport the recovered constructor telescope across compared instances. *)
Lemma constructor_telescope_at_compared_instance {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ind k u v args T md id cd} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  consistent_instance_ext Σ md.(ind_universes) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd v)).
Proof.
  intros hd ht hv he.
  pose proof (constructor_telescope_typing wfΣ hd ht) as ha.
  unfold cstr_telescope in ha |- *.
  rw -subst_instance_app_ctx in ha.
  rw -subst_instance_app_ctx.
  exact (ctx_inst_instances (ept_ind_lookup (proj1 hd))
    (constructor_instance_consistent hd ht) hv he (typing_wf_local ht)
    (ept_cstr_telescope_decl hd) ha).
Qed.

(** The computational instance check permits semantically equal universes.
    The constructor conclusion must still align with the predicate's family;
    all argument typing is recovered from the source. *)
Theorem iota_reduct_typing_checked_instance {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ ci k u args p brs br md id cd T} :
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  declared_constructor Σ (ci.(ci_ind), k) md id cd ->
  normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true ->
  cstr_node_type ci.(ci_ind) md cd p.(puinst) args =
    tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  nth_error brs k = Some br ->
  typing Σ Γ (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros ht hd eu enode hbr.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _) eu) as hu.
  destruct (annotated_case_parts ht) as [ps [md' [id' [hdi [hp [hc [hs hb]]]]]]].
  assert (md' = md /\ id' = id) as [-> ->].
  { pose proof hdi as hg'. pose proof (proj1 hd) as hg.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  assert (hv : consistent_instance_ext Σ md.(ind_universes) p.(puinst)).
  { destruct hs; assumption. }
  pose proof (constructor_telescope_at_compared_instance wfΣ hd hc hv hu) as hargs.
  pose proof (case_type_sorting hdi hp hs hc) as hsort.
  pose proof (iota_rel_endpoints hdi hu hc (proj2 hd) hargs enode hp hs hb hsort hbr)
    as [hsource hred].
  eapply typing_along_cumul_path; [|exact hred].
  exact (typing_unique_path wfΣ _ _ _ _ hsource ht).
Qed.

Theorem iota_reduct_typing_aligned {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ ci k u args p brs br md id cd T} :
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  declared_constructor Σ (ci.(ci_ind), k) md id cd ->
  u = p.(puinst) ->
  cstr_node_type ci.(ci_ind) md cd p.(puinst) args =
    tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  nth_error brs k = Some br ->
  typing Σ Γ (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros ht hd -> enode hbr.
  eapply iota_reduct_typing_checked_instance; [exact wfΣ|exact ht|exact hd| |exact enode|exact hbr].
  apply normal_instance_eqb_spec.
  apply cmp_universe_instance_refl; intro z; reflexivity.
Qed.

(** All typing premises of irrelevant iota are recovered from the source
    and endpoint typing of the guard comparison. The semantic guard is the
    obligation supplied by comparison soundness, not a reduct-typing premise. *)
Theorem irrelevant_iota_reduct_typing_from_guard {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ci p c brs T s}
    (d : PCUICDeepNormal.irrelevant_case_data Σ Γ ci p c brs) :
  typing Σ Γ (tCase ci p c brs) T ->
  cumulSpec0 typing Σ (PCUICDeepNormal.ic_context d) Conv
    (PCUICDeepNormal.ic_left d) (PCUICDeepNormal.ic_right d) (tSort s) ->
  typing Σ Γ (PCUICDeepNormal.ic_reduct d) T.
Proof.
  intros ht hguard.
  destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  assert (md = PCUICDeepNormal.ic_mdecl d /\ id = PCUICDeepNormal.ic_idecl d) as [-> ->].
  { pose proof hd as hg. pose proof (PCUICDeepNormal.ic_declared d) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'). intuition congruence. }
  assert (eps : p.(psort) = ps) by (destruct hs; assumption). subst ps.
  assert (hcd : nth_error (PCUICDeepNormal.ic_idecl d).(ind_ctors) 0 =
    Some (PCUICDeepNormal.ic_cdecl d)).
  { rw (PCUICDeepNormal.ic_one_constructor d). reflexivity. }
  assert (hbr : nth_error brs 0 = Some (PCUICDeepNormal.ic_branch d)).
  { exact (f_equal (fun bs => nth_error bs 0) (PCUICDeepNormal.ic_one_branch d)). }
  pose proof (case_type_sorting hd hp hs hc) as hsort.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hguard).1 as hguard_sort.
  pose proof (iota_irrel_endpoints hd (PCUICDeepNormal.ic_relevance d)
    (PCUICDeepNormal.ic_elimination d) hc hp hs hb hsort hcd hbr
    hguard_sort hguard) as [hsource hred].
  eapply typing_along_cumul_path;
    [exact (typing_unique_path wfΣ _ _ _ _ hsource ht)|exact hred].
Qed.

Section CofixProjections.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {Γ : context} {ind : inductive} {md : mutual_inductive_body}
  {id : one_inductive_body} {cd : constructor_body} {u : Instance.t}
  {pars : list term} {mfix : mfixpoint} {idx narg : nat} {fn : term}
  {args : list app_annot}.
Let c := mkApps (tCoFix mfix idx) args.
Let c' := mkApps fn args.
Context (hd : declared_constructor Σ (ind, 0) md id cd).
Context (hps : on_projections md ind.(inductive_mind) ind.(inductive_ind)
  id id.(ind_indices) cd).
Context (hu : consistent_instance_ext Σ md.(ind_universes) u).
Context (hc : typing Σ Γ c (tInd ind u pars)).
Context (hlen : #|pars| = md.(ind_npars)).
Context (hip : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params)))).
Context (eu : unfold_cofix mfix idx = Some (narg, fn)).
Let fields := smash_context [] (md.(ind_params) ,,, cd.(cstr_args)).
Let nfields := context_assumptions cd.(cstr_args).
Let rprojs x k := record_projections ind md.(ind_npars) u pars
  (map (fun pd => subst_instance_sort u pd.(proj_sort)) id.(ind_projs)) x k.

(** Earlier fields justify the change of scrutinee in the next field's type.
    No unfolding conversion for the bare cofixpoint is assumed. *)
Lemma cofix_projection_prefix_comparison k : k <= nfields ->
  conv_subslet (Σ := Σ) Γ (rprojs c k ++ List.rev pars)
    (rprojs c' k ++ List.rev pars)
    (subst_instance u (skipn (nfields - k) fields)).
Proof.
  pose proof (unfold_cofix_apps_typing hc eu) as hc'.
  induction k as [|k ih]; intro hk.
  - cbn [rprojs record_projections app]. rw Nat.sub_0_r.
    unfold fields, nfields. rw projection_parameters_suffix.
    apply conv_subslet_refl. exact (projection_parameters_subslet hd hps hu hc hlen hip).
  - specialize (ih ltac:(lia)).
    assert (hplen : #|id.(ind_projs)| = nfields) by exact (on_projs_all _ _ _ _ _ _ hps).
    destruct (nth_error id.(ind_projs) k) as [pd|] eqn:hpd.
    2:{ apply nth_error_None in hpd. lia. }
    destruct (projection_field_data (c := c) hd hps hlen hpd ltac:(lia))
      as [na [A [hfield hinst]]].
    change (nth_error fields (nfields - S k) = Some (vass na pd.(proj_sort) A)) in hfield.
    destruct (projection_field_data (c := c') hd hps hlen hpd ltac:(lia))
      as [na' [A' [hfield' hinst']]].
    rw hfield in hfield'. inversion hfield'; subst na' A'.
    assert (hskip : skipn (nfields - S k) fields =
      vass na pd.(proj_sort) A :: skipn (nfields - k) fields).
    { rw (annotated_skipn_nth _ _ _ hfield). f_equal. f_equal. lia. }
    pose proof (projection_prefix_subslet hd hps hu hc hlen hip (S k) hk) as hsl.
    pose proof (projection_prefix_subslet hd hps hu hc' hlen hip (S k) hk) as hsr.
    rw hskip in hsl, hsr.
    cbn [subst_instance subst_instance_context map_context_su] in hsl, hsr.
    cbn [record_projections] in hsl, hsr.
    rw nth_error_map hpd in hsl, hsr. cbn [option_map app] in hsl, hsr.
    pose proof (annotated_subslet_ass_head hsl) as htl.
    pose proof (annotated_subslet_ass_head hsr) as htr.
    pose proof (projection_fields_wf hd hps hu hc hlen hip) as hw.
    assert (hn : nth_error (Γ ,,, subst_instance u fields) (nfields - S k) =
      Some (vass na (subst_instance_sort u pd.(proj_sort)) A@[u])).
    { rw nth_error_app_lt; [rw subst_instance_length; exact (nth_error_Some_length hfield)|].
      change (nth_error (map (subst_instance u) fields) (nfields - S k) =
        Some (vass na (subst_instance_sort u pd.(proj_sort)) A@[u])).
      now rw nth_error_map hfield. }
    pose proof (All_local_env_nth_error hw hn) as hj.
    assert (hsuffix : skipn (S (nfields - S k)) (Γ ,,, subst_instance u fields) =
      Γ ,,, subst_instance u (skipn (nfields - k) fields)).
    { unfold app_context. rw skipn_app.
      assert (hnlen : S (nfields - S k) <= #|subst_instance u fields|).
      { rw subst_instance_length. pose proof (nth_error_Some_length hfield). lia. }
      rw (proj2 (Nat.sub_0_le _ _) hnlen). cbn [skipn].
      change (skipn (S (nfields - S k)) (map (subst_instance u) fields) ++ Γ =
        map (subst_instance u) (skipn (nfields - k) fields) ++ Γ).
      rw -map_skipn. f_equal. f_equal. f_equal. lia. }
    rw hsuffix in hj.
    pose proof (typing_subst_congr_list (typing_wf_local hc) ih (unlift_TypUniv hj)) as cty.
    cbn [subst] in cty.
    assert (hdp : declared_projection Σ (mkProjection ind md.(ind_npars) k) md id cd pd)
      by exact (conj hd (conj hpd eq_refl)).
    assert (hsort : typing Σ Γ (subst0 (c :: List.rev pars) pd.(proj_type)@[u])
      (tSort (subst_instance_sort u pd.(proj_sort))))
      by exact (declared_projection_sorting hdp hc hlen hip).
    rw -(hinst u hu) -(hinst' u hu) in cty.
    pose proof (conversion_retype wfΣ cty hsort) as cty'.
    assert (hright : typing Σ Γ
      (tProj (mkProjection ind md.(ind_npars) k) u pars
        (subst_instance_sort u pd.(proj_sort)) c')
      (subst0 (c :: List.rev pars) pd.(proj_type)@[u])).
    { eapply type_Cumul; [exact (declared_projection_typing hdp hc' hlen hip)|exact hsort|].
      now apply cumul_Sym. }
    assert (hnode : cumulSpec0 typing Σ Γ Conv
      (tProj (mkProjection ind md.(ind_npars) k) u pars
        (subst_instance_sort u pd.(proj_sort)) c)
      (tProj (mkProjection ind md.(ind_npars) k) u pars
        (subst_instance_sort u pd.(proj_sort)) c')
      (subst0 (c :: List.rev pars) pd.(proj_type)@[u])).
    { eapply cumul_cofix_proj;
        [exact (declared_projection_typing hdp hc hlen hip)|exact hright|exact eu]. }
    rw (hinst u hu) in hnode.
    rw hskip. cbn [subst_instance subst_instance_context map_context_su].
    unfold rprojs. cbn [record_projections]. rw nth_error_map hpd. cbn [option_map app].
    eapply conv_subslet_ass; [exact ih|exact htl|exact htr|exact hnode].
Qed.

End CofixProjections.

(** Dependent cofix projection reduction preserves the caller's assigned
    type, including converted assignments and converted sort annotations. *)
Theorem cofix_projection_reduct_typing {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ p u pars s mfix idx args narg fn T} :
  typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  typing Σ Γ (tProj p u pars s (mkApps fn args)) T.
Proof.
  intros ht eu.
  destruct (annotated_projection_inversion ht)
    as [md [id [cd [pd [hd [cu [hc [hlen [hi [hs [hcompat hr]]]]]]]]]]].
  pose proof (unfold_cofix_apps_typing hc eu) as hc'.
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] hbound] _]].
  pose proof (cofix_projection_prefix_comparison (wfΣ := wfΣ)
    (proj1 hd) hps cu hc hlen hi eu (S p.(proj_arg)) ltac:(lia)) as hprefix.
  cbn [record_projections] in hprefix.
  rw nth_error_map (proj1 (proj2 hd)) in hprefix. cbn [option_map app] in hprefix.
  assert (ep : mkProjection p.(proj_ind) md.(ind_npars) p.(proj_arg) = p).
  { rw (proj2 (proj2 hd)). destruct p; reflexivity. }
  rw ep in hprefix.
  destruct (conv_subslet_head_comparison hprefix) as [U hnode].
  pose proof (declared_projection_typing hd hc hlen hi) as hl.
  pose proof (conversion_retype wfΣ hnode hl) as hnode'.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hnode').2 as hright_left.
  pose proof (declared_projection_typing hd hc' hlen hi) as hright_right.
  pose proof (declared_projection_sorting hd hc' hlen hi) as hsort_right.
  assert (hsort_right' : typing Σ Γ
    (subst0 (mkApps fn args :: List.rev pars) pd.(proj_type)@[u]) (tSort s)).
  { eapply type_Cumul; [exact hsort_right| |].
    - apply type_Sort; [exact (typing_wf_local hc)|exact (typing_wf_sort wfΣ hs)].
    - apply cumul_Sort; [exact (typing_wf_local hc)
      |exact (typing_wf_sort wfΣ hsort_right)|exact (typing_wf_sort wfΣ hs)|exact hcompat]. }
  pose proof (typing_types_comparison wfΣ hright_right hright_left hsort_right') as ctype.
  apply hr. eapply type_Cumul; [|exact hs|exact ctype].
  eapply type_Proj; eassumption.
Qed.

Theorem cofix_projection_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ p u pars s mfix idx args narg fn T} :
  typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  cumulSpec0 typing Σ Γ Conv
    (tProj p u pars s (mkApps (tCoFix mfix idx) args))
    (tProj p u pars s (mkApps fn args)) T.
Proof.
  intros ht eu. eapply cumul_cofix_proj;
    [exact ht|exact (cofix_projection_reduct_typing wfΣ ht eu)|exact eu].
Qed.

Lemma subst_scrutinee_independent_return c σ R :
  subst0 (c :: σ) (lift0 1 R) = subst0 σ R.
Proof.
  change (subst0 ([c] ++ σ) (lift0 1 R) = subst0 σ R).
  rw subst_app_decomp. cbn [map].
  rw (simpl_subst_k [lift0 #|σ| c] R 0 1 eq_refl). reflexivity.
Qed.

Lemma case_result_type_independent_scrutinee {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ ci p c c' ps md id R} :
  declared_inductive Σ ci.(ci_ind) md id ->
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id p.(pindices)
    (case_predicate_context ci.(ci_ind) md id p) ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  typing Σ Γ c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  p.(preturn) = lift0 1 R ->
  cumulSpec0 typing Σ Γ Conv
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c') (tSort ps).
Proof.
  intros hd hp hs hc hc' ereturn.
  destruct (case_predicate_spine_subst_split (typing_wf_local hc) hd hs hc)
    as [na [sd [ty [Δidx [sind [hctx [hidx hrest]]]]]]].
  assert (hcs : context_subst (case_predicate_context ci.(ci_ind) md id p)
    (p.(pindices) ++ [c]) (c :: sind)).
  { rw hctx. now constructor. }
  assert (hcs' : context_subst (case_predicate_context ci.(ci_ind) md id p)
    (p.(pindices) ++ [c']) (c' :: sind)).
  { rw hctx. now constructor. }
  pose proof (case_type_beta hd hp hs hc hcs) as hb.
  pose proof (case_type_beta hd hp hs hc' hcs') as hb'.
  rw ereturn subst_scrutinee_independent_return in hb.
  rw ereturn subst_scrutinee_independent_return in hb'.
  eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local hc))|exact hb|].
  apply cumul_Sym. exact hb'.
Qed.

(** The return can mention indices and ambient variables, but does not mention
    the scrutinee binder. This is a syntactic constraint, not reduct typing. *)
Theorem cofix_case_reduct_typing_nondependent_return {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ci p mfix idx args narg fn brs T R} :
  typing Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) T ->
  unfold_cofix mfix idx = Some (narg, fn) -> p.(preturn) = lift0 1 R ->
  typing Σ Γ (tCase ci p (mkApps fn args) brs) T.
Proof.
  intros ht eu ereturn.
  destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (unfold_cofix_apps_typing hc eu) as hc'.
  pose proof (case_type_sorting hd hp hs hc) as hsort.
  pose proof (case_type_sorting hd hp hs hc') as hsort'.
  pose proof (case_result_type_independent_scrutinee wfΣ hd hp hs hc hc' ereturn) as ctype.
  assert (hsource : typing Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs)
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices)
      (mkApps (tCoFix mfix idx) args))) by (eapply type_Case; eassumption).
  eapply typing_along_cumul_path;
    [exact (typing_unique_path wfΣ _ _ _ _ hsource ht)|].
  eapply type_Cumul; [eapply type_Case; eassumption|exact hsort|].
  now apply cumul_Sym.
Qed.

(** A closed return makes both dependent applications reduce to the same
    return term. This discharges cofix-case typing without assuming a
    conversion between the cofixpoint and its unfolding. *)
Theorem cofix_case_reduct_typing_closed_return {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ci p mfix idx args narg fn brs T} :
  typing Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) T ->
  unfold_cofix mfix idx = Some (narg, fn) -> closedn 0 p.(preturn) = true ->
  typing Σ Γ (tCase ci p (mkApps fn args) brs) T.
Proof.
  intros ht eu hclosed.
  eapply (cofix_case_reduct_typing_nondependent_return wfΣ ht eu
    (R := p.(preturn))).
  symmetry. now apply lift_closed.
Qed.

End ComputationalReductionTyping.

Print Assumptions ComputationalReductionTyping.iota_reduct_typing_checked_instance.
Print Assumptions ComputationalReductionTyping.irrelevant_iota_reduct_typing_from_guard.
Print Assumptions ComputationalReductionTyping.cofix_projection_reduct_typing.
Print Assumptions ComputationalReductionTyping.cofix_projection_comparison_sound.
Print Assumptions ComputationalReductionTyping.cofix_case_reduct_typing_nondependent_return.
