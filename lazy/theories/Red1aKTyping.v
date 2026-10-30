(* Distributed under the terms of the MIT license. *)
(** * Red1aKTyping.v — subject reduction for [red1a_k] (plan LAZY_URP_NOFUEL §2.12, packet K3)

      [red1a_k_cumul : wf Σ -> Property1 Σ -> {LazyHeads Σ} ->
                       typing Σ Γ t A -> red1a_k Σ Γ t u -> cumulSpec0 typing Σ Γ Conv t u A]
      [red1a_k_typing : (same) -> typing Σ Γ u A]

    By induction on [red1a_k] ([red1a_k_sound_all] below, with the induction
    hypothesis under the [OnOne2] of the list congruences, as
    [OriginTyped.red1a_rect_nested]).  The cases:

    - [rk_red1a], and the (co)fixpoint congruences, which carry [red1a] steps
      only (so the whole step is a [red1a] step): [OriginTyped.red1a_cumul];
    - [rk_sing]: upstream's [irrelevant_iota_step_comparison_sound] (the
      field-less guard gives [constructor_fields_are_proofs]), as
      [Red1aK.rk_sing_typing];
    - [rk_quot_lift]/[rk_quot_ind] (§2.14 U3): upstream's soundness of
      [dn_quot_lift]/[dn_quot_ind], [Red1aKQuot.quot_lift_sound]/[quot_ind_sound];
      the reduct's retyping is [quot_reduct_retyping], which needs the
      neutral injectivity [LazyHeads] (the section's new implicit argument);
    - the congruences whose [OriginTyped] lemma is stated on [red1a_sound]
      alone (prod, lambda, let, app, case return/scrutinee/branch, proj):
      those lemmas, unchanged;
    - the list congruences ([tInd]/[tConstruct] arguments, case parameters and
      indices), whose [OriginTyped] lemmas take the [red1a] step itself in
      their [OnOne2]: copies over any relation ([_R]), the proofs verbatim.

    Why the block congruences carry [red1a] only (plan §2.12 risk (iii),
    decision on K3): [cumul_Fix]/[cumul_CoFix] (and [type_Fix]) need the guard
    of the REDUCED block, and [GuardCheckerCorrect]'s only reduction field,
    [guard_red1_condition], is on [PCUICRed1Guard.red1_guard] ([red1a]'s rules,
    no irrelevant-case rule); no field speaks of conversion.  A singleton step
    inside a block would need a new hypothesis. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICOnOne PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine
  PCUICAnnotatedProjection PCUICAlphaAdmissible PCUICBranchInstantiation
  PCUICTelescopeWf PCUICGlobalEnv PCUICWfUniverses PCUICCtxInst PCUICEquality
  PCUICGuardSpecification PCUICRed1Guard.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC Require Import PCUICConversionBoundary PCUICIrrelevantIota PCUICCaseInstantiation
  PCUICSubstitution PCUICAnnotatedBeta PCUICClosed.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICWeakeningTyp PCUICClosedTyp
  PCUICContextConversionTyp PCUICWeakeningEnvTyp.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICCtxInst
  PCUICConversionBoundary PCUICGlobalEnv PCUICContextSubst PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICContextConversionTyp PCUICWeakeningTyp PCUICSubstCongr PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICSubslet PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICCaseParameters PCUICSafeConversionView
  TemplateBidirectional TemplateAnnotationSearch TemplateCaseTyping TemplateAnnotationCompleteness
  TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateGlobalApplicationCompleteness.
From MetaRocq.LazyLegacy Require Import TemplateAnnotationSearchFuel
  TemplateMetadataCompletenessFuel.
From MetaRocq.SafeChecker Require PCUICConversionCongruence TemplateCaseCompleteness
  TemplateCaseTyping TemplateConversionFoundations TemplateMetadataCompleteness
  TemplateAnnotationSearch.
From MetaRocq.LazyLegacy Require TemplateCaseCompletenessFuel TemplateConversionFoundationsFuel
  TemplateMetadataCompletenessFuel TemplateAnnotationSearchFuel.
Import PCUICConversionCongruence TemplateCaseCompleteness TemplateCaseCompletenessFuel
  TemplateCaseTyping TemplateConversionFoundations.TemplateConversionCase
  TemplateMetadataCompleteness TemplateMetadataCompletenessFuel TemplateAnnotationSearch
  TemplateAnnotationSearchFuel.
From MetaRocq.Lazy Require Import OriginTyped Red1aK Red1aKQuot.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Local Open Scope type_scope.

(** ** The congruences that read the step: generalised copies *)
Section Copies.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** *** Argument lists, over any relation [R] paired with the motive
    ([OriginTyped.ctx_inst_OnOne2_cumul], [ctx_inst_OnOne2_cumul_typed],
    [ind_arg_sound], [construct_arg_sound], [case_ind_sound], [case_par_sound]
    with [red1a Σ Γ] generalised to [R]; the proofs never read it). *)

Lemma ctx_inst_OnOne2_cumul_R {R : term -> term -> Type} {Γ args args' Δ} :
  ctx_inst (typing Σ) Γ args Δ ->
  OnOne2 (fun a a' => R a a' × red1a_sound (Σ := Σ) Γ a a') args args' ->
  cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A) Γ args args' Δ.
Proof.
  intro hi. induction hi as [|na s t i inst Δ hi hinst ih|na s b t inst Δ hinst ih]
    in args' |- *; intro o.
  - depelim o.
  - depelim o.
    + destruct p as [_ ih0]. eapply cumul_ctx_inst_ass; [exact (ih0 _ hi)|].
      exact (cumul_ctx_inst_refl hinst).
    + eapply cumul_ctx_inst_ass; [now apply cumul_Refl|exact (ih _ o)].
  - eapply cumul_ctx_inst_def. exact (ih _ o).
Qed.

Lemma ctx_inst_OnOne2_cumul_typed_R {R : term -> term -> Type} {Γ args args' Δ} :
  ctx_inst (typing Σ) Γ args Δ ->
  OnOne2 (fun a a' => R a a' × red1a_sound (Σ := Σ) Γ a a') args args' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' Δ.
Proof.
  intro hi. induction hi as [|na s t i inst Δ hi hinst ih|na s b t inst Δ hinst ih]
    in args' |- *; intro o.
  - depelim o.
  - depelim o.
    + destruct p as [_ ih0]. pose proof (cc := ih0 _ hi).
      eapply cumul_ctx_inst_ass; [exact (cc, (hi, (cumul_typing wfΣ _ _ _ _ _ cc).2))|].
      exact (cumul_ctx_inst_refl_typed hinst).
    + eapply cumul_ctx_inst_ass; [exact (cumul_Refl typing Σ _ Conv _ _ hi, (hi, hi))|exact (ih _ o)].
  - eapply cumul_ctx_inst_def. exact (ih _ o).
Qed.

Lemma ind_arg_sound_R {R : term -> term -> Type} Γ ind u args args' :
  OnOne2 (fun a a' => R a a' × red1a_sound (Σ := Σ) Γ a a') args args' ->
  red1a_sound (Σ := Σ) Γ (tInd ind u args) (tInd ind u args').
Proof.
  intros o T ht.
  destruct (inversion_tInd ht) as [md [id [hw [hd [cu hi]]]]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Ind;
    [exact hw|exact hd|exact cu|exact cu|apply cmp_universe_instance_refl; intro z; reflexivity
    |exact (ctx_inst_OnOne2_cumul_R hi o)].
Qed.

Lemma construct_arg_sound_R {R : term -> term -> Type} Γ ind k u args args' :
  OnOne2 (fun a a' => R a a' × red1a_sound (Σ := Σ) Γ a a') args args' ->
  red1a_sound (Σ := Σ) Γ (tConstruct ind k u args) (tConstruct ind k u args').
Proof.
  intros o T ht.
  destruct (inversion_tConstruct ht) as [md [id [cd [hw [hd [cu hi]]]]]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply cumul_Construct;
    [exact hw|exact hd|exact cu|exact cu|apply cmp_universe_instance_refl; intro z; reflexivity
    |exact (ctx_inst_OnOne2_cumul_R hi o)].
Qed.

Lemma case_ind_sound_R {R : term -> term -> Type} Γ ci p indices' c brs :
  OnOne2 (fun a a' => R a a' × red1a_sound (Σ := Σ) Γ a a') p.(pindices) indices' ->
  red1a_sound (Σ := Σ) Γ (tCase ci p c brs)
    (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                 puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs).
Proof.
  intros o T ht.
  set (p' := {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
                puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |}).
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (hw := typing_wf_local hc).
  pose proof (hs0 := hs).
  destruct hs0 as [eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim elim_relevance
    ind_inst not_cofinite no_eta indices_eq sort_eq].
  (* the new argument walk, from the [tInd] congruence *)
  pose proof (o' := OnOne2_app _ p.(pparams) _ _ o).
  pose proof (cw := ctx_inst_OnOne2_cumul_typed_R ind_inst o').
  assert (cind : cumulSpec0 typing Σ Γ Conv
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices'))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply cumul_Ind;
      [exact hw|exact hd|exact cons|exact cons|apply cmp_universe_instance_refl; intro z; reflexivity
      |exact (ctx_inst_OnOne2_cumul_R ind_inst o')]. }
  pose proof (hind' := (cumul_typing wfΣ _ _ _ _ _ cind).2).
  destruct (inversion_tInd hind') as [md' [id' [_ [hd' [_ ind_inst']]]]].
  destruct (declared_inductive_unique wfΣ hd hd') as [<- <-].
  pose proof (hc' := type_Cumul _ _ _ _ _ _ hc hind' cind).
  assert (hs' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps
    md id p'.(pindices) (case_predicate_context ci.(ci_ind) md id p')).
  { econstructor; first [exact eq_refl|exact ind_inst'|eassumption]. }
  assert (hb' : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps md id
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') brs).
  { destruct hb as [wfb hbt]. constructor; [exact wfb|].
    eapply All2i_impl; [exact hbt|]. intros k cd br x. exact x. }
  assert (cpred : cumul_predicate (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
    (compare_universe Σ Conv) Γ p p' (List.rev (ind_telescope md id p.(puinst))) ps).
  { unfold cumul_predicate. repeat split.
    - exact (ctx_inst_OnOne2_cumul_R ind_inst o').
    - apply cmp_universe_instance_refl. intro z. reflexivity.
    - reflexivity.
    - rw -(case_predicate_context_eq conv_pctx). now apply cumul_Refl. }
  assert (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)).
  { apply cmp_universe_instance_refl. intro z. reflexivity. }
  destruct (case_predicate_conv_subslet wfΣ hw hd hs hs' hc hc' einst cw (cumul_Refl typing Σ _ Conv _ _ hc))
    as [sind [sind' [hτ [hτ' hsubp]]]].
  destruct (ComputationalSoundness.case_branches_comparison_refl hb) as [typs hbrs].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  refine (case_comparison_step (wfΣ := wfΣ) (p := p) (p' := p') (c' := c) (brs' := brs) (ps' := ps)
    (Ξ := case_predicate_context ci.(ci_ind) md id p')
    hd hp hs hb hc hp hs' hb' hc' (compare_sort_refl _ _ ps) cpred
    (cumul_Refl typing Σ _ Conv _ _ hc) hbrs hτ hτ' hsubp hp _ _
    (cumul_Refl typing Σ _ Conv _ _ hp) (compare_sort_refl _ _ ps)).
  - exact (cumul_ctx_pb_refl (typing_wf_local hp)).
  - exact (cumul_ctx_pb_refl (typing_wf_local hp)).
Qed.

Lemma case_par_sound_R {R : term -> term -> Type} Γ ci p params' c brs :
  OnOne2 (fun a a' => R a a' × red1a_sound (Σ := Σ) Γ a a') p.(pparams) params' ->
  red1a_sound (Σ := Σ) Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).
Proof.
  intros o T ht.
  set (p' := set_pparams p params').
  destruct (ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (hw := typing_wf_local hc).
  pose proof (hs0 := hs).
  destruct hs0 as [eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim elim_relevance
    ind_inst not_cofinite no_eta indices_eq sort_eq].
  subst ps.
  (* the argument walks, left and right *)
  pose proof (pwalk := template_case_parameters wfΣ hd hs).
  pose proof (cpar := ctx_inst_OnOne2_cumul_typed_R pwalk o).
  pose proof (o' := OnOne2_app_r _ _ _ p.(pindices) o).
  pose proof (cw := ctx_inst_OnOne2_cumul_typed_R ind_inst o').
  assert (cind : cumulSpec0 typing Σ Γ Conv
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tInd ci.(ci_ind) p.(puinst) (params' ++ p.(pindices)))
    (tSort id.(ind_sort)@[p.(puinst)])).
  { eapply cumul_Ind;
      [exact hw|exact hd|exact cons|exact cons|apply cmp_universe_instance_refl; intro z; reflexivity
      |exact (ctx_inst_OnOne2_cumul_R ind_inst o')]. }
  pose proof (hind' := (cumul_typing wfΣ _ _ _ _ _ cind).2).
  destruct (inversion_tInd hind') as [md' [id' [_ [hd' [_ ind_inst']]]]].
  destruct (declared_inductive_unique wfΣ hd hd') as [<- <-].
  pose proof (hc' := type_Cumul _ _ _ _ _ _ hc hind' cind).
  assert (count' : #|params'| = md.(ind_npars)).
  { rw -(OnOne2_length o). rw eq_npars. exact (eq_sym (proj1 wf_pred)) || (destruct wf_pred; lia). }
  pose proof (pwalk' := params_walk_of_args wfΣ hd count' ind_inst').
  (* the right predicate context *)
  assert (reference : wf_local Σ (Γ ,,, inst_case_context p.(pparams) p.(puinst)
      (ind_predicate_context ci.(ci_ind) md id))).
  { pose proof (h := wf_pctx). rw (case_predicate_context_eq conv_pctx) in h.
    exact (wf_local_alpha_app (wfΣ := wfΣ) (inst_case_context_alpha _ _ _ _ conv_pctx) h). }
  pose proof (head := reconstructed_predicate_head wfΣ hw hd cons cpar reference).
  pose proof (hwR0 := recovered_predicate_context_wf wfΣ hw hd cons pwalk' head).
  pose proof (wf_pctx' := recovered_cached_predicate_context_wf wfΣ hwR0 conv_pctx).
  change (wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p')) in wf_pctx'.
  assert (wf_pred' : wf_predicate md id p').
  { destruct wf_pred as [n names]. split; [|exact names]. cbn. rw -(OnOne2_length o). exact n. }
  assert (hs' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p.(psort)
    md id p'.(pindices) (case_predicate_context ci.(ci_ind) md id p')).
  { econstructor; first [exact eq_refl|exact ind_inst'|exact wf_pctx'|exact wf_pred'|eassumption]. }
  assert (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)).
  { apply cmp_universe_instance_refl. intro z. reflexivity. }
  pose proof (contexts := reconstructed_predicate_context_conversion wfΣ hd hs hs' einst cw).
  pose proof (back := conv_ctx_sym (wfΣ := wfΣ) wf_pctx wf_pctx' contexts).
  pose proof (hp' := context_cumulativity_typing (wfΣ := wfΣ) (conv_ctx_cumul_ctx back) wf_pctx' hp).
  change (typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') p'.(preturn)
    (tSort p'.(psort))) in hp'.
  (* the branches, each carried to its new context and type *)
  pose proof (hb0 := hb). destruct hb0 as [wfb hbt].
  assert (hb' : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p.(psort) md id
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') brs).
  { constructor; [exact wfb|].
    pose proof (hdecl := all2i_declared (n := 0) hd (fun i cd e => e) hbt).
    eapply All2i_impl; [exact hdecl|].
    intros k cd br [hcd [he [hwb [hbody hty]]]].
    pose proof (ctype := branch_type_conversion_same_sort wfΣ hInj
      (params' := params') (ret' := p.(preturn)) (ps' := p.(psort))
      hw hcd wf_pred cons conv_pctx he cpar hp (cumul_Refl _ _ _ _ _ _ hp) eq_refl hp' hty).
    pose proof (hwb' := recovered_constructor_context_wf wfΣ (p := p') hw hcd cons pwalk' he).
    pose proof (bconv := reconstructed_branch_context_conversion wfΣ (p := p) (p' := p')
      (br := br) (br' := br) hw hcd cons cons einst pwalk pwalk' cw he he).
    pose proof (hsort' := (cumul_typing wfΣ _ _ _ _ _ ctype).2).
    pose proof (moved := context_cumulativity_typing (wfΣ := wfΣ)
      (conv_ctx_cumul_ctx (conv_ctx_sym (wfΣ := wfΣ) hwb hwb' bconv)) hwb' hbody).
    split; [exact he|]. split; [exact hwb'|]. split; [|exact hsort'].
    eapply type_Cumul; [exact moved|exact hsort'|exact ctype]. }
  assert (cpred : cumul_predicate (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
    (compare_universe Σ Conv) Γ p p' (List.rev (ind_telescope md id p.(puinst))) p.(psort)).
  { unfold cumul_predicate. repeat split.
    - exact (ctx_inst_OnOne2_cumul_R ind_inst o').
    - exact einst.
    - reflexivity.
    - rw -(case_predicate_context_eq conv_pctx). now apply cumul_Refl. }
  destruct (case_predicate_conv_subslet wfΣ hw hd hs hs' hc hc' einst cw (cumul_Refl typing Σ _ Conv _ _ hc))
    as [sind [sind' [hτ [hτ' hsubp]]]].
  destruct (ComputationalSoundness.case_branches_comparison_refl hb) as [typs hbrs].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  refine (case_comparison_step (wfΣ := wfΣ) (p := p) (p' := p') (c' := c) (brs' := brs)
    (ps' := p.(psort)) (Ξ := case_predicate_context ci.(ci_ind) md id p')
    hd hp hs hb hc hp' hs' hb' hc' (compare_sort_refl _ _ _) cpred
    (cumul_Refl typing Σ _ Conv _ _ hc) hbrs hτ hτ' hsubp hp' _ _
    (cumul_Refl typing Σ _ Conv _ _ hp) (compare_sort_refl _ _ _)).
  - exact (conv_ctx_cumul_ctx back).
  - exact (conv_ctx_cumul_ctx contexts).
Qed.

End Copies.

(** ** Subject reduction for [red1a_k] *)
Section Main.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}.

(** The head rule: the field-less guard gives upstream's premise. *)
Lemma sing_sound {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs) :
  rk_guard Σ d -> red1a_sound (Σ := Σ) Γ (tCase ci p c brs) (ic_reduct d).
Proof.
  intros [hf hg] T ht.
  exact (ComputationalSoundness.irrelevant_iota_step_comparison_sound wfΣ d
    (ic_nil_fields_are_proofs Σ d hf) hg ht).
Qed.

Fixpoint red1a_k_sound_all Γ t u (r : red1a_k Σ Γ t u) {struct r} : red1a_sound (Σ := Σ) Γ t u.
Proof.
  pose (onone := fix aux Δ l l' (o : OnOne2 (red1a_k Σ Δ) l l') {struct o}
      : OnOne2 (fun a a' => red1a_k Σ Δ a a' × red1a_sound (Σ := Σ) Δ a a') l l' :=
    match o in OnOne2 _ l l'
      return OnOne2 (fun a a' => red1a_k Σ Δ a a' × red1a_sound (Σ := Σ) Δ a a') l l' with
    | OnOne2_hd hd hd' tl s => @OnOne2_hd _ _ hd hd' tl (s, red1a_k_sound_all _ _ _ s)
    | OnOne2_tl hd tl tl' o' => @OnOne2_tl _ _ hd tl tl' (aux Δ tl tl' o')
    end).
  destruct r.
  - intros T ht. exact (red1a_cumul wfΣ hInj Γ t u T ht r).
  - exact (sing_sound d r).
  - intros T ht. eapply (quot_lift_sound wfΣ hInj); eassumption.
  - intros T ht. eapply (quot_ind_sound wfΣ hInj); eassumption.
  - exact (prod_l_sound wfΣ _ _ _ _ _ _ _ (red1a_k_sound_all _ _ _ r)).
  - exact (prod_r_sound wfΣ _ _ _ _ _ _ _ (red1a_k_sound_all _ _ _ r)).
  - exact (lam_l_sound wfΣ _ _ _ _ _ _ _ _ (red1a_k_sound_all _ _ _ r)).
  - exact (lam_r_sound wfΣ _ _ _ _ _ _ _ _ (red1a_k_sound_all _ _ _ r)).
  - exact (let_d_sound wfΣ _ _ _ _ _ _ _ _ (red1a_k_sound_all _ _ _ r)).
  - exact (let_ty_sound wfΣ _ _ _ _ _ _ _ _ (red1a_k_sound_all _ _ _ r)).
  - exact (let_b_sound wfΣ _ _ _ _ _ _ _ _ (red1a_k_sound_all _ _ _ r)).
  - exact (app_l_sound wfΣ _ _ _ _ _ _ _ _ _ (red1a_k_sound_all _ _ _ r)).
  - exact (app_r_sound wfΣ _ _ _ _ _ _ _ _ _ (red1a_k_sound_all _ _ _ r)).
  - exact (ind_arg_sound_R wfΣ _ _ _ _ _ (onone _ _ _ o)).
  - exact (construct_arg_sound_R wfΣ _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (case_par_sound_R wfΣ hInj _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (case_ind_sound_R wfΣ _ _ _ _ _ _ (onone _ _ _ o)).
  - exact (case_ret_sound wfΣ _ _ _ _ _ _ _ _ d (red1a_k_sound_all _ _ _ r)).
  - exact (case_scr_sound wfΣ _ _ _ _ _ _ (red1a_k_sound_all _ _ _ r)).
  - eapply (case_br_sound wfΣ); [eassumption|eassumption|eassumption|exact (red1a_k_sound_all _ _ _ r)].
  - exact (proj_c_sound wfΣ _ _ _ _ _ _ _ (red1a_k_sound_all _ _ _ r)).
  - intros T ht. exact (red1a_cumul wfΣ hInj _ _ _ _ ht (EngineSpec.ra_fix_ty Σ _ _ _ _ o)).
  - intros T ht. exact (red1a_cumul wfΣ hInj _ _ _ _ ht (EngineSpec.ra_fix_body Σ _ _ _ _ o)).
  - intros T ht. exact (red1a_cumul wfΣ hInj _ _ _ _ ht (EngineSpec.ra_cofix_ty Σ _ _ _ _ o)).
  - intros T ht. exact (red1a_cumul wfΣ hInj _ _ _ _ ht (EngineSpec.ra_cofix_body Σ _ _ _ _ o)).
Qed.

Theorem red1a_k_cumul Γ t u A :
  typing Σ Γ t A -> red1a_k Σ Γ t u -> cumulSpec0 typing Σ Γ Conv t u A.
Proof. intros ht r. exact (red1a_k_sound_all Γ t u r A ht). Qed.

Corollary red1a_k_typing Γ t u A : typing Σ Γ t A -> red1a_k Σ Γ t u -> typing Σ Γ u A.
Proof. intros ht r. exact (cumul_typing wfΣ _ _ _ _ _ (red1a_k_cumul Γ t u A ht r)).2. Qed.

End Main.
