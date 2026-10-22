(* Distributed under the terms of the MIT license. *)
(** From the facts a match comparison established to the specification's
    [cumul_Case], through [case_comparison_assembled]. The branches, whose
    contexts and types must be related across the two predicates, are the
    remaining obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst
  PCUICGlobalEnv PCUICEquality PCUICGuardCondition.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp PCUICSubstCongr.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionFoundations TemplateConversionSimulations TemplateConversionAgreements
  TemplateCaseCompleteness PartialFixpoint PartialFixpointGraph.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedRecordSoundness UntypedCaseSoundness UntypedNeutralSoundness.
From MetaRocq.Template Require Ast.
From Partial Require Import Util Partial PFix.
Import TemplateConversionSimulations.TemplateConversionSpine.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Section Assembly.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Lemma trans_case_inv t ci p c brs : trans t = Ast.tCase ci p c brs ->
 ∑ p0 c0 brs0, (t = tCase ci p0 c0 brs0) × (p = template_erased_predicate p0) × (c = trans c0)
   × (brs = map template_erased_branch brs0).
Proof.
 destruct t; cbn; try discriminate.
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - intros [= -> <- <- <-]. do 3 eexists. exact (eq_refl, (eq_refl, (eq_refl, eq_refl))).
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma accepted_convertible Γ t u :
 accepted (Σ := Σ) (trans_local Γ) (trans t) (trans u) ->
 untyped_convertible (Σ := Σ) Γ t u.
Proof. intro h. exact (h eq_refl Γ t u eq_refl eq_refl eq_refl). Qed.

Lemma accepted_all2 Γ xs ys :
 Forall2 (accepted (Σ := Σ) (trans_local Γ)) (map trans xs) (map trans ys) ->
 All2 (untyped_convertible (Σ := Σ) Γ) xs ys.
Proof.
 intro h. apply Forall2_map_inv in h. apply Forall2_All2. eapply Forall2_impl; [exact h|].
 intros a b. exact (accepted_convertible Γ a b).
Qed.

(** The branches: contexts related across the two predicates, bodies compared
    under the left context without types. *)
Record untyped_case_obligations := {
 obligation_branches : forall Γ ci md id p p' brs brs' rmd rid,
   declared_inductive Σ ci.(ci_ind) md id ->
   trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rmd ->
   trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid ->
   case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
     (case_predicate_context ci.(ci_ind) md id p) ->
   case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) md id p'.(pindices)
     (case_predicate_context ci.(ci_ind) md id p') ->
   case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs ->
   case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) md id
     (case_motive (case_predicate_context ci.(ci_ind) md id p') p') brs' ->
   typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort p.(psort)) ->
   typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') p'.(preturn) (tSort p'.(psort)) ->
   cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
   cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
     (List.rev (ind_telescope md id p.(puinst))) ->
   cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv p.(preturn) p'.(preturn)
     (tSort p.(psort)) ->
   branch_facts (Σ := Σ) (trans_local Γ) ci rmd rid (template_erased_predicate p) 0
     (map template_erased_branch brs) (map template_erased_branch brs') ->
   ∑ typs, cumul_branches (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A) Γ p brs brs' typs }.

Theorem case_facts_sound (co : untyped_case_obligations) :
 untyped_case_soundness (Σ := Σ) (declarations := declarations).
Proof.
 intros Γ' ci p p' c c' brs brs' rmd rid facts _ Γ t u -> et eu A B left right.
 destruct (trans_case_inv _ _ _ _ _ (eq_sym et)) as (p0 & c0 & brs0 & -> & -> & -> & ->).
 destruct (trans_case_inv _ _ _ _ _ (eq_sym eu)) as (p1 & c1 & brs1 & -> & -> & -> & ->).
 destruct facts as [found instance params indices scrutinee relevances [predctx [predicate returns]] branches].
 cbn [Ast.pparams Ast.pinvert Ast.puinst Ast.pcontext Ast.preturn template_erased_predicate] in *.
 destruct (inversion_tCase (wfΣ := wfΣ) left) as (md & id & indL & ps & declared & hret & hc & side & hbr & hcase).
 destruct (inversion_tCase (wfΣ := wfΣ) right) as (md' & id' & indR & ps' & declared' & hret' & hc' & side' & hbr' & hcase').
 destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
   (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
 pose proof side as side0. destruct side0 as [_ wfpred consistent wfpctx cache _ _ ind_inst _ _ indicesEq sortEq].
 pose proof side' as side0'. destruct side0' as [_ wfpred' consistent' wfpctx' cache' _ _ ind_inst' _ _ indicesEq' sortEq'].
 subst indL indR ps ps'.
 apply template_constraint_instance_accepts in instance.
 pose proof (pairsParams := accepted_all2 Γ _ _ params).
 pose proof (pairsIndices := accepted_all2 Γ _ _ indices).
 pose proof (pairs := All2_app _ _ _ _ _ _ _ pairsParams pairsIndices).
 pose proof (hwΓ := typing_wf_local left).
 pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
 pose proof (walkR := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
   (cmp_instance_sym _ _ instance) hwΓ (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) ind_inst').
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ declared consistent) as [hw _].
 assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope md id p0.(puinst)))))
   by (rewrite List.rev_involutive; exact hw).
 destruct (untyped_telescope_walk wfΣ Γ (List.rev (ind_telescope md id p0.(puinst))) [] [] [] _ _ hw'
   (conv_subslet2_nil Γ) ltac:(rewrite subst_telescope_empty; exact ind_inst)
   ltac:(rewrite subst_telescope_empty; exact walkR) pairs) as [walk].
 rewrite subst_telescope_empty in walk.
 (* the scrutinees *)
 destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sc sortedC].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [sc' sortedC'].
 destruct (inductive_nodes_conversion wfΣ Γ _ _ _ _ _ _ _ instance pairs sortedC sortedC') as [types].
 destruct (accepted_convertible Γ c0 c1 scrutinee _ _ hc hc' (inl (sc; types))) as [scrutinees].
 (* the returns, in the left predicate context *)
 destruct (template_inductive_translated _ _ ci.(ci_ind) md id translated look (proj2 declared))
   as [rmd' [rid' [[block one] found']]].
 rewrite found' in found. injection found as e1 e2. subst rmd' rid'.
 rewrite (template_predicate_context_source wfΣ declared side block one) in predicate.
 injection predicate as <-.
 pose proof (contexts := predicate_context_conversion_from_spines wfΣ declared wfpred wfpred' consistent consistent'
   wfpctx wfpctx' cache cache' instance walk).
 pose proof (hretL := context_conversion_typing (wfΣ := wfΣ) contexts wfpctx hret').
 assert (returnsConv : untyped_convertible (Σ := Σ) (Γ ,,, case_predicate_context ci.(ci_ind) md id p0)
   p0.(preturn) p1.(preturn)).
 { refine (returns eq_refl _ _ _ _ eq_refl eq_refl). unfold trans_local, app_context. symmetry. apply map_app. }
 destruct (returnsConv _ _ hret hretL (inr (_; _; (eq_refl, eq_refl)))) as [retConv].
 destruct (cumul_typing wfΣ _ _ _ _ _ retConv) as [_ hretL0].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) hret) as [r sortedL].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) hretL) as [r' sortedR].
 pose proof (sorts := property1_sort hInj _ Conv _ _ r r' r ltac:(apply C.dn_whnf_sort) ltac:(apply C.dn_whnf_sort)
   sortedL sortedR (ComputationalSoundness.typing_types_comparison wfΣ hretL0 hretL sortedL)).
 pose proof (sorts' := property1_sort hInj _ Conv _ _ r' r r' ltac:(apply C.dn_whnf_sort) ltac:(apply C.dn_whnf_sort)
   sortedR sortedL (ComputationalSoundness.typing_types_comparison wfΣ hretL hretL0 sortedR)).
 (* the branches *)
 destruct (co.(obligation_branches) Γ ci md id p0 p1 brs0 brs1 rmd rid declared block one side side' hbr hbr'
   hret hret' instance walk retConv branches) as [typs cases].
 (* assembly *)
 pose proof (assembled := case_comparison_assembled wfΣ hwΓ declared hret side hbr hc hret' side' hbr' hc'
   sorts sorts' instance walk scrutinees cases retConv normal_ctx_data_eq_refl wfpctx'
   (conv_ctx_cumul_ctx (conv_ctx_sym (wfΣ := wfΣ) wfpctx wfpctx' contexts)) (conv_ctx_cumul_ctx contexts)).
 apply sq. refine (conversion_retype wfΣ assembled left).
Qed.
End Assembly.
