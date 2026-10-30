(* Distributed under the terms of the MIT license. *)
(** * The driver heads of the engine-driven block: soundness of the step

    [engine_driver_step] ([TemplateConversionEngine.v]) at a typed head:
    - an irrelevant case that steps is the source of a [cumulSpec0] step to
      the singleton reduct (the proofs of
      [TemplateConversionAgreements.TemplateConversionCaseSimulation.template_singleton_head_origin_step]
      and [template_case_irrelevant_head_origin_step], with the reduct
      returned instead of reduced);
    - an irrelevant case that does not step is weak-head neutral, when its
      type is not a proof (the proof of
      [TemplateConversionVerdicts.TemplateConversionWhnfSingleton.template_singleton_whnf_origin_step]'s
      rejection branch and [template_irrelevant_case_whnf_origin_step]);
    - a projection of a cofixpoint steps to the projection of its unfolding
      ([cofix_projection_comparison_sound]).
    The comparison is arbitrary, with the hypotheses the block's level
    facts provide. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase
  PCUICDeepNormal PCUICComputationalNormalCertification PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations TemplateMetadataCompleteness.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateMetadataCompletenessFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateMetadataCompletenessFuel TemplateConversionFoundations.TemplateConversionVariables
  TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.SafeChecker Require TemplateConversionSimulations TemplateConversionAgreements
  TemplateConversionFoundations TemplateSyntaxEquality TemplateConversionVerdicts.
From MetaRocq.LazyLegacy Require TemplateConversionSimulationsFuel TemplateConversionAgreementsFuel
  TemplateConversionFoundationsFuel TemplateConversionVerdictsFuel TemplateConversionLevelSpec
  TemplateConversionEngine.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionAgreements.TemplateConversionSingleton
  TemplateConversionAgreementsFuel.TemplateConversionSingleton
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison TemplateSyntaxEquality
  TemplateConversionVerdicts.TemplateConversionWhnfCaseGuard
  TemplateConversionVerdictsFuel.TemplateConversionWhnfCaseGuard
  TemplateConversionAgreements.TemplateConversionCaseSimulation
  TemplateConversionAgreementsFuel.TemplateConversionCaseSimulation
  TemplateConversionVerdicts.TemplateConversionWhnfSimulation
  TemplateConversionVerdictsFuel.TemplateConversionWhnfSimulation
  TemplateConversionVerdicts.TemplateConversionWhnfCaseShape
  TemplateConversionVerdictsFuel.TemplateConversionWhnfCaseShape
  TemplateConversionVerdicts.TemplateConversionSingletonPreparation
  TemplateConversionVerdicts.TemplateConversionWhnfSingleton TemplateConversionLevelSpec
  TemplateConversionEngine.
Module D := PCUICDeepNormal.

Section EngineHeads.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Hypothesis at_sort : forall Γ s A B,
 template_compare_types compare Γ A B = compare Γ (Ast.tSort s) (Sort.super s) A B.

Lemma engine_trans_case_step Γ ci p c brs :
 engine_driver_step declarations compare (trans_local Γ) (trans (tCase ci p c brs)) =
 engine_driver_step declarations compare (trans_local Γ)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)).
Proof. reflexivity. Qed.

(** The singleton guard, at the data of a singleton elimination: the step
    is decided by the comparison of the two types of the source rule. *)
Lemma engine_singleton_guard {Γ ci p c brs T}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T) :
 ∑ R B, cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) (lift0 #|(PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1| R) (tSort p.(psort)) *
   cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)) *
   (forall answer, engine_driver_step declarations compare (trans_local Γ) (trans (tCase ci p c brs)) = answer ->
     match compare (trans_local (D.ic_context d)) (Ast.tSort p.(psort)) (Sort.super p.(psort))
       (trans (lift0 #|(PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1| R)) (trans B) with
     | Some true => answer = if constructor_fields_are_proofs d.(D.ic_cdecl)
         then Some (Some (trans (D.ic_reduct d))) else Some None
     | Some false => answer = Some None
     | None => answer = None
     end).
Proof.
 destruct (StagedAgree.agree_inductive_ctors wfΣ translated d.(D.ic_declared)
   ltac:(rw d.(D.ic_one_constructor); discriminate))
   as [rawmd [rawid [[block body] lookup]]].
 destruct (template_singleton_motive wfΣ d typed block body) as [R [motive left]].
 destruct (template_singleton_branch_type wfΣ d typed block body) as [B [branch right]].
 exists R, B. split; [split; [exact left|exact right]|].
 intros answer read. rw engine_trans_case_step in read.
 unfold engine_driver_step in read.
 rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) d.(D.ic_relevance) in read.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ body) d.(D.ic_one_constructor)
   (f_equal (map template_erased_branch) d.(D.ic_one_branch))
   (template_singleton_permission d rawid body) in read.
 cbn [map] in read.
 rw template_constructor_proof_fields in read.
 try change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))) in read.
 rw motive in read.
 cbn [template_erased_branch] in read.
 rw branch in read.
 rw -(template_singleton_context_trans d) trans_local_length -trans_lift in read.
 fold trans in read.
 set (Δ := (PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1) in *.
 rw (at_sort _ p.(psort)) in read.
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl)) eqn:fields;
 destruct (compare (trans_local (D.ic_context d)) (Ast.tSort p.(psort)) (Sort.super p.(psort))
     (trans (lift0 #|Δ| R)) (trans B)) as [[|]|]; cbn in read; try exact (eq_sym read).
 destruct (template_singleton_reduct_trans d) as [substitution [computed reduct]].
 rw trans_local_length in computed.
 rw computed /= reduct in read. exact (eq_sym read).
Qed.

(** The singleton data of a typed irrelevant case with one constructor and
    one branch, eliminating into any sort. *)
Lemma engine_singleton_data {Γ ci p c brs T md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (irrelevant : id.(ind_relevance) = Irrelevant) :
 (forall answer, engine_driver_step declarations compare (trans_local Γ) (trans (tCase ci p c brs)) = answer ->
   answer = Some None) +
 ∥ D.irrelevant_case_data Σ Γ ci p c brs ∥.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')) as [-> ->].
 destruct (StagedAgree.agree_case_inductive wfΣ translated typed declared)
   as [rawmd [rawid [[block body] lookup]]].
 destruct id.(ind_ctors) as [|cd [|cd' cds]] eqn:ctors;
 destruct brs as [|br [|br' brs]];
 try (left; intros answer read; rw engine_trans_case_step in read; unfold engine_driver_step in read;
   rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) irrelevant
     (template_translated_inductive_constructors _ _ _ _ _ _ body) ctors in read;
   cbn [map] in read; exact (eq_sym read)).
 destruct rawid.(Ast.Env.ind_kelim) eqn:elimination;
 try (left; intros answer read; rw engine_trans_case_step in read; unfold engine_driver_step in read;
   rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) irrelevant
     (template_translated_inductive_constructors _ _ _ _ _ _ body) ctors in read;
   cbn [map] in read; rw elimination in read; exact (eq_sym read)).
 right.
 pose proof (constraints := template_source_case_constraints wfΣ typed declared).
 assert (allowed : forall s, is_allowed_ind_elimination id.(ind_kelim) s).
 { intro s. rw (template_translated_elimination _ _ _ _ _ _ body) elimination. reflexivity. }
 destruct branches as [size branch_types].
 assert (constructor : nth_error id.(ind_ctors) 0 = Some cd) by (now rw ctors).
 pose proof (branch_shape := (All2i_nth_error branch_types constructor (eq_refl : nth_error [br] 0 = Some br)).1).
 sq. refine {| D.ic_mdecl := md; D.ic_idecl := id; D.ic_cdecl := cd; D.ic_branch := br;
     D.ic_declared := declared; D.ic_relevance := irrelevant; D.ic_elimination := allowed;
     D.ic_one_constructor := ctors; D.ic_one_branch := eq_refl;
     D.ic_constraints := constraints; D.ic_branch_context := branch_shape |}.
Qed.

Hypothesis comparisons : level_terms Σ compare.

Theorem engine_irrelevant_case_step_sound {Γ ci p c brs T md id h'}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (irrelevant : id.(ind_relevance) = Irrelevant)
 (step : engine_driver_step declarations compare (trans_local Γ) (trans (tCase ci p c brs)) = Some (Some h')) :
 ∥ ∑ u', (trans u' = h') * cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) u' T ∥.
Proof.
 destruct (engine_singleton_data typed declared irrelevant) as [stuck|[d]].
 { discriminate (stuck _ step). }
 destruct (engine_singleton_guard d typed) as [R [B [[left right] decided]]].
 pose proof (decision := decided _ step).
 set (Δ := (PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1) in *.
 destruct (compare (trans_local (D.ic_context d)) (Ast.tSort p.(psort)) (Sort.super p.(psort))
     (trans (lift0 #|Δ| R)) (trans B)) as [[|]|] eqn:compared; try discriminate decision.
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl)) eqn:fields; [|discriminate decision].
 injection decision as same. subst h'.
 pose proof (Ltyped := (cumul_typing wfΣ _ Conv _ _ _ left).2).
 pose proof (Btyped := (cumul_typing wfΣ _ Conv _ _ _ right).2).
 pose proof (assigned := type_Sort Σ (D.ic_context d) p.(psort)
   (typing_wf_local Ltyped) (typing_wf_sort wfΣ Ltyped)).
 destruct (comparisons _ _ _ _ _ assigned Ltyped Btyped compared) as [guard].
 pose proof (guard_old := conv_retarget (wfΣ := wfΣ) guard Ltyped).
 assert (verdict : template_verdict Σ (D.ic_context d) (tSort p.(psort)) (lift0 #|Δ| R) B true).
 { split; [intros _; exact (sq guard_old)|intros _; reflexivity]. }
 destruct (template_singleton_accepted_sound wfΣ d fields typed left right verdict) as [converted].
 sq. exists (D.ic_reduct d). exact (eq_refl, converted).
Qed.

Hypothesis complete : level_complete Σ compare.

Theorem engine_irrelevant_case_stuck_whne {Γ ci p c brs T s md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (irrelevant : id.(ind_relevance) = Irrelevant)
 (step : engine_driver_step declarations compare (trans_local Γ) (trans (tCase ci p c brs)) = Some None) :
 ∥ D.whne Σ Γ (tCase ci p c brs) ∥.
Proof.
 destruct (template_relevant_irrelevant_case_shape wfΣ hNorm typed sorted nonproof declared irrelevant)
   as [[constructors branches]|[d]].
 - subst brs. sq. eapply D.dn_whne_case_empty; eassumption || reflexivity.
 - destruct (engine_singleton_guard d typed) as [R [B [[left right] decided]]].
   pose proof (decision := decided _ step).
   set (Δ := (PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1) in *.
   destruct (compare (trans_local (D.ic_context d)) (Ast.tSort p.(psort)) (Sort.super p.(psort))
       (trans (lift0 #|Δ| R)) (trans B)) as [[|]|] eqn:compared; try discriminate decision.
   { destruct (constructor_fields_are_proofs d.(D.ic_cdecl)) eqn:fields; [discriminate decision|].
     exact (template_singleton_data_fields_whne wfΣ hNorm hInj hComparison d typed fields). }
   pose proof (Ltyped := (cumul_typing wfΣ _ Conv _ _ _ left).2).
   destruct (template_singleton_runtime_rejection_whnf wfΣ hNorm hInj hComparison compare complete
     d typed left right Ltyped compared) as [normal].
   sq. depelim normal; try assumption.
   exfalso. destruct args as [|a args _] using rev_ind; [discriminate|]. rw mkApps_app in H. destruct a; discriminate.
Qed.

Theorem engine_cofix_projection_step_sound {Γ p u pars s c T h'}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (step : engine_driver_step declarations compare (trans_local Γ) (trans (tProj p u pars s c)) = Some (Some h')) :
 ∥ ∑ u', (trans u' = h') * cumulSpec0 typing Σ Γ Conv (tProj p u pars s c) u' T ∥.
Proof.
 change (engine_driver_step declarations compare (trans_local Γ) (Ast.tProj p (trans c)) = Some (Some h')) in step.
 unfold engine_driver_step in step.
 destruct (AstUtils.decompose_app (trans c)) as [hd rawargs] eqn:decomposed.
 destruct hd; try discriminate step.
 destruct (template_trans_cofix_spine_inv _ _ _ _ decomposed) as [ds [args [[source erasedds] erasedargs]]].
 subst c.
 unfold template_unfold in step. rw -erasedds nth_error_map in step.
 destruct (nth_error ds idx) as [d|] eqn:selected; [|discriminate step].
 cbn in step. injection step as <-.
 assert (unfolded : unfold_cofix ds idx = Some (d.(rarg), subst0 (cofix_subst ds) d.(dbody))).
 { unfold unfold_cofix. now rw selected. }
 pose proof (converted := ComputationalSoundness.cofix_projection_comparison_sound wfΣ typed unfolded).
 sq. eexists. split; [|exact converted].
 cbn [trans]. rw trans_mkApps trans_subst. f_equal. f_equal.
 - now rw trans_cofix_subst.


 - exact erasedargs.
Qed.
End EngineHeads.

(** What an answer of the wrapper is made of. *)
Lemma engine_whnf_step_inv reduce declarations n whnf compare Γ t raw :
 engine_whnf_step reduce declarations n whnf compare Γ t = Some raw ->
 ((exists s, t = Ast.tSort s) /\ raw = t) \/
 exists t', reduce n declarations Γ t = Some t' /\ engine_quot_bottom declarations t' = false /\
   ((engine_focus declarations t' = None /\ raw = t') \/
    (exists h K, engine_focus declarations t' = Some (h, K) /\
       engine_driver_step declarations compare Γ h = Some None /\ raw = t') \/
    (exists h K h', engine_focus declarations t' = Some (h, K) /\
       engine_driver_step declarations compare Γ h = Some (Some h') /\
       whnf Γ (engine_plug K h') = Some raw)).
Proof.
 unfold engine_whnf_step.
 destruct t; try (intro read; injection read as <-; left; split; [now eexists|reflexivity]).
 all: intro read; right.
 all: destruct (reduce n declarations Γ _) as [t'|]; [|discriminate read].
 all: exists t'; split; [reflexivity|].
 all: destruct (template_head_readyb t'); [|discriminate read].
 all: destruct (engine_quot_bottom declarations t'); [discriminate read|]; cbn [andb negb] in read.
 all: split; [reflexivity|].
 all: destruct (engine_focus declarations t') as [[h K]|].
 all: try (left; split; [reflexivity|now injection read]).
 all: destruct (engine_driver_step declarations compare Γ h) as [[h'|]|] eqn:stepped; try discriminate read.
 all: try (right; right; exists h, K, h'; now repeat split).
 all: right; left; exists h, K; repeat split; [assumption|now injection read].
Qed.
