(* Distributed under the terms of the MIT license. *)
(** Local evaluation and principal inference use the existing certificate
    forest. These induction steps retain the guard comparisons as recursive
    obligations; they do not assume totality of the direct evaluator. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionPartialProofs TemplateConversionHeadRanks TemplateConversionPrincipalReaders
 TemplateConversionVerdicts TemplateStagedEnvironment TemplateStagedPrincipalReaders
 PCUICCertifiedComparisonOrder PartialFixpointGraph.
From MetaRocq.UntypedSafeChecker Require Import UntypedDirectConversion UntypedDirectLocalModel.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import Lia.
Import TemplateConversionLocalModel TemplateConversionRank TemplateConversionHeadOrder
 TemplateConversionPartialHeadProgress TemplateConversionPartialOrder
 TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalSources.
Module C := TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Section LocalProgress.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Instance local_model : template_local_model declarations universes := direct_local_model declarations universes.

Definition direct_local_progress (task : template_task (Σ := Σ)) : Prop :=
 template_partial_head_call_progress (model := local_model) task.

Theorem direct_head_progress Γ t (parent : template_head_task (Σ := Σ) Γ t)
 (earlier : forall child, template_task_lt child (task_head Γ t parent) -> direct_local_progress child) :
 direct_local_progress (task_head Γ t parent).
Proof.
 exact (template_partial_head_body wfΣ hInj hNorm hComparison translated Γ t parent earlier).
Qed.
End LocalProgress.

Section ReaderProgress.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Local Abbreviation body := (direct_step declarations universes).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let model := staged_principal_reader_model wfΣ (stage_completed declarations)
 (staged_translation_completed _ _ translated) universes
 (local_model := direct_local_model _ universes).

(** Reading a neutral term and exposing its inferred type select smaller
    certificates, including when the term is a case, projection or fix spine. *)
Theorem direct_certified_neutral_reader Γ f n A s
 (cert : C.deep_neutral Σ Γ f n A s) :
 {T : term & {source : template_principal_source (Σ := Σ) Γ f T &
   typing Σ Γ f T *
   {trace : C.whred Σ Γ T A &
     (typing Σ Γ T (tSort s) * (csize trace < csize cert)) *
     (forall evidence : template_partial_evidence (Σ := Σ),
       csize cert <= comparison_forest_size evidence.1 ->
       (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
         template_partial_evidence_lt
           (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query)) evidence ->
         forall u, typing Σ Δ U (tSort u) ->
         graph body (direct_local (request_whnf (trans_local Δ) (trans U)))
           (Some (trans query.(head_task_end)))) ->
       graph body (direct_local (request_infer (trans_local Γ) (trans f))) (Some (trans T)))}}}.
Proof.
 destruct (template_neutral_principal_source wfΣ hInj hNorm Γ f n A s cert)
   as [T [source typed]].
 destruct (template_model_reader wfΣ hNorm hInj model _ cert _ source)
   as [trace [[sorted lower] read]].
 exists T, source. split; [exact typed|]. exists trace. split; [exact (sorted, lower)|].
 intros evidence bounded earlier.
 unfold model in read. cbn [reader_infer reader_head staged_principal_reader_model] in read.
 rewrite staged_completed_view_completed in read.
 apply (read _ bounded). intros Δ U query smaller.
 apply earlier. left. cbn [fst]. rewrite template_task_forest_size. exact smaller.
Qed.
End ReaderProgress.
