From MetaRocq.UntypedSafeChecker Require Import UntypedNativeBytes.
(* Distributed under the terms of the MIT license. *)
(** Constant checking with equation-validated arithmetic. Registration and
    equation checks always use the reference runner, including when constant
    checking itself uses the accelerated runner. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionBackend
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionCumul TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateConversionPartialProofs
 TemplateConversionFoundations TemplateConversionSplitTypes PCUICSafeConversionView TemplateNatArithmeticBackend
 TemplateNatArithmeticBackendProofs TemplateNatBooleanBackend TemplateNatBooleanBackendProofs TemplateNatWorkerBackend TemplateNatWorkerBackendProofs TemplateNatArithmeticSource TemplateDirectCheckCompleteness TemplateDirectDeclarationCheckCompleteness.
From MetaRocq.UntypedSafeChecker Require Import UntypedOpaqueConversion UntypedOpaqueCorrectness.
From Partial Require Import Partial Util.
Import TemplateConversionTwoContextsInferredTotal TemplateConversionTwoContextsLocalModel.
Local Open Scope type_scope.

Definition direct_arithmetic_constant_check declarations universes valid_sort valid_instance
 guard retro kn raw :=
 p_bind (direct_constant_declaration declarations universes
  (backend := arithmetic_worker_driver declarations universes valid_sort valid_instance)
  valid_sort valid_instance guard retro kn raw) (fun primary => match primary with
 | Some _ => p_ret (Some (direct_constant_view declarations valid_instance raw))
 | None => p_ret None
 end).

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 guard (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).

Local Instance certified_backend : template_split_backend declarations (template_universes Σ) :=
 arithmetic_source_backend declarations (template_universes Σ)
   (arithmetic_worker_certified_backend wfΣ hInj hHeads hNorm hComparison
     declarations translated valid_sort valid_instance sorts instances).
Local Instance certified_source_reader : template_split_source_reader Σ declarations
 (template_universes Σ) certified_backend.
Proof.
 constructor. intros Γ ind inst md id declared.
 exact (@template_view_inductive_reader cf Σ declarations (template_universes Σ)
   (template_completed_backend declarations (template_universes Σ))
   (template_completed_source_reader wfΣ declarations translated (template_universes Σ))
   Γ ind inst md id declared).
Defined.
Let environment := template_completed_environment_view wfΣ declarations translated.
Let head_rule := TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body
 wfΣ hInj hHeads hNorm hComparison translated
 (model := template_split_local_model declarations (template_universes Σ) (backend := certified_backend))
 (TemplateConversionFoundations.TemplateConversionEnvironment.template_universes_quot_complete Σ declarations translated).
Let leaves := template_split_completed_leaves wfΣ translated.

Lemma arithmetic_backend_values Γ t u A s
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer, @template_backend_run declarations (template_universes Σ) certified_backend
  (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u)) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := A; problem_sort := s; problem_kind := CompareValue;
    problem_left_typed := left; problem_right_typed := right; problem_type_sorted := sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
   (origin_own_request problem) eq_refl) as [answer [computed agreement]].
 exists answer. split; [|exact agreement].
 exact (@template_split_graph_execute _ _ certified_backend _ _ computed).
Qed.

Definition arithmetic_direct_conversion_contract : direct_conversion_contract Σ declarations certified_backend.
Proof.
 assert (heads : forall Γ A s, typing Σ Γ A (tSort s) ->
   exists H, @template_backend_run declarations (template_universes Σ) certified_backend
     (split_local (request_whnf (trans_local Γ) (trans A))) ↦ Some (trans H) /\
     ∥ typing Σ Γ H (tSort s) * convSpec0 typing Σ Γ A H (tSort s) *
       TypingCertificates.whnf Σ Γ H * TypingCertificates.whred Σ Γ A H ∥).
 { intros Γ A s typed.
   destruct (template_split_type_head_total_with_reduction wfΣ hInj hHeads hNorm hComparison translated Γ A s typed)
    as [H [[[converted normal] reduced] computed]].
   exists H. split.
   - exact (@template_split_graph_execute _ _ certified_backend _ _ computed).
   - apply sq. split; [split; [split; [exact (conv_typing wfΣ _ _ _ _ converted).2|exact converted]|exact normal]|exact reduced]. }
 assert (types : forall Γ X Y a b, typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
   exists answer, @infer_template_backend_types_conversion declarations (template_universes Σ) certified_backend
     (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
     (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥)).
 { intros Γ X Y a b hX hY.
   unfold infer_template_backend_types_conversion.
   change (template_use_cumulativity (template_universes Σ)) with (@use_cumulativity cf).
   destruct use_cumulativity eqn:mode.
   - change (exists answer, native_opaque_conversion declarations (template_universes Σ)
       (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
       (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥)).
     exact (UntypedNativeBytes.native_opaque_types_complete wfΣ hInj hHeads hNorm hComparison
       (arithmetic_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated
         valid_sort valid_instance sorts instances) Γ X Y a b hX hY).
   - pose proof (infer_template_types_conversion_backend wfΣ hInj hHeads hNorm hComparison
       environment head_rule leaves arithmetic_backend_values hX hY) as compared.
     unfold infer_template_types_conversion_with in compared.
     change (template_use_cumulativity (template_universes Σ)) with (@use_cumulativity cf) in compared.
     now rewrite mode in compared. }
 pose proof (direct_model_head_forget_reduction heads) as head_total.
