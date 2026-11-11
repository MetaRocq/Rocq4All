(* Distributed under the terms of the MIT license. *)
(** Check open worker equations on the unchanged reference backend. A trace
    observation is only a candidate; both sides are independently typed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateDirectConversionModel TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateNatArithmeticValidation
 TemplateNatArithmeticBackend TemplateNatArithmeticBackendProofs TemplateNatBooleanFrameValidation.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition arithmetic_worker_term_check declarations universes valid_sort valid_instance
 ind context term :=
 direct_check declarations universes context
  (arithmetic_frame_infer declarations universes valid_sort valid_instance term context)
  (Ast.tInd ind []).

Definition arithmetic_worker_equation_check declarations universes valid_sort valid_instance
 ind context lhs rhs :=
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ =>
  direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context) (fun _ =>
  direct_bind (arithmetic_worker_term_check declarations universes valid_sort valid_instance ind context lhs) (fun _ =>
  direct_bind (arithmetic_worker_term_check declarations universes valid_sort valid_instance ind context rhs) (fun _ =>
  p_bind (isconv_template_split declarations universes context (Ast.tInd ind []) Sort.type1 lhs rhs)
   (fun result => p_ret (match result with Some true => Some tt | _ => None end)))))
 end.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Lemma arithmetic_worker_term_check_correct Γ term :
 wf_local Σ Γ ->
 exists result, arithmetic_worker_term_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) (trans_local Γ) term ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ source, typing Σ Γ source (literal_nat_type key) * (trans source = term) ∥ end.
Proof.
 intros local. unfold arithmetic_worker_term_check.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 change (Ast.tInd (mkInd key 0) []) with (trans (literal_nat_type key)).
 eapply direct_check_correct with (Γ := Γ) (A := literal_nat_type key) (s := Sort.type1); eauto.
 - exact (literal_rule_type_typing Γ key md view local found).
 - eapply arithmetic_frame_infer_correct; eauto.
Qed.

Lemma arithmetic_worker_term_accepted Γ term result :
 wf_local Σ Γ ->
 arithmetic_worker_term_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (trans_local Γ) term ↦ Some result ->
 ∥ ∑ source, typing Σ Γ source (literal_nat_type key) * (trans source = term) ∥.
Proof.
 intros local observed. destruct (arithmetic_worker_term_check_correct Γ term local)
  as [answer [execution correct]].
 pose proof (direct_hasdef_unique _ _ _ execution observed) as same.
 subst answer. exact correct.
Qed.

Record arithmetic_worker_equation_certificate context lhs rhs := {
 checked_worker_context : PCUICEnvironment.context;
 checked_worker_left : term;
 checked_worker_right : term;
 checked_worker_context_wf : wf_local Σ checked_worker_context;
 checked_worker_context_erasure : trans_local checked_worker_context = context;
 checked_worker_left_typed : typing Σ checked_worker_context checked_worker_left (literal_nat_type key);
 checked_worker_right_typed : typing Σ checked_worker_context checked_worker_right (literal_nat_type key);
 checked_worker_left_erasure : trans checked_worker_left = lhs;
 checked_worker_right_erasure : trans checked_worker_right = rhs;
 checked_worker_equation : convSpec0 typing Σ checked_worker_context
   checked_worker_left checked_worker_right (literal_nat_type key)
}.

Theorem arithmetic_worker_equation_check_sound context lhs rhs :
 arithmetic_worker_equation_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) context lhs rhs ↦ Some tt ->
 ∥ arithmetic_worker_equation_certificate context lhs rhs ∥.
Proof.
 unfold arithmetic_worker_equation_check.
 destruct (template_nat_literal_type declarations (mkInd key 0)) as [raw_type|] eqn:native;
 [|intros impossible;apply arithmetic_validation_return_inv in impossible;discriminate].
 intros observed. unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[context_result|] [context_run next]];
 [|apply arithmetic_validation_return_inv in next;discriminate].
 assert (context_good : ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = context) ∥).
 { eapply arithmetic_context_validated; eauto. destruct context_result;exact context_run. }
 destruct context_good as [[Γ [local erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ next) as [[left_result|] [left_run next']];
 [|apply arithmetic_validation_return_inv in next';discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ next') as [[right_result|] [right_run comparison_run]];
 [|apply arithmetic_validation_return_inv in comparison_run;discriminate].
 rewrite <- erased in left_run,right_run.
 destruct (arithmetic_worker_term_accepted Γ lhs left_result local left_run)
   as [[left [left_typed left_erased]]].
 destruct (arithmetic_worker_term_accepted Γ rhs right_result local right_run)
   as [[right [right_typed right_erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ comparison_run) as [[answer|] [compared returned]];
 [|apply arithmetic_validation_return_inv in returned;discriminate].
 destruct answer;apply arithmetic_validation_return_inv in returned;[|discriminate].
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
   (sq left_typed) (sq right_typed) (sq (literal_rule_type_typing Γ key md view local found)))
   as [answer [execution agrees]].
 rewrite erased,left_erased,right_erased in execution.
 pose proof (direct_hasdef_unique _ _ _ execution compared) as same.
 injection same as same. subst answer.
 destruct (proj1 agrees eq_refl) as [equation].
 apply sq. refine {| checked_worker_context := Γ; checked_worker_left := left;
  checked_worker_right := right |};assumption.
Qed.

Theorem arithmetic_worker_equation_check_total context lhs rhs :
 exists result, arithmetic_worker_equation_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) context lhs rhs ↦ result.
Proof.
 unfold arithmetic_worker_equation_check.
 destruct (template_nat_literal_type declarations (mkInd key 0)) as [raw_type|] eqn:native;
 [|exists None;apply hasdef_ret].
 destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison
  declarations translated valid_sort valid_instance sorts instances context)
  as [[context_result|] [context_run context_good]].
 2:{ exists None. now apply direct_bind_none. }
 destruct context_good as [[Γ [local erased]]].
 destruct (arithmetic_worker_term_check_correct Γ lhs local) as [[left_result|] [left_run left_good]].
 2:{ exists None. eapply direct_bind_some;[exact context_run|].
     apply direct_bind_none. now rewrite <- erased. }
 destruct (arithmetic_worker_term_check_correct Γ rhs local) as [[right_result|] [right_run right_good]].
 2:{ exists None. eapply direct_bind_some;[exact context_run|].
     eapply direct_bind_some;[now rewrite <- erased|].
     apply direct_bind_none. now rewrite <- erased. }
 destruct left_good as [[left [left_typed left_erased]]],
  right_good as [[right [right_typed right_erased]]].
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
   (sq left_typed) (sq right_typed) (sq (literal_rule_type_typing Γ key md view local found)))
   as [answer [compared agrees]].
 rewrite erased,left_erased,right_erased in compared.
 exists (if answer then Some tt else None).
 eapply direct_bind_some;[exact context_run|].
 eapply direct_bind_some;[now rewrite <- erased|].
 eapply direct_bind_some;[now rewrite <- erased|].
 eapply hasdef_bind;[exact compared|].
 destruct answer;apply hasdef_ret.
Qed.

End Correctness.
