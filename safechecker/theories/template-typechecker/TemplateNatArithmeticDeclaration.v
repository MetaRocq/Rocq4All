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
 guard (guard_valid : direct_recursive_guard_spec (Σ := Σ) (direct_cast_view declarations valid_instance) guard).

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
       TypingCertificates.whnf Σ Γ H ∥).
 { intros Γ A s typed.
   destruct (template_split_type_head_total wfΣ hInj hHeads hNorm hComparison translated Γ A s typed)
    as [H [[converted normal] computed]].
   exists H. split.
   - exact (@template_split_graph_execute _ _ certified_backend _ _ computed).
   - apply sq. split; [split; [exact (conv_typing wfΣ _ _ _ _ converted).2|exact converted]|exact normal]. }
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
 constructor.
 - exact heads.
 - intros Γ t u A s [left] [right] [sorted].
   change (exists answer, native_opaque_conversion declarations (template_universes Σ)
     (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
     (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥)).
   exact (UntypedNativeBytes.native_opaque_complete wfΣ hInj hHeads hNorm hComparison
     (arithmetic_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances) Γ t u A s left right sorted).
 - exact types.
 - exact (direct_cumul_complete wfΣ hInj hNorm hComparison declarations certified_backend heads types).
 - exact (direct_cumul_total wfΣ hInj hNorm declarations certified_backend heads types).
 - exact (direct_cumul_sound wfΣ hInj hHeads hNorm hComparison declarations certified_backend heads types).
 - intros Γ t u A s left right sorted.
   exact (infer_template_conversion_backend_total wfΣ hInj hHeads hNorm hComparison
     environment head_rule leaves arithmetic_backend_values left right sorted).
Defined.

Definition arithmetic_direct_check_model : direct_check_model Σ := {|
 direct_model_environment := wfΣ;
 direct_model_injectivity := hInj;
 direct_model_retro := retro;
 direct_model_normalization := hNorm;
 direct_model_comparison := hComparison;
 direct_model_declarations := declarations;
 direct_model_signatures := completed_direct_signatures declarations;
 direct_model_backend := certified_backend;
 direct_model_translation := completed_direct_environment_contract wfΣ declarations translated;
 direct_model_conversion := arithmetic_direct_conversion_contract
|}.

Lemma direct_arithmetic_constant_check_correct
 (eq_surface : quot_eq_surface Σ.1 Σ.1.(retroknowledge).(Retroknowledge.retro_eq)) kn raw :
 exists result, direct_arithmetic_constant_check declarations (template_universes Σ)
   valid_sort valid_instance guard Σ.1.(retroknowledge) kn raw ↦ result /\
 match result with
 | None => True
 | Some c => ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d * (trans_constant_body d = c) ∥ /\
    c = direct_constant_view declarations valid_instance raw
 end.
Proof.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as translated_environment.
 pose proof arithmetic_direct_conversion_contract as comparison.
 destruct (direct_constant_declaration_correct wfΣ hInj hNorm hComparison
   translated_environment comparison valid_sort valid_instance sorts instances _ guard_valid eq_surface kn raw)
   as [[s|] [computed sound]].
 - exists (Some (direct_constant_view declarations valid_instance raw)). split.
   + unfold direct_arithmetic_constant_check. eapply hasdef_bind; [exact computed|apply hasdef_ret].
   + split; [exact sound|reflexivity].
 - exists None. split; [|exact I]. unfold direct_arithmetic_constant_check.
   eapply hasdef_bind; [exact computed|apply hasdef_ret].

Qed.
End Correctness.

Lemma direct_signature_lookup_contract_agree {cf : checker_flags}
    {Σ : global_env_ext} {declarations}
    {signatures signatures' : direct_signature_backend declarations}
    (left : direct_environment_contract Σ declarations signatures)
    (right : direct_environment_contract Σ declarations signatures') ind :
  @direct_signature_lookup declarations signatures ind =
  @direct_signature_lookup declarations signatures' ind.
Proof.
  destruct (@direct_signature_lookup declarations signatures ind) as [[md id]|] eqn:found.
  - destruct (left.(direct_signature_reflection) _ _ _ found)
      as [m [i [declared [-> ->]]]].
    symmetry. exact (right.(direct_signature_forward) _ _ _ declared).
  - destruct (@direct_signature_lookup declarations signatures' ind) as [[md id]|] eqn:other;
      [|reflexivity].
    destruct (right.(direct_signature_reflection) _ _ _ other)
      as [m [i [declared [same_md same_id]]]].
    pose proof (left.(direct_signature_forward) _ _ _ declared) as forward.
    rewrite found in forward. discriminate.
Qed.

Definition arithmetic_complete_settings {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (settings : direct_complete_settings Σ)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some settings.(direct_complete_declarations)) :
 direct_complete_settings Σ.
Proof.
 refine {|
 direct_complete_model := arithmetic_direct_check_model
  (retro := settings.(direct_complete_model).(direct_model_retro))
  settings.(direct_complete_model).(direct_model_environment)
  settings.(direct_complete_model).(direct_model_injectivity)
  (direct_model_heads settings.(direct_complete_model))
  settings.(direct_complete_model).(direct_model_normalization)
  settings.(direct_complete_model).(direct_model_comparison)
  settings.(direct_complete_declarations) translated
  settings.(direct_complete_sort) settings.(direct_complete_instance)
  settings.(direct_complete_sorts) settings.(direct_complete_instances);
 direct_complete_sort := settings.(direct_complete_sort);
 direct_complete_instance := settings.(direct_complete_instance);
 direct_complete_sorts := settings.(direct_complete_sorts);
 direct_complete_instances := settings.(direct_complete_instances);
 direct_complete_guard := settings.(direct_complete_guard)
 |}.
 - eapply direct_recursive_guard_spec_ext; [|exact settings.(direct_complete_guard_sound)].
   intro raw. eapply direct_cast_view_ext.
   + eapply direct_signature_lookup_contract_agree.
     * exact settings.(direct_complete_model).(direct_model_translation).
     * exact (completed_direct_environment_contract
         settings.(direct_complete_model).(direct_model_environment) _ translated).
   + intros; reflexivity.
 - eapply direct_recursive_guard_complete_ext; [|exact settings.(direct_complete_guard_total)].
   intro raw. eapply direct_cast_view_ext.
   + eapply direct_signature_lookup_contract_agree.
     * exact settings.(direct_complete_model).(direct_model_translation).
     * exact (completed_direct_environment_contract
         settings.(direct_complete_model).(direct_model_environment) _ translated).
   + intros; reflexivity.
Defined.

Lemma direct_arithmetic_constant_check_complete
 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (settings : direct_complete_settings Σ)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some settings.(direct_complete_declarations))
 (forward : direct_forward_translation settings) kn d
 (typed : on_constant_decl (lift_typing typing) Σ kn d) :
 direct_constant_view settings.(direct_complete_declarations) settings.(direct_complete_instance)
   (trans_constant_body d) = trans_constant_body d /\
 direct_arithmetic_constant_check settings.(direct_complete_declarations) (template_universes Σ)
   settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
   Σ.1.(retroknowledge) kn (trans_constant_body d) ↦ Some (trans_constant_body d).
Proof.
 pose (accelerated := arithmetic_complete_settings settings translated).
 destruct (direct_constant_declaration_complete accelerated forward kn d typed) as [view [s computed]].
 change (direct_constant_view settings.(direct_complete_declarations) settings.(direct_complete_instance)
   (trans_constant_body d) = trans_constant_body d) in view.
 split; [exact view|].
 unfold direct_arithmetic_constant_check. eapply hasdef_bind; [exact computed|]. cbn beta iota.
 rewrite view. apply hasdef_ret.
Qed.
