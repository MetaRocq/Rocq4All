(* Distributed under the terms of the MIT license. *)
(** The generic singleton rule applies to the direct runner: the guard is
    a recursive direct comparison, and both outcomes have the same local
    semantics as the certified rule. Joint comparison totality remains open. *)
From MetaRocq.UntypedSafeChecker Require Import UntypedDirectConversion UntypedDirectLocalModel.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionPartialProofs TemplateConversionVerdicts PartialFixpointGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From Partial Require Import Util Partial PFix.
Import TemplateConversionPartialSingleton TemplateConversionLocalModel.
Module D := PCUICDeepNormal.

Section Singleton.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Instance model : template_local_model declarations universes := direct_local_model declarations universes.
Local Abbreviation body := (direct_step declarations universes).

Theorem direct_singleton_simulation Γ ci p c brs T
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T) guard result
 (compared : graph body (direct_conv (trans_local (D.ic_context d))
   (trans (D.ic_left d)) (trans (D.ic_right d))) (Some guard))
 (continued : constructor_fields_are_proofs d.(D.ic_cdecl) && guard = true ->
   graph body (direct_local (request_whnf (trans_local Γ) (trans (D.ic_reduct d)))) (Some result)) :
 graph body (direct_local (request_whnf (trans_local Γ) (trans (tCase ci p c brs))))
   (if constructor_fields_are_proofs d.(D.ic_cdecl) && guard
    then Some result else Some (trans (tCase ci p c brs))).
Proof.
 apply (template_partial_singleton_simulation (model := model) wfΣ translated Γ ci p c brs T d typed guard result).
 - cbn [template_local_call model direct_local_model].
   apply orec_returns_graph. apply orec_graph_returns in compared. exact compared.
 - exact continued.
Qed.

End Singleton.

From MetaRocq.UntypedSafeChecker Require Import UntypedDirectSoundness UntypedConversionSoundness.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICComputationalNormalSound PCUICComputationalNormalCertification.

Section SingletonSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** The recursive comparison's semantic induction hypothesis discharges the
    actual declarative singleton guard, at the predicate's sort. *)
Lemma direct_singleton_guard_conversion Γ ci p c brs T
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (accepted : direct_under (direct_sound_request (Σ := Σ))
   (direct_step declarations universes (direct_conv (trans_local (D.ic_context d))
     (trans (D.ic_left d)) (trans (D.ic_right d)))) (Some true)) :
 ∥ cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) (D.ic_right d) (tSort p.(psort)) ∥.
Proof.
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose proof (compared := direct_comparison_step_sound wfΣ hInj hNorm translated _ _ _ _ accepted).
 exact (compared eq_refl (D.ic_context d) (D.ic_left d) (D.ic_right d)
   eq_refl eq_refl eq_refl (tSort p.(psort)) (tSort p.(psort)) parts.2.2.2.2.1 parts.2.2.2.2.2
   (inr (p.(psort); p.(psort); (eq_refl, eq_refl)))).
Qed.

Theorem direct_singleton_contraction_sound Γ ci p c brs T
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = true)
 (accepted : direct_under (direct_sound_request (Σ := Σ))
   (direct_step declarations universes (direct_conv (trans_local (D.ic_context d))
     (trans (D.ic_left d)) (trans (D.ic_right d)))) (Some true)) :
 ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (D.ic_reduct d) T ∥.
Proof.
 destruct (direct_singleton_guard_conversion Γ ci p c brs T d typed accepted) as [guard].
 apply sq. exact (ComputationalSoundness.irrelevant_iota_step_comparison_sound wfΣ d fields guard typed).
Qed.
End SingletonSoundness.
