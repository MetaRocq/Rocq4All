(* Distributed under the terms of the MIT license. *)
(** * The comparison worker on two types, for arbitrary operations

    [TemplateConversionVerdicts.TemplateConversionWorkerPositive.template_compare_worker_types_accepts]
    with the block's operations at the smaller budget abstracted.  The old
    proof reads the head of [tSort] by computation ([template_whnf] returns
    a sort as it is); here that is a hypothesis, which the engine-driven
    block meets by its sort shortcut ([engine_whnf_sort]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionSimulations
  TemplateConversionVerdicts.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionSimulationsFuel
  TemplateConversionVerdictsFuel TemplateConversionLevelSpec.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionSimulations.TemplateConversionReadiness
  TemplateConversionSimulationsFuel.TemplateConversionReadiness
  TemplateConversionVerdicts.TemplateConversionWorkerPositive
  TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive TemplateConversionLevelSpec.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section WorkerTypes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (n : nat).
Local Abbreviation universes := (template_universes Σ).
Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (worker : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Local Abbreviation compare := (template_compare_with n worker).

Theorem template_worker_types_level
 (sort_head : forall Γ s, head Γ (Ast.tSort s) = Some (Ast.tSort s))
 (regular : level_compare_regular compare) (ready : level_head_ready head)
 (heads : level_heads Σ head) (types : level_types Σ compare) (neutrals : level_neutrals Σ neutral)
 {Γ t u sa sb}
 (left : typing Σ Γ t (tSort sa)) (right : typing Σ Γ u (tSort sb))
 (computed : template_compare_step declarations universes head compare neutral (trans_local Γ)
   (Ast.tSort sa) (Sort.super sa) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u (tSort sa) ∥.
Proof.
 destruct (head (trans_local Γ) (trans t)) as [rawt|] eqn:readt.
 2:{ unfold template_compare_step in computed. rw sort_head readt in computed. discriminate. }
 destruct (head (trans_local Γ) (trans u)) as [rawu|] eqn:readu.
 2:{ unfold template_compare_step in computed. rw sort_head readt readu in computed. discriminate. }
 rw (template_compare_step_sorted_heads _ _ _ _ _ _ _ _ _ _ _ _ (sort_head _ sa) readt readu) in computed.
 destruct (heads _ _ _ _ left readt) as [[t' [erasedt convertedt]]].
 destruct (heads _ _ _ _ right readu) as [[u' [erasedu convertedu]]].
 pose proof (typedt := (cumul_typing wfΣ _ Conv _ _ _ convertedt).2).
 pose proof (typedu := (cumul_typing wfΣ _ Conv _ _ _ convertedu).2).
 pose proof (readyt := ready _ _ _ readt).
 pose proof (readyu := ready _ _ _ readu).
 rw -erasedt in readyt. rw -erasedu in readyu.
 rw -erasedt -erasedu in computed.
 destruct (template_compare_ready_heads_accepts wfΣ hInj hNorm _ _
   (fun Δ A B sa sb l r c => types Δ A B sa sb l r
     (eq_trans (eq_sym (proj2 regular _ sa _ _)) c))
   neutrals typedt typedu readyt readyu computed) as [compared].
 apply sq. eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|exact convertedt|].
 eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|exact compared|].
 eapply conv_retarget; [apply cumul_Sym; exact convertedu|].
 exact (cumul_typing wfΣ _ Conv _ _ _ compared).2.
Qed.
End WorkerTypes.
