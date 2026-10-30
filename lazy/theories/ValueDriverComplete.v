(* Distributed under the terms of the MIT license. *)
(** * WP-V5: the rejections of the value driver, and its certified verdict

    The value driver never rejects convertible inputs
    ([template_direct_rejection_sound_value]), from part B's
    [vcomplete_all]; with V4's acceptance soundness this discharges the
    [rejections] premise of [ValueDriverVerdict.template_direct_verdict_value]:
    every answer of [value_compare] is the certified one
    ([template_direct_certified_agreement_value], the statement of
    [TemplateConversionEngineVerdict.template_direct_certified_agreement_engine]),
    whatever the fuel and the unfolding oracle. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateFixpointCompleteness.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionSimulations
  TemplateConversionFoundations PCUICSafeConversionComplete.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionSimulationsFuel
  TemplateConversionFoundationsFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic PCUICSafeConversionComplete.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound ValueDriverVerdict ValueDriverCompleteB ValueDriverCompleteC3.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverComplete (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue).
(** WP-U7f3b: the entry block's guard (§2.6 D2). *)
Module GS := VGuard1S L.
Module C3 := ValueDriverCompleteC3 L GS.
Module B := C3.B.
Module V := B.V.
Import V.D.

Section Final.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation universes := (template_universes Σ).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).

(** Part B's walks (part C: [ValueDriverCompleteC3.walks_invariant_holds]). *)
Let walks : forall oracle P, exists w, @B.walks_invariant cf _ Σ declarations oracle P w :=
  C3.walks_invariant_holds wfΣ hInj hNorm hComparison translated.

Theorem template_direct_rejection_sound_value oracle fuel {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some false) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False.
Proof.
 intros [converted].
 unfold value_compare in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)); [discriminate|].
 destruct (Sort.is_sprop s); [discriminate|].
 rw V.trans_value_goals in computed.
 destruct (L.load fuel declarations (trans_local Γ) _) as [[P vs]|] eqn:loaded; [|discriminate].
 destruct (V.hyps_typed wfΣ Γ (typing_wf_local left)) as [As typedH].
 pose proof (all := L.load_holds env fuel Γ _ (tSort s :: A :: A :: As) P vs
   ltac:(constructor; [exact sorted|constructor; [exact left|constructor; [exact right|exact typedH]]]) loaded).
 pose proof (cok := L.ctx_ok_load fuel Γ _ P vs loaded).
 destruct vs as [|vA [|vt [|vu hyps]]]; try discriminate computed.
 inversion all as [|? ? ? ? mA all1]; subst. inversion all1 as [|? ? ? ? mt all2]; subst.
 inversion all2 as [|? ? ? ? mu all3]; subst.
 destruct (walks oracle P) as [w wok].
 destruct (B.vcomplete_all wfΣ hInj hNorm hComparison translated oracle P w wok fuel)
   as [[compares] _].
 discriminate (compares Γ hyps A s s t u vA vt vu false
   (V.hyps_ctx_ok wfΣ declarations P Γ hyps (typing_wf_local left) cok all3) sorted eq_refl mA mt mu converted computed).
Qed.

(** The statement of [template_direct_certified_agreement_engine]. *)
Theorem template_direct_certified_agreement_value oracle fuel {Γ A s t u answer}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) :
 answer = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq (lazy_heads _)) (sq hNorm) (sq hComparison) left right sorted).
Proof.
 apply (proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) (sq (lazy_heads _)) left right sorted)).
 destruct left as [left], right as [right], sorted as [sorted].
 exact (V.template_direct_verdict_value wfΣ hInj hNorm translated oracle fuel
   (template_direct_rejection_sound_value oracle fuel sorted left right) sorted left right computed).
Qed.

Corollary template_direct_fuel_consistent_value oracle fuel other_fuel {Γ A s t u answer other_answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer)
 (other_computed : value_compare declarations universes oracle other_fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some other_answer) : answer = other_answer.
Proof.
 pose proof (first := template_direct_certified_agreement_value oracle fuel (sq left) (sq right) (sq sorted) computed).
 pose proof (second := template_direct_certified_agreement_value oracle other_fuel (sq left) (sq right) (sq sorted) other_computed).
 congruence.
Qed.
End Final.
End ValueDriverComplete.
