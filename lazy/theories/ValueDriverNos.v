(* Distributed under the terms of the MIT license. *)
(** * ValueDriverNos.v — the verdict of the value driver's path without its syntactic test (WP-U7e)

    The fuel-free entry ([ValueTreeEngine.value_compare_pw]) tests syntax
    with the structural [template_syntax_equal_s], which is weaker than the
    fuelled test of [ValueDriverBlock.value_compare] (it answers [false] on
    surface steps; WP-U7c).  So a [Some] answer of its driver path is the
    answer of the block's entry WITHOUT its test ([value_compare_nos]),
    which need not be [value_compare]'s at the same fuel.  This file gives
    that path its own verdict, for every [VALUE_ENGINE]: the second halves
    of [ValueDriverVerdict.template_direct_acceptance_sound_value] and
    [ValueDriverComplete.template_direct_rejection_sound_value] (their text
    from [Sort.is_sprop] on; neither reads the test), i.e. [vsound_all],
    [B.vcomplete_all], [L.load_holds], [hyps_ctx_ok]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts TemplateFixpointCompleteness PCUICSafeConversionComplete.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateConversionAgreementsFuel TemplateConversionVerdictsFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionVerdicts.TemplateConversionWorkerPositive
  TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulationsFuel.TemplateConversionSpine TemplateFixpointCompleteness
  PCUICSafeConversionComplete.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound ValueDriverSoundA
  ValueDriverSoundB ValueDriverSoundC ValueDriverSoundD ValueDriverSoundE ValueDriverSoundF.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require Import ValueDriverComplete.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ValueDriverNos (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue).
Module VC := ValueDriverComplete L.
Module V := VC.V.
Import V.D.

(** The block's entry without its syntactic test. *)
Definition value_compare_nos (decls : Ast.Env.global_declarations) (universes : template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) (fuel : nat) (Γ : Ast.Env.context) (A : Ast.term) (s : sort)
  (t u : Ast.term) : option bool :=
  if Sort.is_sprop s then Some true else
  match L.load fuel decls Γ (value_goals Γ A t u) with
  | Some (P, vA :: vt :: vu :: hyps) => vcompare universes oracle P fuel hyps vA s vt vu
  | _ => None
  end.

Section Verdict.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation universes := (template_universes Σ).
Let env : @L.spec_env cf _ _ Σ declarations := (wfΣ, (hInj, translated)).

Theorem nos_acceptance_sound oracle fuel {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : value_compare_nos declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 unfold value_compare_nos in computed.
 destruct (Sort.is_sprop s) eqn:irrelevant.
 { sq. apply cumul_PI; [exact left|exact right|].
   exists s. split; [exact sorted|]. destruct s; try discriminate irrelevant; reflexivity. }
 rw V.trans_value_goals in computed.
 destruct (L.load fuel declarations (trans_local Γ) _) as [[P vs]|] eqn:loaded; [|discriminate].
 destruct (V.hyps_typed wfΣ Γ (typing_wf_local left)) as [As typedH].
 pose proof (all := L.load_holds env fuel Γ _ (tSort s :: A :: A :: As) P vs
   ltac:(constructor; [exact sorted|constructor; [exact left|constructor; [exact right|exact typedH]]]) loaded).
 pose proof (cok := L.ctx_ok_load fuel Γ _ P vs loaded).
 destruct vs as [|vA [|vt [|vu hyps]]]; try discriminate computed.
 inversion all as [|? ? ? ? mA all1]; subst. inversion all1 as [|? ? ? ? mt all2]; subst.
 inversion all2 as [|? ? ? ? mu all3]; subst.
 destruct (V.vsound_all wfΣ hInj hNorm translated oracle P fuel) as [_ compares].
 exact (compares Γ hyps A s s t u vA vt vu
   (V.hyps_ctx_ok wfΣ declarations P Γ hyps (typing_wf_local left) cok all3) sorted eq_refl left right mA mt mu computed).
Qed.

Theorem nos_rejection_sound oracle fuel {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : value_compare_nos declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some false) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False.
Proof.
 intros [converted].
 unfold value_compare_nos in computed.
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
 destruct (VC.C3.walks_invariant_holds wfΣ hInj hNorm hComparison translated oracle P) as [w wok].
 destruct (VC.B.vcomplete_all wfΣ hInj hNorm hComparison translated oracle P w wok fuel)
   as [[compares] _].
 discriminate (compares Γ hyps A s s t u vA vt vu false
   (V.hyps_ctx_ok wfΣ declarations P Γ hyps (typing_wf_local left) cok all3) sorted eq_refl mA mt mu converted computed).
Qed.

Theorem template_direct_verdict_nos oracle fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : value_compare_nos declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 split.
 - intros ->. exact (nos_acceptance_sound oracle fuel sorted left right computed).
 - intro converted. destruct answer; [reflexivity|]. exfalso.
   exact (nos_rejection_sound oracle fuel sorted left right computed converted).
Qed.
End Verdict.
End ValueDriverNos.
