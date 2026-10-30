(* Distributed under the terms of the MIT license. *)
(** * ValueTreeEntriesNos.v — the fuelled verdict of the type-agreement path (WP-LIM-9 entry)

    [LAZY_URP_NOFUEL.md] §2.15 item 10, §3 WP-LIM-9.  Gate [lazy/gates/WP-urp-lim910.md].

    [ValueTreeEntries.value_types_pw delta oracle] answers, on two typed
    types [A : tSort s], [B : tSort r], only the conversion [A ≡ B : tSort s]
    ([types_verdict_pw]), and is defined there ([value_types_pw_total]):
    - §1 the fuelled verdict of the path [load [A; B; hyps]; vtypes]
      ([NosTypes.types_verdict_nos], for every [VALUE_ENGINE]): the
      acceptance half is the block's [vtypes] soundness (the [types]
      component of [ValueDriverVerdict.vsound_all], heterogeneous: the two
      sides at their own types), the rejection half its completeness
      ([vc_types] of [ValueDriverCompleteB.vcomplete_all], [lc_types]);
    - §2 the transfer from the fuel-free entry to that path at a large
      fuel, as [ValueTreeLazy.template_direct_verdict_pw_lazy] /
      [ValueTreeEager.template_direct_verdict_pw_eager] do for
      [value_compare_pw] ([ValueDriverTreeEq]'s [types_fuel_eq] at mode
      [true] with the guard [guard1_eq]);
    - §3 definedness: the load's domain ([ValueTableSN.load_domain_typed]),
      then the [Dtypes] call's domain from the driver's domain induction
      ([ValueTreeRoot.dr_total_g]) at the root invariant of a [Dtypes]
      call (the two sides' own elements, kind 9, no [τ]);
    - §4 [types_verdict_lazy]/[_eager]: [ValueDirectEntries.types_verdict]
      under the engines' assumptions (as [ValueTreeRoot.lazy_verdicts_lazy]). *)
From Stdlib Require Import List Arith Lia.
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
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require Import ValueDriverComplete.
From MetaRocq.Lazy Require PartialLazy PartialLazyFuel ValueCall VGTree ValueDriverTree ValueDriverTreeEq
  ValueTreeEngine ValueTreeOps ValueLazyD ValueEager TemplateSyntacticShortcut VGInstance ValueDirectModel
  ValueDirectEntries ValueTreeEntries ValueTreeLazy ValueTreeEager ValueTreeRoot ValueTreeGood ValueTreeGoodUnfold
  ValueTableSN ValueTreeDomain ValueTreeTotal ValueTreeMeasure ValueTreeVerdict ValueTree Red1aK.
From Partial Require Import Partial.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ValueCall ValueTreeEngine ValueTreeEntries.

Lemma trans_hyp_goals (Γ : context) :
  hyp_goals (trans_local Γ) = map trans (mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ).
Proof. unfold hyp_goals, mapi. exact (ValueTreeRoot.trans_mapi_types Γ 0). Qed.

(** ** 1. The fuelled path: [load [A; B; hyps]; vtypes] *)

Module NosTypes (L : VALUE_ENGINE with Definition value := ILLazyMachine.tvalue).
Module VC := ValueDriverComplete L.
Module V := VC.V.
Import V.D.

Definition value_types_nos (decls : Ast.Env.global_declarations) (universes : template_universe_comparison)
  (oracle : kername + nat -> kername + nat -> bool) (fuel : nat) (Γ : Ast.Env.context) (A B : Ast.term) : option bool :=
  match L.load fuel decls Γ (A :: B :: hyp_goals Γ) with
  | Some (P, vA :: vB :: hyps) => vtypes universes oracle P fuel hyps vA vB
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

Theorem types_verdict_nos oracle fuel {Γ A B s r answer}
 (sortedA : typing Σ Γ A (tSort s)) (sortedB : typing Σ Γ B (tSort r))
 (computed : value_types_nos declarations universes oracle fuel (trans_local Γ) (trans A) (trans B) = Some answer) :
 answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv A B (tSort s) ∥.
Proof.
 unfold value_types_nos in computed. rewrite trans_hyp_goals in computed.
 change (trans A :: trans B :: map trans (mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ))
   with (map trans (A :: B :: mapi (fun j d => lift (S j) 0 d.(decl_type)) Γ)) in computed.
 destruct (L.load fuel declarations (trans_local Γ) _) as [[P vs]|] eqn:loaded; [|discriminate].
 pose proof (wfΓ := typing_wf_local sortedA).
 destruct (V.hyps_typed wfΣ Γ wfΓ) as [As typedH].
 pose proof (all := L.load_holds env fuel Γ _ (tSort s :: tSort r :: As) P vs
   ltac:(constructor; [exact sortedA|constructor; [exact sortedB|exact typedH]]) loaded).
 pose proof (cok := L.ctx_ok_load fuel Γ _ P vs loaded).
 destruct vs as [|vA [|vB hyps]]; try discriminate computed.
 inversion all as [|? ? ? ? mA all1]; subst. inversion all1 as [|? ? ? ? mB all2]; subst.
 pose proof (ok := V.hyps_ctx_ok wfΣ declarations P Γ hyps wfΓ cok all2).
 split.
 - intros ->.
   destruct (V.vsound_all wfΣ hInj hNorm translated oracle P fuel) as [_ _ types].
   exact (types Γ hyps A B (tSort s) (tSort r) vA vB ok sortedA sortedB mA mB computed).
 - intros [converted].
   destruct (VC.C3.walks_invariant_holds wfΣ hInj hNorm hComparison translated oracle P) as [w wok].
   destruct (VC.B.vcomplete_all wfΣ hInj hNorm hComparison translated oracle P w wok fuel)
     as [[_ types] _].
   exact (types Γ hyps A B s vA vB answer ok sortedA mA mB converted computed).
Qed.
End Verdict.
End NosTypes.

Module NLT := NosTypes ValueLazyD.LazyValueMD.
Module NET := NosTypes ValueEager.EagerValueM.

