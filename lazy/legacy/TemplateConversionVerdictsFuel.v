(* Distributed under the terms of the MIT license. *)
(** * Legacy part of [MetaRocq.SafeChecker.TemplateConversionVerdicts]

    The definitions and proofs of [TemplateConversionVerdicts] (as of e4636bf62, the base of
    lv-lazy-pr) that unified-roundtrip-port removed and that [lazy/] still uses,
    directly or through each other, and nothing else: every command below is the
    e4636bf62 text in its original order, inside its original modules and
    sections, adapted only to the guard checker being a class parameter
    ([{gc : GuardChecker}], [{gcc : GuardCheckerCorrect}]).  The trimmed module
    is re-exported, so [TemplateConversionVerdictsFuel] is a superset of [TemplateConversionVerdicts];
    each reopened module first imports its trimmed namesake. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst
  PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp PCUICInduction
  PCUICSize.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal
  PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations TemplateMetadataCompleteness.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.
From MetaRocq.SafeChecker Require TemplateElaborationCompleteness PCUICConversionCongruence
  TemplateConversionAgreements.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateFixpointCompleteness TemplateBidirectional
  PCUICSafeConversionComplete.
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICSubstCongr.
From MetaRocq.SafeChecker Require PCUICSafeConversionView PCUICSafeConversionHeadComparison
  PCUICConstructorComparison.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver.
From MetaRocq.SafeChecker Require PCUICCertifiedNormalComputation PCUICCertifiedHeadComputation.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require PCUICCertifiedTypeComputation.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonEquivalence.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require PCUICFixArgumentRelevance.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalComparison.
From MetaRocq.PCUIC Require PCUICIrrelevantFields.
From MetaRocq.SafeChecker Require TemplateConversionPartial PartialFixpointGraph.
From Partial Require Util Partial PFix.
From MetaRocq.SafeChecker Require Export TemplateConversionVerdicts.
From MetaRocq.LazyLegacy Require TemplateMetadataCompletenessFuel TemplateConversionFuel
  TemplateConversionFoundationsFuel TemplateConversionSimulationsFuel
  TemplateConversionAgreementsFuel.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Module TemplateConversionWorkerPositive.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWorkerPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateElaborationCompleteness.
Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionBinders
  TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness
  TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive.
Definition template_compare_ready_heads (universes : template_universe_comparison)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool) Γ t u : option bool :=
 match t,u with
 | Ast.tSort s,Ast.tSort r => universes.(template_sort_compare) s r
 | Ast.tProd na A B,Ast.tProd nb C D =>
   if eqb na.(binder_relevance) nb.(binder_relevance) then
   template_and (template_compare_types compare Γ A C)
     (fun _ => template_compare_types compare (Ast.Env.vass na A :: Γ) B D)
   else Some false
 | _,_ => neutral Γ t u
 end.

Section CompareReadyHeads.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Variable neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis neutrals : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 neutral (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Lemma template_compare_ready_sorts {Γ sa sb T U}
 (left : typing Σ Γ (tSort sa) T) (right : typing Σ Γ (tSort sb) U)
 (computed : (template_universes Σ).(template_sort_compare) sa sb = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tSort sa) (tSort sb) T ∥.
Proof.
 change (Some (normal_sort_eqb Σ sa sb) = Some true) in computed.
 injection computed as accepted. apply normal_sort_eqb_spec in accepted.
 apply sq. eapply conv_retarget; [|exact left].
 eapply cumul_Sort; [exact (typing_wf_local left)| | |exact accepted].
 - exact (conv_boundary_Sort_wf left).
 - exact (conv_boundary_Sort_wf right).
Qed.
Lemma template_compare_ready_products {Γ na nb sa sb sc sd A B C D T U}
 (left : typing Σ Γ (tProd na sa sb A B) T)
 (right : typing Σ Γ (tProd nb sc sd C D) U)
 (computed : template_compare_ready_heads (template_universes Σ) compare neutral
   (trans_local Γ) (trans (tProd na sa sb A B)) (trans (tProd nb sc sd C D)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) (tProd nb sc sd C D) T ∥.
Proof.
 change ((if eqb na.(binder_relevance) nb.(binder_relevance) then
   template_and (template_compare_types compare (trans_local Γ) (trans A) (trans C))
     (fun _ => template_compare_types compare (trans_local (Γ ,, vass na sa A)) (trans B) (trans D))
   else Some false) = Some true) in computed.
 destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:names; [|discriminate].
 apply ReflectEq.eqb_eq in names.
 destruct (template_compare_types compare (trans_local Γ) (trans A) (trans C))
   as [domains|] eqn:checked_domain; [|discriminate].
 destruct domains; [|discriminate].
 pose proof (inv_left := inversion_tProd (wfΣ := wfΣ) left).
 pose proof (inv_right := inversion_tProd (wfΣ := wfΣ) right).
 pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
 pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
 destruct (types _ _ _ _ _ domain_left domain_right checked_domain) as [domains].
 pose proof (domain_sorts := sort_of_type_unique wfΣ hNorm hInj
   (cumul_typing wfΣ _ Conv _ _ _ domains).2 domain_right).
 destruct (carry_binder (sq wfΣ) names domain_sorts (sq inv_left.1) (sq inv_right.1)
   (sq domains) (sq inv_right.2)) as [right_codom].
 destruct (types _ _ _ _ _ inv_left.2 right_codom computed) as [converted_codom].
 apply (proj2 (template_products_conversion_iff wfΣ hInj hNorm left right)).
 split; [exact names|]. split; [exact (sq domains)|].
 exact (sq converted_codom).
Qed.
Theorem template_compare_ready_heads_accepts {Γ t u T U}
 (left : typing Σ Γ t T) (right : typing Σ Γ u U)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (computed : template_compare_ready_heads (template_universes Σ) compare neutral
   (trans_local Γ) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
 remember (trans t) as rawt eqn:erasedt. remember (trans u) as rawu eqn:erasedu.
 destruct rawt; destruct rawu;
   try solve [eapply neutrals; [exact left|exact right|rw -erasedt; exact left_ready|
     rw -erasedu; exact right_ready|rw -erasedt -erasedu; exact computed]].
 - symmetry in erasedt, erasedu. apply template_trans_sort_inv in erasedt. apply template_trans_sort_inv in erasedu. subst t u.
   exact (template_compare_ready_sorts left right computed).
 - destruct (template_trans_product_inv _ _ _ _ (eq_sym erasedt)) as [sa [sb [A [B [[-> erasedA] erasedB]]]]].
   destruct (template_trans_product_inv _ _ _ _ (eq_sym erasedu)) as [sc [sd [C [D [[-> erasedC] erasedD]]]]].
   eapply template_compare_ready_products; [exact left|exact right|].
   cbn [trans]. now rw erasedA erasedB erasedC erasedD.
Qed.
End CompareReadyHeads.

Lemma template_compare_step_sorted_heads declarations universes head compare neutral
 Γ assigned parent_sort t u t' u'
 (assigned_head : head Γ (Ast.tSort assigned) = Some (Ast.tSort assigned))
 (left_head : head Γ t = Some t') (right_head : head Γ u = Some u') :
 template_compare_step declarations universes head compare neutral Γ
   (Ast.tSort assigned) parent_sort t u =
 template_compare_ready_heads universes compare neutral Γ t' u'.
Proof.
 unfold template_compare_step. rw assigned_head left_head right_head. reflexivity.
Qed.

Section FunctionEtaAcceptance.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Variables (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Variable head : Ast.Env.context -> Ast.term -> option Ast.term.
Variable sort_of : Ast.Env.context -> Ast.term -> option sort.
Variable infer : Ast.Env.context -> Ast.term -> option Ast.term.
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Variable neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool.
Hypothesis hInj : Property1 Σ.
Hypothesis terms : forall Γ A s r t u,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Theorem template_compare_step_eta_accepts {Γ T t u na sa sb A B s parent_sort}
 (atT : typing Σ Γ t T)
 (sorted : typing Σ Γ (tProd na sa sb A B) (tSort s))
 (left : typing Σ Γ t (tProd na sa sb A B))
 (right : typing Σ Γ u (tProd na sa sb A B))
 (exposed : head (trans_local Γ) (trans T) = Some (trans (tProd na sa sb A B)))
 (relevance : Sort.is_sprop parent_sort = Sort.is_sprop s)
 (computed : template_compare_step declarations universes head compare neutral
   (trans_local Γ) (trans T) parent_sort (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
 unfold template_compare_step in computed. rw exposed in computed.
 change (compare (trans_local (Γ ,, vass na sa A)) (trans B) parent_sort
     (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0])
     (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0]) = Some true) in computed.
 rw -(template_trans_eta na sa sb A B t) -(template_trans_eta na sa sb A B u) in computed.
 pose proof (codom := (inversion_tProd (wfΣ := wfΣ) sorted).2).
 destruct (eta_expansion_typing (sq wfΣ) (sq sorted) (sq left)) as [left_body].
 destruct (eta_expansion_typing (sq wfΣ) (sq sorted) (sq right)) as [right_body].
 pose proof (bodies := terms _ _ _ _ _ _ codom
   (eq_trans relevance (template_product_relevance wfΣ hInj sorted)) left_body right_body computed).
 destruct (eta_fun_conversion (sq wfΣ) (sq sorted) (sq left) (sq right) bodies) as [converted].
 exact (sq (conv_retarget (wfΣ := wfΣ) converted atT)).
Qed.
End FunctionEtaAcceptance.

End TemplateConversionWorkerPositive.


Module TemplateConversionTermPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateElaborationCompleteness.
Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionBinders
  TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness
  TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWorkerPositive
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive
  TemplateConversionAgreements.TemplateConversionRecordTelescope
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionRecordTelescope.
Definition template_compare_observations declarations universes compare neutral Γ A t u : option bool :=
 let '(h,args) := AstUtils.decompose_app A in
 match h with
 | Ast.tInd ind inst =>
   match template_inductive declarations ind with
   | Some (md,id) => if template_eta_record id then
       match nth_error id.(Ast.Env.ind_ctors) 0 with
       | Some cd =>
         template_compare_telescope (compare Γ) [] (template_constructor_telescope ind inst md cd)
           (args ++ template_record_projections ind md.(Ast.Env.ind_npars) id.(Ast.Env.ind_projs) t)
           (args ++ template_record_projections ind md.(Ast.Env.ind_npars) id.(Ast.Env.ind_projs) u)
       | None => None
       end
     else template_compare_ready_heads universes compare neutral Γ t u
   | None => None end
 | Ast.tSort _ | Ast.tRel _ | Ast.tConst _ _ | Ast.tApp _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _
 | Ast.tFix _ _ =>
   template_compare_ready_heads universes compare neutral Γ t u
 | _ => None
 end.
Lemma template_compare_step_observations declarations universes head compare neutral
 Γ A s t u C t' u'
 (not_product : match C with Ast.tProd _ _ _ => False | _ => True end)
 (type_head : head Γ A = Some C) (left_head : head Γ t = Some t') (right_head : head Γ u = Some u') :
 template_compare_step declarations universes head compare neutral Γ A s t u =
 template_compare_observations declarations universes compare neutral Γ C t' u'.
Proof.
 unfold template_compare_step. rw type_head.
 destruct C; try contradiction; rw left_head right_head; reflexivity.
Qed.

Section ObservationsAcceptance.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Variable neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis terms : forall Γ A s r t u,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis neutrals : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 neutral (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Theorem template_compare_observations_accepts {Γ C s t u}
 (sorted : typing Σ Γ C (tSort s)) (left : typing Σ Γ t C) (right : typing Σ Γ u C)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (computed : template_compare_observations declarations (template_universes Σ)
   compare neutral (trans_local Γ) (trans C) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u C ∥.
Proof.
 unfold template_compare_observations in computed.
 destruct (AstUtils.decompose_app (trans C)) as [h args] eqn:decomposed.
 destruct h; try discriminate computed;
   try solve [exact (template_compare_ready_heads_accepts wfΣ hInj hNorm _ _ types neutrals
     left right left_ready right_ready computed)].
 destruct (template_trans_inductive_inv wfΣ hInj sorted decomposed) as [source_args [shape erased]].
 subst C.
 destruct (inversion_tInd sorted) as [md [id [context [declared [instance walk]]]]].
 destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared)
   as [[rawmd [rawid [[block body] lookup]]]|pending];
   [|rw (StagedAgree.pending_inductive_none pending) in computed; discriminate computed].
 rw lookup in computed.
 destruct (template_eta_record rawid) eqn:raw_record.
 - pose proof (record := eq_trans (eq_sym (template_translated_eta_record _ _ _ _ _ _ body)) raw_record).
   destruct (eta_record_inv record) as [cd [constructors [indices rest]]].
   assert (constructor : declared_constructor Σ (ind, 0) md id cd).
   { split; [exact declared|now rw constructors]. }
   rw (template_translated_inductive_constructors _ _ _ _ _ _ body) constructors in computed.
   cbn [map nth_error] in computed.
   rw -erased in computed.
   exact (template_record_walk_sound wfΣ compare constructor record left right block body terms computed).
 - exact (template_compare_ready_heads_accepts wfΣ hInj hNorm _ _ types neutrals
     left right left_ready right_ready computed).
Qed.
Variable head : Ast.Env.context -> Ast.term -> option Ast.term.
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis head_ready : forall Γ t raw, head Γ t = Some raw -> template_head_ready raw.
Theorem template_compare_step_nonproduct_accepts {Γ A C s t u parent_sort}
 (sorted : typing Σ Γ C (tSort s))
 (type_conversion : cumulSpec0 typing Σ Γ Conv A C (tSort s))
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (not_product : match trans C with Ast.tProd _ _ _ => False | _ => True end)
 (type_head : head (trans_local Γ) (trans A) = Some (trans C))
 (computed : template_compare_step declarations (template_universes Σ) head compare neutral
   (trans_local Γ) (trans A) parent_sort (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (head (trans_local Γ) (trans t)) as [rawt|] eqn:readt.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans C); try contradiction; rw readt in computed; discriminate. }
 destruct (head (trans_local Γ) (trans u)) as [rawu|] eqn:readu.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans C); try contradiction; rw readt readu in computed; discriminate. }
 rw (template_compare_step_observations _ _ _ _ _ _ _ _ _ _ _ _ _
   not_product type_head readt readu) in computed.
 destruct (heads _ _ _ _ left readt) as [[t' [erasedt convertedt]]].
 destruct (heads _ _ _ _ right readu) as [[u' [erasedu convertedu]]].
 pose proof (typedt := (cumul_typing wfΣ _ Conv _ _ _ convertedt).2).
 pose proof (typedu := (cumul_typing wfΣ _ Conv _ _ _ convertedu).2).
 assert (left_at_C : typing Σ Γ t' C) by (eapply type_Cumul; eassumption).
 assert (right_at_C : typing Σ Γ u' C) by (eapply type_Cumul; eassumption).
 pose proof (readyt := head_ready _ _ _ readt). rw -erasedt in readyt.
 pose proof (readyu := head_ready _ _ _ readu). rw -erasedu in readyu.
 rw -erasedt -erasedu in computed.
 destruct (template_compare_observations_accepts sorted left_at_C right_at_C readyt readyu computed) as [compared].
 apply sq. eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|exact convertedt|].
 eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)| |].
 - exact (conv_retarget (wfΣ := wfΣ) compared typedt).
 - eapply conv_retarget; [apply cumul_Sym; exact convertedu|exact typedu].
Qed.
Theorem template_compare_step_terms_accepts {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : template_compare_step declarations (template_universes Σ) head compare neutral
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (head (trans_local Γ) (trans A)) as [rawC|] eqn:readA.
 2:{ unfold template_compare_step in computed. rw readA in computed. discriminate. }
 destruct (heads _ _ _ _ sorted readA) as [[C [erasedC convertedA]]].
 pose proof (typedC := (cumul_typing wfΣ _ Conv _ _ _ convertedA).2).
 rw -erasedC in readA.
 destruct (trans C) eqn:shape;
   try solve [eapply template_compare_step_nonproduct_accepts;
     [exact typedC|exact convertedA|exact left|exact right|rw shape; exact I|now rw shape|exact computed]].
 destruct (template_trans_product_inv _ _ _ _ shape) as [sa [sb [D [E [[source erasedD] erasedE]]]]].
 subst C.
 assert (left_at_product : typing Σ Γ t (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 assert (right_at_product : typing Σ Γ u (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 eapply (template_compare_step_eta_accepts wfΣ declarations (template_universes Σ)
   head compare neutral hInj terms left typedC left_at_product right_at_product);
   [|reflexivity|exact computed].
 rw shape. exact readA.
Qed.
End ObservationsAcceptance.

End TemplateConversionTermPositive.


Module TemplateConversionPositiveHeadAgreement.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionPositiveHeadAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICEquality
  PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst
  PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateElaborationCompleteness PCUICConversionCongruence.
Import TemplateConversionAgreements.TemplateConversionArgumentTypes
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionArgumentTypes
  TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness.
Import TemplateConversionAgreements.TemplateConversionGlobalPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionGlobalPositive.
Import PCUICSubstCongr.
Import TemplateConversionAgreements.TemplateConversionHeadAgreement
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionHeadAgreement
  PCUICSafeConversionView PCUICSafeConversionHeadComparison PCUICConstructorComparison.
Import PCUICNormalComparisonInduction PCUICComputationalNormalCertification
  PCUICConstructorObserver.
Module C := TypingCertificates.

Section PositiveHeads.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).
Lemma template_positive_not_lambda {Γ t A s}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
 (positive : declarative_positive_type Σ Γ A) : isLambda t = false.
Proof.
 destruct t; try reflexivity. exfalso.
 pose proof (principal := template_source_head_typing wfΣ typed (head_Lambda Σ Γ na sA sB t1 t2 t3)).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) principal) as [sp sorted_product].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ principal typed sorted_product).
 destruct (positive_type_head (sq wfΣ) (sq positive)) as [[normalA] [not_product not_record]].
 destruct (property1_product_left hInj Γ Conv na sA sB t1 t2 A sp s sp
   (C.dn_whnf_prod Σ Γ na sA sB t1 t2) normalA sorted_product sorted types)
   as [na' [sa' [sb' [X [Y [shape rest]]]]]]. subst A. contradiction.
Qed.
Lemma template_whnf_high_tag_opaque {Γ t A s}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
 (positive : declarative_positive_type Σ Γ A)
 (normal : C.whnf Σ Γ t) (tag : 5 <= source_head_tag t) :
 ∥ declarative_opaque_head Σ Γ t ∥.
Proof.
 pose proof (not_lambda := template_positive_not_lambda typed sorted positive).
 depelim normal; cbn [source_head_tag] in tag; try lia; try discriminate not_lambda.
 all: sq.
 all: first [now apply doh_neutral|apply doh_prim|apply doh_cofix
   |change (declarative_opaque_head Σ Γ (mkApps (tCoFix mfix idx) [])); apply doh_cofix].
Qed.
Lemma template_positive_opaque_agreement {Γ t u A s}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s))
 (nonproof : Sort.is_sprop s = false) (positive : declarative_positive_type Σ Γ A)
 (normal_left : C.whnf Σ Γ t) (normal_right : C.whnf Σ Γ u)
 (opaque : declarative_opaque_head Σ Γ t)
 (converted : cumulSpec0 typing Σ Γ Conv t u A) :
 ∥ template_declarative_head_agree Σ Γ t u ∥.
Proof.
 pose proof (tags := positive_head_tags_agree (sq wfΣ) (sq hInj) (sq (lazy_heads _)) (sq hNorm) (sq hComparison)
   Γ t u A s (sq left) (sq right) (sq sorted) nonproof (sq positive)
   (sq normal_left) (sq normal_right) (sq converted)).
 assert (high : 5 <= source_head_tag t).
 { destruct opaque.
   - rw (neutral_source_head_tag _ _ w). lia.
   - rw cofix_source_head_tag. lia.
   - cbn [source_head_tag]. lia. }
 rw tags in high.
 destruct (template_whnf_high_tag_opaque right sorted positive normal_right high) as [opaque_right].
 sq. apply tdha_neutral.
 exact (comparison_neutral_injectivity hComparison Γ t u A positive opaque opaque_right converted).
Qed.
Lemma template_positive_constructor_type {Γ ind k inst args A s md id cd}
 (declared : declared_constructor Σ (ind,k) md id cd)
 (typed : typing Σ Γ (tConstruct ind k inst args) A) (sorted : typing Σ Γ A (tSort s))
 (normalA : C.whnf Σ Γ A) : ∥ ∑ u params, A = tInd ind u params ∥.
Proof.
 destruct (constructor_at_parameterized_family (wfΣ := wfΣ) declared typed)
   as [instance [count principal]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) principal) as [sp sorted_family].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ principal typed sorted_family).
 destruct (property1_ind_left hInj Γ Conv ind inst _ A sp s sp
   (C.dn_whnf_ind Σ Γ _ _ _) normalA sorted_family sorted types)
   as [u [params [md' [id' [shape rest]]]]]. sq. exists u, params. exact shape.
Qed.
Lemma template_positive_constructor_agreement {Γ ind k inst args u A s md id cd}
 (declared : declared_constructor Σ (ind,k) md id cd)
 (left : typing Σ Γ (tConstruct ind k inst args) A) (right : typing Σ Γ u A)
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (positive : declarative_positive_type Σ Γ A) (normal_right : C.whnf Σ Γ u)
 (converted : cumulSpec0 typing Σ Γ Conv (tConstruct ind k inst args) u A) :
 ∥ template_declarative_head_agree Σ Γ (tConstruct ind k inst args) u ∥.
Proof.
 destruct (positive_type_head (sq wfΣ) (sq positive)) as [[normalA] [not_product not_record]].
 destruct (template_positive_constructor_type declared left sorted normalA) as [[target_inst [params shape]]]. subst A.
 assert (nonrecord : eta_record id = false) by (exact (not_record _ _ _ _ _ eq_refl (proj1 declared))).
 pose proof (tags := positive_head_tags_agree (sq wfΣ) (sq hInj) (sq (lazy_heads _)) (sq hNorm) (sq hComparison)
   Γ _ u _ s (sq left) (sq right) (sq sorted) nonproof (sq positive)
   (sq (C.dn_whnf_construct Σ Γ _ _ _ _)) (sq normal_right) (sq converted)).
 change (4 = source_head_tag u) in tags. symmetry in tags.
 destruct (source_constructor_tag_shape u tags) as [other_ind [other_k [other_inst [other_args shape]]]]. subst u.
 destruct (typed_constructor_family (sq wfΣ) (sq hInj) _ _ _ _ _ _ _ _ (sq right))
   as [family [md' [id' [cd' other_declared]]]]. subst other_ind.
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 declared))
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 other_declared))) as [same_md same_id].
 subst md' id'.
 assert (same_index : other_k = k).
 { destruct (Nat.eq_dec other_k k) as [same|different]; [exact same|]. exfalso.
   exact (distinct_constructors_refuted (sq wfΣ) (sq hInj) (sq (lazy_heads _)) (sq hNorm) (sq hComparison)
     eq_refl eq_refl declared other_declared nonrecord ltac:(congruence) nonproof
     (sq left) (sq right) (sq sorted) (sq converted)). }
 subst other_k.
 pose proof (left_instance := constructor_instance_at_family (sq wfΣ) (sq hInj) _ _ _ _ _ _ _ left).
 pose proof (right_instance := constructor_instance_at_family (sq wfΣ) (sq hInj) _ _ _ _ _ _ _ right).
 apply normal_instance_eqb_spec in left_instance. apply normal_instance_eqb_spec in right_instance.
 assert (instances : cmp_universe_instance (compare_universe Σ Conv) inst other_inst).
 { etransitivity; [exact left_instance|now symmetry]. }
 destruct (construct_arguments_conversion_inverse (sq wfΣ) (sq hInj) (sq (lazy_heads _)) (sq hNorm) (sq hComparison)
   eq_refl eq_refl declared nonrecord nonproof (sq left) (sq right) (sq sorted) (sq converted)) as [arguments].
 sq. apply tdha_constructor; [exact instances|].
 eapply All2_impl; [exact (cumul_ctx_inst_All2 arguments)|]. intros a b [T [compared typed]]. now exists T.
Qed.
Lemma template_nonproduct_type_shape {Γ A s}
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (normal : C.whnf Σ Γ A)
 (not_product : match trans A with Ast.tProd _ _ _ => False | _ => True end) :
 ∥ declarative_positive_type Σ Γ A ∥ \/
 ∥ ∑ ind inst params md id cd, (A = tInd ind inst params) *
     (declared_constructor Σ (ind,0) md id cd * (eta_record id = true)) ∥.
Proof.
 destruct (typed_type_head_certificate (sq wfΣ) (sq hInj) (sq (lazy_heads _)) (sq hNorm) (sq hComparison)
   Γ A s (sq sorted) (sq normal)) as [[n certificate]].
 unfold C.deep_type_whnf in certificate. depelim certificate.
 - left. sq. apply dpt_sort.
 - contradiction not_product.
 - destruct (eta_record idecl) eqn:record.
   + destruct (eta_record_inv record) as [cd [constructors rest]].
     right. sq. exists i, u, args, mdecl, idecl, cd. split; [reflexivity|].
     split; [split; [exact d|now rw constructors]|exact record].
   + left. sq. eapply dpt_ind; [exact d|exact record|].
     apply normal_sort_eqb_spec in e.
     pose proof (same := PCUICNormalComplete.compare_sort_is_prop Conv _ _ e).
     assert (relevant : Sort.is_sprop (subst_instance_sort u idecl.(ind_sort)) = false).
     { change (Sort.is_sprop s = Sort.is_sprop (subst_instance_sort u idecl.(ind_sort))) in same.
       congruence. }
     change (isSortRel (subst_instance_sort u idecl.(ind_sort)) Relevant).
     destruct (subst_instance_sort u idecl.(ind_sort)); try discriminate relevant; reflexivity.
 - left. sq. eapply dpt_neutral; [exact certificate1|exact sorted|].
   destruct s; try discriminate nonproof; reflexivity.
Qed.
End PositiveHeads.

End TemplateConversionPositiveHeadAgreement.


Module TemplateConversionWorkerAgreement.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWorkerAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateElaborationCompleteness.
Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionBinders
  TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness
  TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWorkerPositive
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive
  TemplateConversionAgreements.TemplateConversionGlobalAgreement
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionGlobalAgreement.

Section ReadyHeadAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Variables (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis complete_types : forall Γ A B s answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) -> cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some answer -> answer = true.
Lemma template_compare_ready_products_agree {Γ na nb sa sb sc sd A B C D T U answer}
 (left : typing Σ Γ (tProd na sa sb A B) T)
 (right : typing Σ Γ (tProd nb sc sd C D) U)
 (converted : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) (tProd nb sc sd C D) T)
 (computed : template_compare_ready_heads (template_universes Σ) compare neutral
   (trans_local Γ) (trans (tProd na sa sb A B)) (trans (tProd nb sc sd C D)) = Some answer) : answer = true.
Proof.
 destruct ((proj1 (template_products_conversion_iff wfΣ hInj hNorm left right)) (sq converted))
   as [names [[domains] [codomains]]].
 change ((if eqb na.(binder_relevance) nb.(binder_relevance) then
   template_and (template_compare_types compare (trans_local Γ) (trans A) (trans C))
     (fun _ => template_compare_types compare (trans_local (Γ ,, vass na sa A)) (trans B) (trans D))
   else Some false) = Some answer) in computed.
 unfold eq_binder_annot in names. rw names ReflectEq.eqb_refl in computed.
 destruct (template_compare_types compare (trans_local Γ) (trans A) (trans C))
   as [accepted|] eqn:checked_domain; [|discriminate].
 pose proof (yes := complete_types _ _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ domains).1
   (cumul_typing wfΣ _ Conv _ _ _ domains).2 domains checked_domain). subst accepted.
 change (template_compare_types compare (trans_local (Γ ,, vass na sa A)) (trans B) (trans D) = Some answer)
   in computed.
 exact (complete_types _ _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ codomains).1
   (cumul_typing wfΣ _ Conv _ _ _ codomains).2 codomains computed).
Qed.
Lemma template_compare_ready_sorts_agree {Γ sa sb T U answer}
 (left : typing Σ Γ (tSort sa) T) (right : typing Σ Γ (tSort sb) U)
 (converted : cumulSpec0 typing Σ Γ Conv (tSort sa) (tSort sb) T)
 (computed : (template_universes Σ).(template_sort_compare) sa sb = Some answer) : answer = true.
Proof.
 pose proof (canonical := type_Sort Σ Γ sa (typing_wf_local left) (conv_boundary_Sort_wf left)).
 pose proof (other := type_Sort Σ Γ sb (typing_wf_local right) (conv_boundary_Sort_wf right)).
 pose proof (at_sort := conv_retarget (wfΣ := wfΣ) converted canonical).
 pose proof (equal := property1_sort hInj Γ Conv sa sb (Sort.super sa) (Sort.super sb) (Sort.super sa)
   (TypingCertificates.dn_whnf_sort Σ Γ sa) (TypingCertificates.dn_whnf_sort Σ Γ sb) canonical other at_sort).
 change (Some (normal_sort_eqb Σ sa sb) = Some answer) in computed.
 assert (accepted : normal_sort_eqb Σ sa sb = true) by (now apply normal_sort_eqb_spec).
 rw accepted in computed. now injection computed.
Qed.
End ReadyHeadAgreement.

Import TemplateConversionAgreements.TemplateConversionHeadAgreement
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionHeadAgreement
  PCUICCertifiedNormalComputation PCUICCertifiedHeadComputation.
Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction.
Lemma template_compare_ready_inductives universes compare neutral Γ ind ind' inst inst' args other :
 template_compare_ready_heads universes compare neutral Γ
   (trans (tInd ind inst args)) (trans (tInd ind' inst' other)) =
 neutral Γ (trans (tInd ind inst args)) (trans (tInd ind' inst' other)).
Proof. destruct args, other; reflexivity. Qed.
Lemma template_compare_ready_opaque universes compare neutral {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} Γ t u
 (opaque : TypingCertificates.whne Σ Γ t) :
 template_compare_ready_heads universes compare neutral (trans_local Γ) (trans t) (trans u) =
 neutral (trans_local Γ) (trans t) (trans u).
Proof.
 destruct (trans t) eqn:erasedt; destruct (trans u); try reflexivity.
 - apply template_trans_sort_inv in erasedt. subst t. depelim opaque.
   all: try head_absurd.
 - destruct (template_trans_product_inv _ _ _ _ erasedt) as [sa [sb [A [B [[shape erasedA] erasedB]]]]].
   subst t. depelim opaque. all: try head_absurd.
Qed.

Section TypeHeadAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).
Variables (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis complete_types : forall Γ A B s answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) -> cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some answer -> answer = true.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 neutral (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.
Theorem template_compare_ready_types_agree {Γ t u sa sb answer}
 (left : typing Σ Γ t (tSort sa)) (right : typing Σ Γ u (tSort sb))
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u (tSort sa))
 (computed : template_compare_ready_heads (template_universes Σ) compare neutral
   (trans_local Γ) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 pose proof (certified_left := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) normal_left _ left).
 pose proof (certified_right := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) normal_right _ right).
 pose proof (agreement := hInj Γ Conv t u sa sb sa certified_left certified_right left right converted).
 depelim agreement.
 - eapply template_compare_ready_sorts_agree; [exact wfΣ|exact hInj|exact left|exact right|exact converted|exact computed].
 - eapply template_compare_ready_products_agree;
     [exact wfΣ|exact hInj|exact hNorm|exact complete_types|exact left|exact right|exact converted|exact computed].
 - rw template_compare_ready_inductives in computed.
   eapply neutral_complete; [exact left|exact right|exact ready_left|exact ready_right| |exact computed].
   apply tdha_ind; [exact c1|exact (cumul_ctx_inst_All2 c2)].
 - rw (template_compare_ready_opaque _ _ _ _ _ _ w) in computed.
   eapply neutral_complete; [exact left|exact right|exact ready_left|exact ready_right| |exact computed].
   apply tdha_neutral. exact (declarative_neutral_injectivity (lazy_heads _)
     Γ A B (tSort sa) (dpt_sort Σ Γ sa) w w0 converted).
Qed.
End TypeHeadAgreement.

End TemplateConversionWorkerAgreement.


Module TemplateConversionPositiveAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateElaborationCompleteness.
Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionBinders
  TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness
  TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWorkerPositive
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive
  TemplateConversionAgreements.TemplateConversionGlobalAgreement
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionGlobalAgreement.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWorkerAgreement
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWorkerAgreement
  TemplateConversionAgreements.TemplateConversionHeadAgreement
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionHeadAgreement
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionPositiveHeadAgreement
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionPositiveHeadAgreement
  PCUICSafeConversionView PCUICCertifiedNormalComputation.
Import PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
Module C := TypingCertificates.
Lemma template_compare_ready_opaque_head universes compare neutral {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} Γ t u (opaque : declarative_opaque_head Σ Γ t) :
 template_compare_ready_heads universes compare neutral (trans_local Γ) (trans t) (trans u) =
 neutral (trans_local Γ) (trans t) (trans u).
Proof.
 destruct opaque.
 - exact (template_compare_ready_opaque _ _ _ _ _ _ w).
 - rw trans_mkApps. destruct args; reflexivity.
 - destruct p as [? []]; reflexivity.
Qed.
Lemma template_compare_ready_constructor universes compare neutral Γ ind k inst args u :
 template_compare_ready_heads universes compare neutral Γ (trans (tConstruct ind k inst args)) u =
 neutral Γ (trans (tConstruct ind k inst args)) u.
Proof. destruct args; reflexivity. Qed.

Section PositiveAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).
Variables (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis complete_types : forall Γ A B s answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) -> cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some answer -> answer = true.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 neutral (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.
Lemma template_compare_ready_left_type_agrees {Γ t u A s answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u A) (source_type : typing Σ Γ t (tSort s))
 (computed : template_compare_ready_heads (template_universes Σ) compare neutral
   (trans_local Γ) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 pose proof (at_sort := conv_retarget (wfΣ := wfΣ) converted source_type).
 exact (template_compare_ready_types_agree wfΣ hInj hNorm _ _ complete_types neutral_complete
   source_type (cumul_typing wfΣ _ Conv _ _ _ at_sort).2 normal_left normal_right ready_left ready_right at_sort computed).
Qed.
Theorem template_compare_ready_positive_agrees {Γ t u A s answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s))
 (nonproof : Sort.is_sprop s = false) (positive : declarative_positive_type Σ Γ A)
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_ready_heads (template_universes Σ) compare neutral
   (trans_local Γ) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 pose proof (certified_left := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) normal_left _ left).
 pose proof (certified_right := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) normal_right _ right).
 pose proof (not_lambda := template_positive_not_lambda wfΣ hInj left sorted positive).
 assert (opaque_case : declarative_opaque_head Σ Γ t -> answer = true).
 { intro opaque.
   destruct (template_positive_opaque_agreement wfΣ hInj hNorm hComparison left right sorted nonproof positive
     certified_left certified_right opaque converted) as [agreement].
   rw (template_compare_ready_opaque_head _ _ _ _ _ _ opaque) in computed.
   exact (neutral_complete _ _ _ _ _ _ left right ready_left ready_right agreement computed). }
 depelim certified_left.
 - apply opaque_case. now apply doh_neutral.
 - eapply (template_compare_ready_left_type_agrees left right normal_left normal_right ready_left ready_right converted);
     [|exact computed].
   exact (type_Sort Σ Γ s0 (typing_wf_local left) (conv_boundary_Sort_wf left)).
 - eapply (template_compare_ready_left_type_agrees left right normal_left normal_right ready_left ready_right converted);
     [|exact computed].
   eapply template_source_head_typing; [exact wfΣ|exact left|constructor].
 - discriminate not_lambda.
 - destruct (inversion_tInd left) as [md [id [context [declared rest]]]].
   eapply (template_compare_ready_left_type_agrees left right normal_left normal_right ready_left ready_right converted);
     [|exact computed].
   exact (template_source_head_typing wfΣ left (head_Ind Σ Γ i u0 args md id declared)).
 - destruct (inversion_tConstruct left) as [md [id [cd [context [declared rest]]]]].
   destruct (template_positive_constructor_agreement wfΣ hInj hNorm hComparison declared left right sorted
     nonproof positive certified_right converted) as [agreement].
   rw template_compare_ready_constructor in computed.
   exact (neutral_complete _ _ _ _ _ _ left right ready_left ready_right agreement computed).
 - apply opaque_case. first [apply doh_prim|apply doh_cofix
     |change (declarative_opaque_head Σ Γ (mkApps (tCoFix mfix idx) [])); apply doh_cofix].
 - apply opaque_case. first [apply doh_prim|apply doh_cofix
     |change (declarative_opaque_head Σ Γ (mkApps (tCoFix mfix idx) [])); apply doh_cofix].
 - apply opaque_case. first [apply doh_prim|apply doh_cofix
     |change (declarative_opaque_head Σ Γ (mkApps (tCoFix mfix idx) [])); apply doh_cofix].
Qed.
End PositiveAgreement.

End TemplateConversionPositiveAgreement.


Module TemplateConversionWhnfSimulation.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfSimulation.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateElaborationCompleteness.
Import PCUICDeepNormal.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionOpaqueHeads.
Definition template_whnf_origin {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ t A raw : Type :=
 ∑ u, (trans u = raw) * (cumulSpec0 typing Σ Γ Conv t u A * PCUICDeepNormal.whnf Σ Γ u).

Section WhnfHeadSteps.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
 (universes : template_universe_comparison) (n : nat).
Hypothesis heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false ->
 template_whnf declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Lemma template_whnf_origin_self {Γ t A raw}
 (typed : typing Σ Γ t A) (normal : PCUICDeepNormal.whnf Σ Γ t) (erased : trans t = raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof. sq. exists t. exact (erased, (cumul_Refl typing Σ Γ Conv t A typed, normal)). Qed.
End WhnfHeadSteps.

End TemplateConversionWhnfSimulation.


Module TemplateConversionTermAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateElaborationCompleteness.
Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionBinders
  TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness
  TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWorkerPositive
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive
  TemplateConversionAgreements.TemplateConversionRecordTelescope
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionRecordTelescope.
Import MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionTermPositive
  TemplateConversionAgreements.TemplateConversionHeadAgreement
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionHeadAgreement
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionPositiveAgreement
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionPositiveHeadAgreement
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionPositiveHeadAgreement
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfSimulation
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWhnfSimulation
  PCUICCertifiedNormalComputation PCUICSafeConversionView.
Import PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
Module C := TypingCertificates.

Section TermAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Variables (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis complete : forall Γ A s r t u answer,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true.
Hypothesis complete_types : forall Γ A B s answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) -> cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some answer -> answer = true.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 neutral (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.
Theorem template_compare_observations_agree {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (normalA : C.whnf Σ Γ A)
 (not_product : match trans A with Ast.tProd _ _ _ => False | _ => True end)
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_observations declarations (template_universes Σ)
   compare neutral (trans_local Γ) (trans A) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (template_nonproduct_type_shape wfΣ hInj hNorm hComparison sorted nonproof normalA not_product)
   as [[positive]|[[ind [inst [params [md [id [cd [shape [declared record]]]]]]]]]].
 - unfold template_compare_observations in computed.
   destruct (AstUtils.decompose_app (trans A)) as [h args] eqn:decomposed.
   destruct h; try discriminate computed;
     try solve [exact (template_compare_ready_positive_agrees wfΣ hInj hNorm hComparison _ _
       complete_types neutral_complete left right sorted nonproof positive normal_left normal_right
       ready_left ready_right converted computed)].
   destruct (template_trans_inductive_inv wfΣ hInj sorted decomposed) as [source_args [shape erased]]. subst A.
   destruct (inversion_tInd sorted) as [md [id [context [declared rest]]]] .
   destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared)
     as [[rawmd [rawid [[block body] lookup]]]|pending];
     [|rw (StagedAgree.pending_inductive_none pending) in computed; discriminate computed].
   pose proof (positive_head := positive_type_head (sq wfΣ) (sq positive)).
   pose proof (nonrecord := (proj2 (proj2 positive_head)) _ _ _ _ _ eq_refl declared).
   rw lookup (template_translated_eta_record _ _ _ _ _ _ body) nonrecord in computed.
   exact (template_compare_ready_positive_agrees wfΣ hInj hNorm hComparison _ _ complete_types neutral_complete
     left right sorted nonproof positive normal_left normal_right ready_left ready_right converted computed).
 - subst A.
   destruct (StagedAgree.agree_constructor_inductive wfΣ translated declared)
     as [rawmd [rawid [[block body] lookup]]].
   unfold template_compare_observations in computed.
   change (trans (tInd ind inst params)) with (Ast.mkApps (Ast.tInd ind inst) (map trans params)) in computed.
   rw (AstUtils.decompose_app_mkApps (Ast.tInd ind inst) _ eq_refl) lookup
     (template_translated_eta_record _ _ _ _ _ _ body) record
     (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 declared) in computed.
   exact (template_record_walk_complete wfΣ compare declared record left right block body answer
     complete converted computed).
Qed.
Variable head : Ast.Env.context -> Ast.term -> option Ast.term.
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Hypothesis head_ready : forall Γ t raw, head Γ t = Some raw -> template_head_ready raw.
Theorem template_compare_step_nonproduct_agrees {Γ A H s t u answer}
 (sortedA : typing Σ Γ A (tSort s)) (sortedH : typing Σ Γ H (tSort s))
 (nonproof : Sort.is_sprop s = false) (normalH : C.whnf Σ Γ H)
 (type_conversion : cumulSpec0 typing Σ Γ Conv A H (tSort s))
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (not_product : match trans H with Ast.tProd _ _ _ => False | _ => True end)
 (type_head : head (trans_local Γ) (trans A) = Some (trans H))
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_step declarations (template_universes Σ) head compare neutral
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (head (trans_local Γ) (trans t)) as [rawt|] eqn:readt.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans H); try contradiction; rw readt in computed; discriminate. }
 destruct (head (trans_local Γ) (trans u)) as [rawu|] eqn:readu.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans H); try contradiction; rw readt readu in computed; discriminate. }
 rw (template_compare_step_observations _ _ _ _ _ _ _ _ _ _ _ _ _
   not_product type_head readt readu) in computed.
 destruct (strong_heads _ _ _ _ _ left sortedA nonproof readt) as [[t' [erasedt [convertedt normalt]]]].
 destruct (strong_heads _ _ _ _ _ right sortedA nonproof readu) as [[u' [erasedu [convertedu normalu]]]].
 pose proof (typedt := (cumul_typing wfΣ _ Conv _ _ _ convertedt).2).
 pose proof (typedu := (cumul_typing wfΣ _ Conv _ _ _ convertedu).2).
 assert (left_at_H : typing Σ Γ t' H) by (eapply type_Cumul; eassumption).
 assert (right_at_H : typing Σ Γ u' H) by (eapply type_Cumul; eassumption).
 assert (between : cumulSpec0 typing Σ Γ Conv t' u' A).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|now apply cumul_Sym|].
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|exact converted|exact convertedu]. }
 pose proof (readyt := head_ready _ _ _ readt). rw -erasedt in readyt.
 pose proof (readyu := head_ready _ _ _ readu). rw -erasedu in readyu.
 rw -erasedt -erasedu in computed.
 exact (template_compare_observations_agree sortedH nonproof normalH not_product left_at_H right_at_H
   normalt normalu readyt readyu (conv_retarget (wfΣ := wfΣ) between left_at_H) computed).
Qed.
Theorem template_compare_step_eta_agrees {Γ A t u na sa sb D E sp parent_sort answer}
 (left : typing Σ Γ t A)
 (product : typing Σ Γ (tProd na sa sb D E) (tSort sp))
 (left_at_product : typing Σ Γ t (tProd na sa sb D E))
 (right_at_product : typing Σ Γ u (tProd na sa sb D E))
 (type_head : head (trans_local Γ) (trans A) = Some (trans (tProd na sa sb D E)))
 (relevance : Sort.is_sprop parent_sort = Sort.is_sprop sp)
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_step declarations (template_universes Σ) head compare neutral
   (trans_local Γ) (trans A) parent_sort (trans t) (trans u) = Some answer) : answer = true.
Proof.
 unfold template_compare_step in computed. rw type_head in computed.
 change (compare (trans_local (Γ ,, vass na sa D)) (trans E) parent_sort
     (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0])
     (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0]) = Some answer) in computed.
 pose proof (codomain := inversion_Prod_codom product).
 destruct (eta_fun_conversion_inverse (sq wfΣ) (sq product) (sq left_at_product) (sq right_at_product)
   (sq (conv_retarget (wfΣ := wfΣ) converted left_at_product))) as [body_conversion].
 rw -(template_trans_eta na sa sb D E t) -(template_trans_eta na sa sb D E u) in computed.
 exact (complete _ _ _ _ _ _ _ codomain (eq_trans relevance (template_product_relevance wfΣ hInj product))
   (cumul_typing wfΣ _ Conv _ _ _ body_conversion).1
   (cumul_typing wfΣ _ Conv _ _ _ body_conversion).2 body_conversion computed).
Qed.
Theorem template_compare_step_terms_agree {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_step declarations (template_universes Σ) head compare neutral
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (head (trans_local Γ) (trans A)) as [rawH|] eqn:readA.
 2:{ unfold template_compare_step in computed. rw readA in computed. discriminate. }
 assert (sort_sort : typing Σ Γ (tSort s) (tSort (Sort.super s)))
   by (eapply type_Sort; [exact (typing_wf_local sorted)|exact (typing_wf_sort wfΣ sorted)]).
 assert (super_relevant : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
 destruct (strong_heads _ _ _ _ _ sorted sort_sort super_relevant readA)
   as [[H [erasedH [convertedA normalH]]]].
 pose proof (typedH := (cumul_typing wfΣ _ Conv _ _ _ convertedA).2).
 pose proof (certifiedH := ComputationalCertification.computational_derivation_certification wfΣ hInj (lazy_heads _) normalH _ typedH).
 rw -erasedH in readA.
 destruct (trans H) eqn:shape;
   try solve [eapply (template_compare_step_nonproduct_agrees sorted typedH nonproof certifiedH convertedA left right);
     [rw shape; exact I|now rw shape|exact converted|exact computed]].
 destruct (template_trans_product_inv _ _ _ _ shape) as [sa [sb [D [E [[source erasedD] erasedE]]]]]. subst H.
 assert (left_at_product : typing Σ Γ t (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 assert (right_at_product : typing Σ Γ u (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 eapply (template_compare_step_eta_agrees left typedH left_at_product right_at_product);
   [now rw shape|reflexivity|exact converted|exact computed].
Qed.
End TermAgreement.

End TemplateConversionTermAgreement.


Module TemplateConversionWhnfCaseShape.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfCaseShape.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateElaborationCompleteness.
Import PCUICDeepNormal.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionOpaqueHeads.
Import TemplateConversionAgreements.TemplateConversionSingleton
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionSingleton
  PCUICCertifiedNormalComputation PCUICCertifiedTypeComputation.
Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction
  PCUICNormalComparisonEquivalence.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.
Import PCUICSafeConversionView PCUICCertifiedHeadComputation.

Section IrrelevantCaseShape.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ).
Theorem template_relevant_irrelevant_case_shape {Γ ci p c brs T source_sort md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (irrelevant : id.(ind_relevance) = Irrelevant) :
 (id.(ind_ctors) = [] /\ brs = []) \/ ∥ D.irrelevant_case_data Σ Γ ci p c brs ∥.
Proof.
 destruct (@C.deep_type_normalization_in cf _ Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction normal]].
 unfold C.whred in reduction. depelim reduction.
 - depelim normal; try head_absurd. depelim normal; try head_absurd.
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ d declared e irrelevant).
   + right. sq. exact (computational_case_data wfΣ _ _ _ _ _ d).
   + left. split; [|exact e1].
     destruct (declared_inductive_inj
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)) as [same_md same_id].
     now rw -same_id.
 - match goal with step : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => depelim step end.
   all: try head_absurd.
   all: try solve [exfalso; match goal with
     found : declared_inductive Σ ?ind ?md' ?id', relevant : ?id'.(ind_relevance) = Relevant |- _ =>
     exact (PCUICNormalComplete.relevance_absurd wfΣ found declared relevant irrelevant) end].
   all: try solve [right; sq; match goal with data : C.irrelevant_case_data _ _ _ _ _ _ |- _ =>
     exact (computational_case_data wfΣ _ _ _ _ _ data) end].
   all: exfalso; exact (PCUICNormalComplete.relevance_absurd wfΣ d declared e irrelevant).
Qed.
End IrrelevantCaseShape.

Import PCUICConversionCongruence.
End TemplateConversionWhnfCaseShape.


Module TemplateConversionWhnfApplication.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfApplication.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal
  PCUICComputationalNormalCertification.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionAgreements.TemplateConversionSingleton
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionSingleton
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateSyntaxEquality.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfSimulation
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWhnfSimulation
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfCaseShape
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWhnfCaseShape
  TemplateConversionAgreements.TemplateConversionCaseSimulation
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionCaseSimulation.
Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.
Import PCUICSafeConversionView PCUICCertifiedHeadComputation PCUICCertifiedTypeComputation
  PCUICCertifiedNormalComputation
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfCaseShape
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWhnfCaseShape.
Module C := TypingCertificates.

Section ApplicationRelevance.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).
Lemma template_relevant_application_head {Γ na sa sb A B f a T s}
 (typed : typing Σ Γ (tApp na sa sb A B f a) T)
 (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false) :
 ∑ sf, typing Σ Γ (tProd na sa sb A B) (tSort sf) * (Sort.is_sprop sf = false).
Proof.
 destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
 assert (cod_relevant : Sort.is_sprop sb = false).
 { destruct (Sort.is_sprop sb) eqn:proof; [|reflexivity].
   exfalso.
   pose proof (principal := template_source_head_typing wfΣ typed
      (head_App Σ Γ na sa sb A B f a)).
   eapply (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj typed principal).
   - exists s. split; [exact sorted|]. destruct s; try discriminate nonproof; reflexivity.
   - exists sb. split; [exact (substitution0 codomain argument)|].
     destruct sb; try discriminate proof; reflexivity. }
 exists (Sort.sort_of_product sa sb). split.
 - eapply type_Prod; eassumption.
 - destruct sa, sb; try discriminate cod_relevant; reflexivity.
Qed.
End ApplicationRelevance.

Import TemplateConversionSimulations.TemplateConversionApplication
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfSimulation
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWhnfSimulation
  PCUICFixArgumentRelevance.
End TemplateConversionWhnfApplication.


Module TemplateConversionWhnfCaseGuard.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfCaseGuard.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateElaborationCompleteness.
Import PCUICDeepNormal.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionOpaqueHeads.
Import TemplateConversionAgreements.TemplateConversionSingleton
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionSingleton
  PCUICCertifiedNormalComputation PCUICCertifiedTypeComputation.
Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction
  PCUICNormalComparisonEquivalence.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Section SingletonRejection.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ}
 (hComparison : DeclarativeComparisonInjectivity Σ).
Lemma template_singleton_data_fields_whne {Γ ci p c brs T}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = false) :
 ∥ D.whne Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose (certified := ComputationalCertification.certified_case_data d parts).
 pose proof (left := C.ic_left_typing certified).
 pose proof (right := C.ic_right_typing certified).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left) (typing_wf_sort wfΣ left)).
 destruct (@C.deep_type_normalization_in cf _ Σ hNorm _ _ _ _ left sorted) as [nS [nl normal_left]].
 destruct (@C.deep_type_normalization_in cf _ Σ hNorm _ _ _ _ right sorted) as [mS [nr normal_right]].
 pose (bridge := certified_type_computation wfΣ hNorm hInj (lazy_heads _) hComparison).
 sq. eapply D.dn_whne_case_irrel with (d := d) (nl := nl) (nr := nr).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_left) left).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_right) right).
 - unfold normal_case_guard. now rw fields.
Qed.
Theorem template_singleton_rejected_whne {Γ ci p c brs T L B}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
 (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
 (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B false) :
 ∥ D.whne Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (guard := template_singleton_guard_correct wfΣ d typed left right compared).
 assert (different : ∥ cumulSpec0 typing Σ (D.ic_context d) Conv
   (D.ic_left d) (D.ic_right d) (tSort p.(psort)) ∥ -> False).
 { intro converted. discriminate ((proj2 guard) converted). }
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose (certified := ComputationalCertification.certified_case_data d parts).
 pose proof (left_typed := C.ic_left_typing certified).
 pose proof (right_typed := C.ic_right_typing certified).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left_typed) (typing_wf_sort wfΣ left_typed)).
 destruct (@C.deep_type_normalization_in cf _ Σ hNorm _ _ _ _ left_typed sorted) as [nS [nl normal_left]].
 destruct (@C.deep_type_normalization_in cf _ Σ hNorm _ _ _ _ right_typed sorted) as [mS [nr normal_right]].
 assert (unequal : normal_form_eqb Σ nl nr = false).
 { destruct (normal_form_eqb Σ nl nr) eqn:equal; [|reflexivity].
   exfalso. apply different. sq. eapply deep_normal_comparison_sound; eassumption. }
 pose (bridge := certified_type_computation wfΣ hNorm hInj (lazy_heads _) hComparison).
 sq. eapply D.dn_whne_case_irrel with (d := d) (nl := nl) (nr := nr); [| |unfold normal_case_guard; now rw unequal Bool.andb_false_r].
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_left) left_typed).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_right) right_typed).
Qed.
Lemma template_rejected_type_comparison_verdict
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (complete : forall Γ A s t u answer,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true)
 {Γ L B source_sort read_sort}
 (left : typing Σ Γ L (tSort source_sort))
 (read_left : typing Σ Γ L (tSort read_sort))
 (computed : compare (trans_local Γ) (Ast.tSort read_sort) (Sort.super read_sort)
   (trans L) (trans B) = Some false) :
 template_verdict Σ Γ (tSort source_sort) L B false.
Proof.
 split; [discriminate|]. intros [converted].
 pose proof (at_read_sort := conv_retarget (wfΣ := wfΣ) converted read_left).
 pose proof (sorted := type_Sort Σ _ read_sort (typing_wf_local read_left) (typing_wf_sort wfΣ read_left)).
 exact (complete _ _ _ _ _ _ sorted read_left
   (cumul_typing wfΣ _ Conv _ _ _ at_read_sort).2 at_read_sort computed).
Qed.
Theorem template_singleton_runtime_rejection_whnf
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (complete : forall Γ A s t u answer,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true)
 {Γ ci p c brs T L B read_sort}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
 (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
 (read_left : typing Σ (D.ic_context d) L (tSort read_sort))
 (computed : compare (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
   (trans L) (trans B) = Some false) :
 ∥ D.whnf Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (verdict := template_rejected_type_comparison_verdict compare complete
   (cumul_typing wfΣ _ Conv _ _ _ left).2 read_left computed).
 destruct (template_singleton_rejected_whne d typed left right verdict) as [neutral].
 sq. now apply D.dn_whnf_ne.
Qed.
End SingletonRejection.

End TemplateConversionWhnfCaseGuard.


Module TemplateConversionProjectionRelevance.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionProjectionRelevance.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICIrrelevantFields.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal
  PCUICComputationalNormalCertification.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionSimulations.TemplateConversionSimulation
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionAgreements.TemplateConversionSingleton
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionSingleton
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateSyntaxEquality.
Import MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfSimulation
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWhnfSimulation
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfCaseShape
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWhnfCaseShape
  TemplateConversionAgreements.TemplateConversionCaseSimulation
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionCaseSimulation.
Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.
Fixpoint template_assumption_sorts (ctx : context) : list sort :=
 match ctx with
 | [] => []
 | d :: tail => match d.(decl_body) with
   | None => d.(decl_sort) :: template_assumption_sorts tail
   | Some _ => template_assumption_sorts tail end
 end.
Lemma template_subst_context_sorts values k ctx :
 map decl_sort (subst_context values k ctx) = map decl_sort ctx.
Proof.
 induction ctx as [|d ctx ih]; [reflexivity|].
 rw subst_context_snoc /= ih. reflexivity.
Qed.
Lemma template_smash_context_sorts acc ctx :
 map decl_sort (smash_context acc ctx) = map decl_sort acc ++ template_assumption_sorts ctx.
Proof.
 induction ctx as [|[na [b|] A s] ctx ih] in acc |- *.
 - now rw app_nil_r.
 - cbn [smash_context template_assumption_sorts]. rw ih template_subst_context_sorts. reflexivity.
 - cbn [smash_context template_assumption_sorts]. rw ih map_app /= -app_assoc. reflexivity.
Qed.
Lemma template_assumption_sorts_app ctx tail :
 template_assumption_sorts (ctx ++ tail) = template_assumption_sorts ctx ++ template_assumption_sorts tail.
Proof. induction ctx as [|[na [b|] A s] ctx ih]; cbn; now try rw ih. Qed.
Lemma template_assumption_sorts_length ctx :
 #|template_assumption_sorts ctx| = context_assumptions ctx.
Proof. induction ctx as [|[na [b|] A s] ctx ih]; cbn; now try rw ih. Qed.
Lemma template_sorts_local_ctx_assumptions {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 (Σ : global_env_ext) Γ ctx us :
 sorts_local_ctx (lift_typing typing) Σ Γ ctx us -> template_assumption_sorts ctx = us.
Proof.
 induction ctx as [|[na [b|] A s] ctx ih] in us |- *; destruct us as [|u us]; cbn; try contradiction.
 - reflexivity.
 - intros [tail typed]. now apply ih.
 - intros [tail typed]. apply ih in tail. exact tail.
 - intros [tail [typed ->]]. f_equal. now apply ih.
Qed.
Lemma template_sprop_projection_field {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) Γ params args us k d
 (sorted : sorts_local_ctx (lift_typing typing) Σ Γ args us)
 (proofs : forallb Sort.is_sprop us = true)
 (bound : k < context_assumptions args)
 (selected : nth_error (smash_context [] (args ++ params)) k = Some d) :
 Sort.is_sprop d.(decl_sort) = true.
Proof.
 pose proof (named := template_sorts_local_ctx_assumptions Σ Γ args us sorted).
 pose proof (mapped := f_equal (option_map decl_sort) selected).
 rw -nth_error_map template_smash_context_sorts /= template_assumption_sorts_app in mapped.
 rw nth_error_app1 in mapped; [now rw template_assumption_sorts_length|].
 rw named in mapped. cbn in mapped.
 apply forallb_All in proofs. exact (nth_error_all mapped proofs).
Qed.

Section ProjectionRelevance.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma template_sprop_record_projection_sort {p md id cd pd}
 (declared : declared_projection Σ p md id cd pd)
 (irrelevant : id.(ind_sort) = sSProp) : Sort.is_sprop pd.(proj_sort) = true.
Proof.
 destruct (on_declared_projection (wfΣ := wfΣ) declared)
   as [[block ctors] [[[cargs projections] bound] field]].
 pose (body := (on_declared_inductive (wfΣ := wfΣ) (proj1 (proj1 declared))).2).
 pose proof (constructors := body.(onConstructors)).
 pose proof (size := All2_length constructors).
 rw ctors in size constructors.
 destruct body.(ind_cunivs) as [|cs [|cs' css]] eqn:universes; cbn in size; try lia.
 depelim constructors.
 pose proof (args_sorted := on_cargs o).
 assert (proof_relevance : id.(ind_relevance) = Irrelevant).
 { pose proof (compat := body.(ind_relevance_compat)). rw irrelevant in compat. now symmetry. }
 assert (allowed : forall s, is_allowed_ind_elimination id.(ind_kelim) s).
 { intro s. rw (on_projs_elim _ _ _ _ _ _ projections). reflexivity. }
 assert (noindices : id.(ind_indices) = []).
 { apply length_zero_iff_nil. exact (on_projs_noidx _ _ _ _ _ _ projections). }
 pose proof (proof_fields := irrelevant_constructor_fields_no_indices (wfΣ := wfΣ)
   (proj1 (proj1 declared)) proof_relevance allowed (proj2 (proj1 declared)) noindices).
 pose proof (proofs := assumptions_prop_sorts args_sorted proof_fields).
 unfold on_projection in field.
 destruct (nth_error (smash_context [] (cd.(cstr_args) ++ md.(ind_params)))
   (context_assumptions cd.(cstr_args) - S p.(proj_arg))) as [d|] eqn:selected; [|contradiction].
 rw (on_proj_sort _ _ _ _ _ _ _ field).
 eapply template_sprop_projection_field; [exact args_sorted|exact proofs| |exact selected].
 lia.
Qed.
Lemma template_relevant_projection_scrutinee (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : Property1 Σ) {Γ p u pars s c T source_sort md id cd pd}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_projection Σ p md id cd pd) :
 Sort.is_sprop id.(ind_sort)@[u] = false.
Proof.
 destruct id.(ind_sort) eqn:ind_sort; try reflexivity.
 exfalso.
 pose proof (field := template_sprop_record_projection_sort declared ind_sort).
 destruct (inversion_tProj typed)
   as [md' [id' [cd' [pd' [declared' [cu [scrutinee [count [walk [canonical sorts]]]]]]]]]].
 destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared') as [-> [-> [-> ->]]].
 assert (proof_field : Sort.is_sprop pd'.(proj_sort)@[u] = true).
 { destruct pd'.(proj_sort); try discriminate field; reflexivity. }
 change (Sort.is_sprop (subst_instance_sort u pd'.(proj_sort)) = true) in proof_field.
 pose proof (same := PCUICNormalComplete.compare_sort_is_prop Conv _ _ sorts).
 assert (proof_sort : Sort.is_sprop s = true) by congruence.
 pose proof (principal := template_source_head_typing wfΣ typed
   (head_Proj Σ Γ p u pars s c md' id' cd' pd' declared')).
 eapply (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj typed principal).
 - exists source_sort. split; [exact sorted|].
   destruct source_sort; try discriminate nonproof; reflexivity.
 - exists s. split; [exact canonical|].
   destruct s; try discriminate proof_sort; reflexivity.
Qed.
End ProjectionRelevance.

End TemplateConversionProjectionRelevance.

Export MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWorkerPositive
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionTermPositive
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionPositiveHeadAgreement
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionPositiveHeadAgreement
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWorkerAgreement
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWorkerAgreement
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionPositiveAgreement
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionOpaqueHeads
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfSimulation
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWhnfSimulation
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionTermAgreement
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfCaseShape
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWhnfCaseShape
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfApplication
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWhnfApplication
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionErasedHeadOrder
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfCaseGuard
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionWhnfCaseGuard
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionSingletonPreparation
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfSingleton
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionProjectionRelevance
  MetaRocq.LazyLegacy.TemplateConversionVerdictsFuel.TemplateConversionProjectionRelevance
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionWhnfProjection
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionLocalModel
  MetaRocq.SafeChecker.TemplateConversionVerdicts.TemplateConversionErasureCoherence.
