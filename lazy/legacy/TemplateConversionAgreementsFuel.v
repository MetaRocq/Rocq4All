(* Distributed under the terms of the MIT license. *)
(** * Legacy part of [MetaRocq.SafeChecker.TemplateConversionAgreements]

    The definitions and proofs of [TemplateConversionAgreements] (as of e4636bf62, the base of
    lv-lazy-pr) that unified-roundtrip-port removed and that [lazy/] still uses,
    directly or through each other, and nothing else: every command below is the
    e4636bf62 text in its original order, inside its original modules and
    sections, adapted only to the guard checker being a class parameter
    ([{gc : GuardChecker}], [{gcc : GuardCheckerCorrect}]).  The trimmed module
    is re-exported, so [TemplateConversionAgreementsFuel] is a superset of [TemplateConversionAgreements];
    each reopened module first imports its trimmed namesake. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst
  PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations TemplateMetadataCompleteness TemplateElaborationCompleteness
  PCUICFixArgumentRelevance.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonSteps.
From MetaRocq.PCUIC.Typing Require PCUICSubstCongr.
From MetaRocq.SafeChecker Require PCUICConversionCongruence.
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete.
From MetaRocq.PCUIC Require PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst PCUICLiftSubst
  PCUICEquality.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICAnnotatedBeta PCUICClosed.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
From MetaRocq.PCUIC Require PCUICContextConversionTyp.
From MetaRocq.PCUIC Require PCUICSubstCongr.
From MetaRocq.SafeChecker Require Export TemplateConversionAgreements.
From MetaRocq.LazyLegacy Require TemplateMetadataCompletenessFuel TemplateConversionFuel
  TemplateConversionFoundationsFuel TemplateConversionSimulationsFuel.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Module TemplateConversionPositive.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionPositive.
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
Import PCUICFixArgumentRelevance.

Section PositiveWrappers.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable (fuel : nat).
Variable (infer : Ast.Env.context -> Ast.term -> option Ast.term).
Variable (sort_of : Ast.Env.context -> Ast.term -> option sort).
Variable (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Lemma template_compare_typed_accepts {Γ t u A B}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (computed : template_compare_typed fuel infer sort_of compare (trans_local Γ) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 unfold template_compare_typed in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
 - exact (shortcuts _ _ _ _ _ left right syntactic).
 - destruct (infer (trans_local Γ) (trans t)) as [rawA|] eqn:read_left; [|discriminate].
   destruct (readers _ _ _ _ left read_left) as [[C [erasedC inferredC]]].
   rw -erasedC in computed.
   destruct (sort_of (trans_local Γ) (trans C)) as [s|] eqn:read_sort; [|discriminate].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredC) as [sc sortedC].
   destruct (sorts _ _ _ _ sortedC read_sort) as [Cread].
   destruct (infer (trans_local Γ) (trans u)) as [rawB|] eqn:read_right; [|discriminate].
   destruct (readers _ _ _ _ right read_right) as [[D [erasedD inferredD]]].
   rw -erasedD in computed.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredD) as [sd sortedD].
   destruct (compare (trans_local Γ) (Ast.tSort s) (Sort.super s) (trans C) (trans D))
     as [same|] eqn:compared_types; [|discriminate].
   destruct same; [|discriminate].
   destruct (types _ _ _ _ _ Cread sortedD compared_types) as [converted_types].
   assert (right_at_C : typing Σ Γ u C).
   { eapply type_Cumul; [exact inferredD|exact Cread|now apply cumul_Sym]. }
   destruct (terms _ _ _ _ _ Cread inferredC right_at_C computed) as [converted].
   exact (sq (conv_retarget (wfΣ := wfΣ) converted left)).
Qed.
Lemma template_compare_with_accepts later {Γ A s t u}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (sorted : typing Σ Γ A (tSort s))
 (worker : later (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u A ∥)
 (computed : template_compare_with fuel later (trans_local Γ) (trans A) s (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 unfold template_compare_with in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
 - exact (shortcuts _ _ _ _ _ left right syntactic).
 - destruct (Sort.is_sprop s) eqn:irrelevant; [|exact (worker computed)].
   sq. apply cumul_PI; [exact left|exact right|].
   exists s. split; [exact sorted|]. destruct s; try discriminate irrelevant; reflexivity.
Qed.
End PositiveWrappers.

Definition template_compare_argument_spine
 (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 Γ := fix arguments A xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys => match head Γ A with
   | Some ty => match ty with
     | Ast.tProd na dom cod => template_and
         (compare Γ dom (template_relevance_sort na.(binder_relevance)) x y) (fun _ =>
           arguments (Ast.subst0 [x] cod) xs ys)
     | _ => None end
   | None => None end
 | _,_ => Some false
 end.

Section ApplicationArguments.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Lemma template_argument_retyping {Γ na na' sa sa' sb sb' A A' B B' f a}
 (old : typing Σ Γ f (tProd na sa sb A B)) (argument : typing Σ Γ a A)
 (new : typing Σ Γ f (tProd na' sa' sb' A' B')) : typing Σ Γ a A'.
Proof.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) old) as [s sorted].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) new) as [s' sorted'].
 destruct (reconstructed_type_conversion wfΣ (cumul_Refl typing Σ Γ Conv f _ old) new) as [r products].
 destruct (property1_product_injective hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ sorted sorted' products)
   as [names [sorts [wf_sorts [codom_sorts [wf_codom [domains codomains]]]]]].
 eapply type_Cumul; [exact argument|exact (cumul_typing wfΣ _ Conv _ _ _ domains).2|exact domains].
Qed.
Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis terms : forall Γ A s r t u,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Theorem template_compare_argument_spine_accepts args : forall Γ f g other T U C,
 typing Σ Γ (mkApps f args) T -> typing Σ Γ (mkApps g other) U ->
 typing Σ Γ f C -> cumulSpec0 typing Σ Γ Conv f g C ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map (fun a => trans a.(aa_arg)) args) (map (fun a => trans a.(aa_arg)) other) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv (mkApps f args) (mkApps g other) T ∥.
Proof.
 induction args as [|a args ih]; intros Γ f g other T U C left right inferred agreed computed;
   destruct other as [|b other]; try discriminate computed.
 - exact (sq (conv_retarget (wfΣ := wfΣ) agreed left)).
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [s sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   assert (new_left : typing Σ Γ f (tProd na sa sb A B)).
   { eapply type_Cumul; [exact inferred|exact sortedH|exact converted]. }
   pose proof (new_right := (cumul_typing wfΣ _ Conv _ _ _
     (conv_retarget (wfΣ := wfΣ) agreed new_left)).2).
   change (typing Σ Γ (mkApps (mkApp a f) args) T) in left.
   change (typing Σ Γ (mkApps (mkApp b g) other) U) in right.
   destruct (template_mkApps_components_typed left) as [[F prefix_left] _].
   destruct (template_mkApps_components_typed right) as [[G prefix_right] _].
   pose proof (a_left := annotated_app_argument prefix_left).
   pose proof (b_right := annotated_app_argument prefix_right).
   pose proof (a_new := template_argument_retyping (annotated_app_head prefix_left) a_left new_left).
   pose proof (b_new := template_argument_retyping (annotated_app_head prefix_right) b_right new_right).
   rw -erasedA in computed.
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance))
     (trans a.(aa_arg)) (trans b.(aa_arg))) as [accepted|] eqn:compared; [|discriminate].
   destruct accepted; [|discriminate].
   destruct (terms _ _ _ _ _ _ domain (template_binder_relevance_sort binder) a_new b_new compared)
     as [arguments].
   destruct (template_application_heterogeneous_conversion wfΣ hInj
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) agreed atX))
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) arguments atX))
     _ _ prefix_left prefix_right) as [prefix_agreement].
   pose proof (prefix_type := template_application_retyping wfΣ hInj
     (annotated_app_head prefix_left) a_left new_left).
   rw -erasedB -(trans_subst B [a.(aa_arg)] 0) in computed.
   exact (ih Γ (mkApp a f) (mkApp b g) other T U (subst0 [a.(aa_arg)] B)
     left right prefix_type (conv_retarget (wfΣ := wfΣ) prefix_agreement prefix_type) computed).
Qed.
End ApplicationArguments.

Import TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness.
End TemplateConversionPositive.


Module TemplateConversionAgreement.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionAgreement.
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
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive.

Section ApplicationAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis complete : forall Γ A s r t u answer,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true.
Theorem template_compare_argument_spine_agrees args : forall Γ f g other T U C answer,
 typing Σ Γ (mkApps f args) T -> typing Σ Γ (mkApps g other) U ->
 typing Σ Γ f C -> cumulSpec0 typing Σ Γ Conv f g C ->
 All2 (fun a b => ∑ X, cumulSpec0 typing Σ Γ Conv a.(aa_arg) b.(aa_arg) X) args other ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map (fun a => trans a.(aa_arg)) args) (map (fun a => trans a.(aa_arg)) other) = Some answer -> answer = true.
Proof.
 induction args as [|a args ih]; intros Γ f g other T U C answer left right inferred agreed pairs computed;
   depelim pairs.
 - injection computed as <-. reflexivity.
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sortC sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   assert (new_left : typing Σ Γ f (tProd na sa sb A B)).
   { eapply type_Cumul; [exact inferred|exact sortedH|exact converted]. }
   pose proof (new_right := (cumul_typing wfΣ _ Conv _ _ _
     (conv_retarget (wfΣ := wfΣ) agreed new_left)).2).
   change (typing Σ Γ (mkApps (mkApp a f) args) T) in left.
   change (typing Σ Γ (mkApps (mkApp y g) l') U) in right.
   destruct (template_mkApps_components_typed left) as [[F prefix_left] _].
   destruct (template_mkApps_components_typed right) as [[G prefix_right] _].
   pose proof (a_left := annotated_app_argument prefix_left).
   pose proof (b_right := annotated_app_argument prefix_right).
   pose proof (a_new := template_argument_retyping wfΣ hInj (annotated_app_head prefix_left) a_left new_left).
   pose proof (b_new := template_argument_retyping wfΣ hInj (annotated_app_head prefix_right) b_right new_right).
   rw -erasedA in computed.
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance))
     (trans a.(aa_arg)) (trans y.(aa_arg))) as [accepted|] eqn:compared; [|discriminate].
   destruct s as [X arguments].
   pose proof (arguments_at_A := conv_retarget (wfΣ := wfΣ) arguments a_new).
   pose proof (yes := complete _ _ _ _ _ _ _ domain (template_binder_relevance_sort binder)
     a_new b_new arguments_at_A compared).
   subst accepted.
   destruct (template_application_heterogeneous_conversion wfΣ hInj
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) agreed atX))
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) arguments atX))
     _ _ prefix_left prefix_right) as [prefix_agreement].
   pose proof (prefix_type := template_application_retyping wfΣ hInj
     (annotated_app_head prefix_left) a_left new_left).
   rw -erasedB -(trans_subst B [a.(aa_arg)] 0) in computed.
   exact (ih Γ (mkApp a f) (mkApp y g) l' T U (subst0 [a.(aa_arg)] B) answer
     left right prefix_type (conv_retarget (wfΣ := wfΣ) prefix_agreement prefix_type) pairs computed).
Qed.
End ApplicationAgreement.

Import PCUICNormalComparisonSteps.
Import TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness.

Section TypedAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable fuel : nat.
Variable infer : Ast.Env.context -> Ast.term -> option Ast.term.
Variable sort_of : Ast.Env.context -> Ast.term -> option sort.
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis types : forall Γ A B sa sb answer,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 cumulSpec0 typing Σ Γ Conv A B (tSort sa) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some answer -> answer = true.
Hypothesis terms : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Theorem template_compare_typed_agrees {Γ t u A B answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_typed fuel infer sort_of compare (trans_local Γ) (trans t) (trans u) = Some answer) :
 answer = true.
Proof.
 unfold template_compare_typed in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
 - now injection computed.
 - destruct (infer (trans_local Γ) (trans t)) as [rawA|] eqn:read_left; [|discriminate].
   destruct (readers _ _ _ _ left read_left) as [[C [erasedC inferredC]]].
   rw -erasedC in computed.
   destruct (sort_of (trans_local Γ) (trans C)) as [s|] eqn:read_sort; [|discriminate].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredC) as [sc sortedC].
   destruct (sorts _ _ _ _ sortedC read_sort) as [Cread].
   destruct (infer (trans_local Γ) (trans u)) as [rawB|] eqn:read_right; [|discriminate].
   destruct (readers _ _ _ _ right read_right) as [[D [erasedD inferredD]]].
   rw -erasedD in computed.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredD) as [sd sortedD].
   pose proof (converted_at_C := conv_retarget (wfΣ := wfΣ) converted inferredC).
   pose proof (right_at_C := (cumul_typing wfΣ _ Conv _ _ _ converted_at_C).2).
   pose proof (converted_types := ComputationalSoundness.typing_types_comparison wfΣ right_at_C inferredD Cread).
   destruct (compare (trans_local Γ) (Ast.tSort s) (Sort.super s) (trans C) (trans D))
     as [same|] eqn:compared_types; [|discriminate].
   pose proof (yes := types _ _ _ _ _ _ Cread sortedD converted_types compared_types). subst same.
   exact (terms _ _ _ _ _ _ Cread inferredC right_at_C converted_at_C computed).
Qed.
End TypedAgreement.

End TemplateConversionAgreement.


Module TemplateConversionCaseTelescope.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionCaseTelescope.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICSubstitution PCUICCtxInst
  PCUICContextSubst PCUICTelescopeWf PCUICGlobalEnv.
Import PCUICSubstCongr.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionCase
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive
  PCUICConversionCongruence.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TelescopeWalk.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Local Abbreviation walk Γ s tel args args' :=
  (template_compare_telescope (compare (trans_local Γ)) (map trans s) (trans_local tel)
    (map trans args) (map trans args')).
Lemma template_compare_telescope_step Γ s na sd T tel x xs y ys :
  walk Γ s (vass na sd T :: tel) (x :: xs) (y :: ys) =
  template_and (compare (trans_local Γ) (trans (subst s 0 T))
      (template_relevance_sort na.(binder_relevance)) (trans x) (trans y))
    (fun _ => walk Γ (x :: s) tel xs ys).
Proof. cbn. now rw trans_subst. Qed.
Lemma template_compare_telescope_let Γ s na sd body T tel xs ys :
  walk Γ s (vdef na sd body T :: tel) xs ys = walk Γ (subst0 s body :: s) tel xs ys.
Proof. cbn. now rw trans_subst. Qed.

Section Sound.
Hypothesis terms : forall Γ A s r t u,
  typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
  compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Lemma template_compare_prefix_sound Γ tel : forall Δ s s' args args',
  ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥ ->
  ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥ ->
  walk Γ s tel args args' = Some true ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' (subst_telescope s 0 tel) ∥.
Proof.
  induction tel as [|decl tel ih]; intros Δ s s' args args' hsub hwf hleft hright computed.
  - exact (cumul_ctx_inst_done hleft hright).
  - pose proof (hleftc := ctx_inst_cons_move hleft).
    pose proof (hrightc := ctx_inst_cons_move hright).
    destruct decl as [na [body|] T sd].
    + rw template_compare_telescope_let in computed.
      pose proof (rest := ih (Δ ,, vdef na sd body T) (subst0 s body :: s) (subst0 s' body :: s') args args'
        (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf)) (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_def_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_def_tail hrightc)) computed).
      apply cumul_ctx_inst_cons_move.
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_def _ _ na sd (subst s 0 body) (subst s 0 T) _ _ _ r)).
    + destruct args as [|a args].
      { exfalso. destruct hleftc as [missing]. depelim missing. }
      destruct args' as [|a' args'].
      { exfalso. destruct hrightc as [missing]. depelim missing. }
      rw template_compare_telescope_step in computed.
      destruct (compare _ _ _ _ _) as [[]|] eqn:head_test; try discriminate computed.
      destruct hwf as [hw].
      pose proof (hT := prefix_head_sorted (sq hw)).
      pose proof (ha := ctx_inst_ass_head hleftc).
      pose proof (ha' := prefix_right_head (sq wfΣ) hsub hT (ctx_inst_ass_head hrightc)).
      destruct (prefix_left_sorting (sq wfΣ) hsub hT) as [sorted].
      destruct ha as [ha0], ha' as [ha'0].
      destruct (terms _ _ _ _ _ _ sorted (prefix_head_relevance hw) ha0 ha'0 head_test) as [conv].
      pose proof (rest := ih (Δ ,, vass na sd T) (a :: s) (a' :: s') args args'
        (prefix_extend hsub (sq ha0) (ctx_inst_ass_head hrightc) (sq conv)) (prefix_tail_wf (sq hw))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hrightc)) computed).
      apply cumul_ctx_inst_cons_move.
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_ass _ _ na sd (subst s 0 T) a a' _ _ _ (conv, (ha0, ha'0)) r)).
Qed.
Theorem template_compare_telescope_sound Γ tel args args'
  (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
  (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
  (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
  (computed : template_compare_telescope (compare (trans_local Γ)) [] (trans_local tel)
    (map trans args) (map trans args') = Some true) :
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥.
Proof.
  apply cumul_ctx_inst_empty_move.
  exact (template_compare_prefix_sound Γ tel [] [] [] args args' conv_subslet2_empty hwf
    (ctx_inst_empty_move hleft) (ctx_inst_empty_move hright) computed).
Qed.
End Sound.


Section Complete.
Hypothesis complete : forall Γ A s r t u answer,
  typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
  cumulSpec0 typing Σ Γ Conv t u A ->
  compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true.
Lemma template_compare_prefix_complete Γ tel : forall Δ s args args' answer,
  ∥ conv_subslet2 (Σ := Σ) Γ s s Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  cumul_ctx_inst (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ args args'
    (subst_telescope s 0 tel) ->
  walk Γ s tel args args' = Some answer -> answer = true.
Proof.
  induction tel as [|decl tel ih]; intros Δ s args args' answer hsub hwf related computed.
  - depelim related. cbn in computed. now injection computed.
  - rw subst_telescope_cons in related.
    destruct decl as [na [body|] T sd]; cbn in related.
    + rw template_compare_telescope_let in computed.
      depelim related.
      pose proof (e := subst_app_telescope [subst s 0 body] s 0 tel). cbn in e.
      rw -e in related.
      exact (ih (Δ ,, vdef na sd body T) (subst0 s body :: s) args args' answer
        (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf)) (prefix_tail_wf hwf)
        related computed).
    + depelim related.
      pose proof (e := subst_app_telescope [i] s 0 tel). cbn in e.
      rw -e in related.
      rw template_compare_telescope_step in computed.
      destruct hwf as [hw].
      pose proof (hT := prefix_head_sorted (sq hw)).
      destruct (prefix_left_sorting (sq wfΣ) hsub hT) as [sorted].
      pose proof (typed := cumul_typing wfΣ _ Conv _ _ _ c).
      destruct (compare _ _ _ _ _) as [same|] eqn:head_test; [|discriminate computed].
      pose proof (yes := complete _ _ _ _ _ _ _ sorted (prefix_head_relevance hw) typed.1 typed.2 c head_test).
      subst same.
      exact (ih (Δ ,, vass na sd T) (i :: s) inst inst' answer
        (prefix_extend hsub (sq typed.1) (sq typed.1) (sq (cumul_Refl typing Σ Γ Conv _ _ typed.1)))
        (prefix_tail_wf (sq hw)) related computed).
Qed.
Theorem template_compare_telescope_complete Γ tel args args' answer
  (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
  (related : cumul_ctx_inst (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ args args' tel)
  (computed : template_compare_telescope (compare (trans_local Γ)) [] (trans_local tel)
    (map trans args) (map trans args') = Some answer) :
  answer = true.
Proof.
  rw -(subst_telescope_empty 0 tel) in related.
  exact (template_compare_prefix_complete Γ tel [] [] args args' answer conv_subslet2_empty hwf
    related computed).
Qed.
End Complete.

End TelescopeWalk.

End TemplateConversionCaseTelescope.


Module TemplateConversionCasePositive.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionCasePositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst
  PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICUnivSubstitutionConv PCUICNormalSound
  PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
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
  TemplateElaborationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionCaseTelescope
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionCaseTelescope.
Import PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst PCUICLiftSubst PCUICEquality.
Import PCUICContextConversionTyp.
Definition template_compare_case_branches
 (compare : Ast.Env.context -> Ast.term -> Ast.term -> option bool)
 Γ ci md id p := fix branches k xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys =>
   match nth_error id.(Ast.Env.ind_ctors) k with
   | None => None
   | Some cd => match template_branch_application ci md id p cd k x.(Ast.bcontext) with
     | None => None
     | Some (fields,_) => match template_context_names y.(Ast.bcontext) fields with
       | None => None
       | Some _ => template_and (compare (fields ++ Γ) x.(Ast.bbody) y.(Ast.bbody))
           (fun _ => branches (S k) xs ys)
       end
     end
   end
 | _,_ => Some false
 end.
Definition template_compare_case_branches_at
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 Γ ci md id p := fix branches k xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys =>
   match nth_error id.(Ast.Env.ind_ctors) k with
   | None => None
   | Some cd => match template_branch_application ci md id p cd k x.(Ast.bcontext) with
     | None => None
     | Some (fields,result) => match template_context_names y.(Ast.bcontext) fields with
       | None => None
       | Some _ => template_and
           (compare (fields ++ Γ) result (template_relevance_sort ci.(ci_relevance))
             x.(Ast.bbody) y.(Ast.bbody))
           (fun _ => branches (S k) xs ys)
       end
     end
   end
 | _,_ => Some false
 end.
Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).
Definition template_compare_case_step declarations universes
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (compare_typed : Ast.Env.context -> Ast.term -> Ast.term -> option bool)
 Γ ci p c brs ci' p' c' brs' : option bool :=
 if eqb ci ci' then
   let* (md,id) := template_inductive declarations ci.(ci_ind) in
   match p.(Ast.pinvert),p'.(Ast.pinvert) with
   | Some indices,Some indices' =>
     universes.(template_instance_compare) p.(Ast.puinst) p'.(Ast.puinst) &&?
     template_compare_telescope (compare Γ) []
       (template_inductive_telescope p.(Ast.puinst) md id)
       (p.(Ast.pparams) ++ indices) (p'.(Ast.pparams) ++ indices') &&?
     compare Γ (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(Ast.puinst)) (p.(Ast.pparams) ++ indices))
       (subst_instance p.(Ast.puinst) id.(Ast.Env.ind_sort)) c c' &&?
     (let* predctx := template_predicate_context ci md id p in
      template_compare_types compare (predctx ++ Γ) p.(Ast.preturn) p'.(Ast.preturn) &&?
      template_compare_case_branches_at compare Γ ci md id p 0 brs brs')
   | _,_ =>
     universes.(template_instance_compare) p.(Ast.puinst) p'.(Ast.puinst) &&?
     template_compare_list (compare_typed Γ) p.(Ast.pparams) p'.(Ast.pparams) &&?
     compare_typed Γ c c' &&?
     (let* predctx := template_predicate_context ci md id p in
      compare_typed (predctx ++ Γ) p.(Ast.preturn) p'.(Ast.preturn) &&?
      template_compare_case_branches compare_typed Γ ci md id p 0 brs brs')
   end
 else Some false.
End TemplateConversionCasePositive.


Module TemplateConversionSingleton.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionSingleton.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICLiftSubst
  PCUICSigmaCalculus PCUICCtxInst PCUICClosedTyp.
Import PCUICRenameTyp PCUICWeakeningTyp.
Import PCUICDeepNormal PCUICComputationalNormalCertification PCUICComputationalNormalSound
  PCUICNormalSound PCUICNormalCertificate PCUICNormalInjectivity.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel
  TemplateSyntaxEquality PCUICConversionCongruence
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionCasePositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionCasePositive.
Import PCUICAnnotatedBeta PCUICAnnotatedSpine PCUICGlobalEnv PCUICCaseInstantiation PCUICClosed
  PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICContextSubst PCUICCtxInst PCUICCases.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.

Section GuardSimulation.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {Γ ci p c brs} (d : D.irrelevant_case_data Σ Γ ci p c brs).
Local Abbreviation template_singleton_motive_application := (MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionSingleton.template_singleton_motive_application wfΣ d).
Local Abbreviation template_singleton_branch_application := (MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionSingleton.template_singleton_branch_application wfΣ d).
Let Δ := (PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.
Theorem template_singleton_branch_type {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  {R : term &
    (template_branch_application ci rawmd rawid (template_erased_predicate p)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
        #|d.(D.ic_mdecl).(ind_params)|
        (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
      0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans R)) *
    cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) R (tSort p.(psort))}.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  exists (D.ic_right d). split; [exact (template_singleton_branch_application typed block body)|].
  apply cumul_Refl. exact data.2.2.2.2.2.
Qed.
(** The guard compares the motive at the scrutinee's indices with the
    branch's declared type, up to the conversions the two sides carry. *)
Theorem template_singleton_guard_correct {T L B answer}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
  (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
  (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B answer) :
  template_verdict Σ (D.ic_context d) (tSort p.(psort)) (D.ic_left d) (D.ic_right d) answer.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  pose proof (closed := wf_local_closed_context (wfΣ := wfΣ) data.2.2.2.1).
  unfold template_verdict in *. split.
  - intro accepted. destruct ((proj1 compared) accepted) as [converted]. apply sq.
    eapply cumul_Trans; [exact closed|exact left|].
    eapply cumul_Trans; [exact closed|exact converted|]. now apply cumul_Sym.
  - intros [guard]. apply (proj2 compared). apply sq.
    eapply cumul_Trans; [exact closed|apply cumul_Sym; exact left|].
    eapply cumul_Trans; [exact closed|exact guard|exact right].
Qed.
Corollary template_singleton_accepted_sound {T L B}
  (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = true)
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
  (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
  (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B true) :
  ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (D.ic_reduct d) T ∥.
Proof.
  destruct ((proj1 (template_singleton_guard_correct typed left right compared)) eq_refl) as [guard].
  apply sq. exact (ComputationalSoundness.irrelevant_iota_step_comparison_sound wfΣ
    d fields guard typed).
Qed.
Theorem template_singleton_motive {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  {R : term &
    (template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans p.(pindices)) (trans c) = Some (trans R)) *
    cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) (lift0 #|Δ| R) (tSort p.(psort))}.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  exists (PCUICNormalSyntax.case_result_type ci d.(D.ic_mdecl) d.(D.ic_idecl) p p.(pindices) c).
  split; [exact (template_singleton_motive_application typed block body)|].
  apply cumul_Refl. exact data.2.2.2.2.1.
Qed.
End GuardSimulation.

End TemplateConversionSingleton.


Module TemplateConversionCaseSimulation.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionCaseSimulation.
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
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionSingleton
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionSingleton
  TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateSyntaxEquality.

Section CaseConstraints.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma template_source_case_constraints {Γ ci p c brs T md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (declared : declared_inductive Σ ci.(ci_ind) md id) :
 D.normal_case_constraints Σ ci p p.(psort) md id.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')) as [-> ->].
 destruct side. subst ps. constructor; assumption || reflexivity.
Qed.
End CaseConstraints.

End TemplateConversionCaseSimulation.


Module TemplateConversionArgumentTypes.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionArgumentTypes.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICLiftSubst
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
Inductive template_argument_types {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) :
 term -> list term -> Type :=
| template_argument_types_nil C s : typing Σ Γ C (tSort s) ->
    template_argument_types Σ Γ C []
| template_argument_types_cons C s na sa sb A B a args :
    cumulSpec0 typing Σ Γ Conv C (tProd na sa sb A B) (tSort s) ->
    typing Σ Γ a A -> template_argument_types Σ Γ (subst0 [a] B) args ->
    template_argument_types Σ Γ C (a :: args).

Section ArgumentTypes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma template_argument_types_sorted {Γ C args}
 (walk : template_argument_types Σ Γ C args) : ∑ s, typing Σ Γ C (tSort s).
Proof.
 destruct walk.
 - now eexists.
 - eexists. exact (cumul_typing wfΣ _ Conv _ _ _ c).1.
Qed.
Lemma template_argument_types_convert {Γ C D args s}
 (converted : cumulSpec0 typing Σ Γ Conv C D (tSort s))
 (walk : template_argument_types Σ Γ C args) : template_argument_types Σ Γ D args.
Proof.
 destruct walk.
 - eapply template_argument_types_nil.
   exact (cumul_typing wfΣ _ Conv _ _ _ (conv_retarget (wfΣ := wfΣ) converted t)).2.
 - pose proof (comparison := conv_retarget (wfΣ := wfΣ) converted
     (cumul_typing wfΣ _ Conv _ _ _ c).1).
   eapply template_argument_types_cons; [|exact t|exact walk].
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ comparison).2)|
     now apply cumul_Sym|exact c].
Qed.
Lemma template_telescope_argument_types tel : forall Γ s T σ args,
 ctx_inst (typing Σ) Γ args (subst_telescope σ 0 tel) ->
 typing Σ Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))
   (tSort (it_sort_of_prod (List.rev tel) s)) ->
 template_argument_types Σ Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) args.
Proof.
 induction tel as [|[na [body|] A sd] tel ih]; intros Γ s T σ args instances sorted;
   destruct args as [|a args].
 all: try solve [eapply template_argument_types_nil; exact sorted].
 - cbn [subst_telescope subst_context fold_context_k] in instances. depelim instances.
 - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
   rw template_telescope_product_cons in sorted |- *. cbn [mkProd_or_LetIn subst] in sorted |- *.
   pose proof (step := ComputationalSoundness.let_step_comparison_sound wfΣ sorted).
   destruct (annotated_let_body sorted) as [judge body_sorted].
   pose proof (residual := substitution_let body_sorted).
   rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0) in residual.
   rw -(subst_app_telescope [subst0 σ body] σ 0 tel) in instances.
   pose proof (tail := ih Γ s T (subst0 σ body :: σ) (a::args) instances residual).
   apply (template_argument_types_convert (cumul_Sym typing Σ Γ Conv _ _ _ step)).
   now rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0).
 - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
   rw template_telescope_product_cons in sorted |- *. cbn [mkProd_or_LetIn subst] in sorted |- *.
   eapply template_argument_types_cons; [now apply cumul_Refl|exact t0|].
   pose proof (residual := substitution0 (inversion_Prod_codom sorted) t0).
   rw /subst1 -(subst_app_simpl [a] σ 0) in residual |- *.
   rw -(subst_app_telescope [a] σ 0 tel) in instances.
   exact (ih Γ s T (a::σ) args instances residual).
Qed.
End ArgumentTypes.

Import PCUICSubstCongr.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive.

Section ExposedArgumentTypes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Lemma template_argument_types_expose {Γ C a args na sa sb A B s}
 (walk : template_argument_types Σ Γ C (a::args))
 (exposed : cumulSpec0 typing Σ Γ Conv C (tProd na sa sb A B) (tSort s)) :
 typing Σ Γ a A * template_argument_types Σ Γ (subst0 [a] B) args.
Proof.
 depelim walk.
 pose proof (old_sorted := (cumul_typing wfΣ _ Conv _ _ _ c).2).
 pose proof (at_old_sort := conv_retarget (wfΣ := wfΣ) exposed (cumul_typing wfΣ _ Conv _ _ _ c).1).
 pose proof (new_sorted := (cumul_typing wfΣ _ Conv _ _ _ at_old_sort).2).
 assert (products : cumulSpec0 typing Σ Γ Conv (tProd na0 sa0 sb0 A0 B0)
     (tProd na sa sb A B) (tSort s0)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) old_sorted)|
     now apply cumul_Sym|exact at_old_sort]. }
 destruct (property1_product_injective hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ old_sorted new_sorted products)
   as [names [sorts [wf_sorts [codom_sorts [wf_codom [domains codomains]]]]]].
 split.
 - eapply type_Cumul; [exact t|exact (cumul_typing wfΣ _ Conv _ _ _ domains).2|exact domains].
 - apply (template_argument_types_convert wfΣ
     (conv_boundary_subst0_cong (wfΣ := wfΣ) (inversion_Prod_codom old_sorted) codomains
       t t (cumul_Refl typing Σ Γ Conv _ _ t)) walk).
Qed.
Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis terms : forall Γ A s r t u,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Theorem template_compare_declared_arguments_accepts args : forall Γ C other,
 template_argument_types Σ Γ C args -> template_argument_types Σ Γ C other ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map trans args) (map trans other) = Some true ->
 ∥ All2 (ComputationalSoundness.retypable_conv Σ Γ) args other ∥.
Proof.
 induction args as [|a args ih]; intros Γ C other left right computed;
   destruct other as [|b other]; try discriminate computed.
 - sq. constructor.
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (template_argument_types_sorted wfΣ left) as [s sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   destruct (template_argument_types_expose left converted) as [typed_a tail_left].
   destruct (template_argument_types_expose right converted) as [typed_b tail_right].
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   rw -erasedA in computed.
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance)) (trans a) (trans b))
     as [accepted|] eqn:compared; [|discriminate].
   destruct accepted; [|discriminate].
   destruct (terms _ _ _ _ _ _ domain (template_binder_relevance_sort binder) typed_a typed_b compared)
     as [arguments].
   pose proof (codomain := inversion_Prod_codom sortedH).
   pose proof (type_agreement := conv_subst0 (wfΣ := wfΣ) codomain typed_b typed_a
     (cumul_Sym typing Σ Γ Conv _ _ _ arguments)).
   pose proof (tail_right' := template_argument_types_convert wfΣ type_agreement tail_right).
   rw -erasedB -(trans_subst B [a] 0) in computed.
   destruct (ih Γ (subst0 [a] B) other tail_left tail_right' computed) as [tail].
   sq. constructor; [|exact tail].
   intros A' typed. exact (conv_retarget (wfΣ := wfΣ) arguments typed).
Qed.
End ExposedArgumentTypes.

Theorem template_argument_types_of_telescope {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) Γ tel s T args
 (arguments : ctx_inst (typing Σ) Γ args (List.rev tel))
 (sorted : typing Σ Γ (it_mkProd_or_LetIn tel s T) (tSort (it_sort_of_prod tel s))) :
 template_argument_types Σ Γ (it_mkProd_or_LetIn tel s T) args.
Proof.
 pose proof (walk := template_telescope_argument_types wfΣ (List.rev tel) Γ s T [] args).
 rw subst_telescope_empty rev_involutive subst_empty in walk.
 exact (walk arguments sorted).
Qed.
End TemplateConversionArgumentTypes.


Module TemplateConversionGlobalPositive.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionGlobalPositive.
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
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionArgumentTypes
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionArgumentTypes
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness.

Section GlobalMetadata.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Lemma template_global_spine_ready h args (global : template_global_head h = true) :
 template_head_ready (Ast.mkApps h args).
Proof.
 destruct h; try discriminate global; apply template_head_ready_mkApps; reflexivity || exact I.
Qed.
End GlobalMetadata.

End TemplateConversionGlobalPositive.


Module TemplateConversionGlobalAgreement.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionGlobalAgreement.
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
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionArgumentTypes
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionArgumentTypes
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionGlobalPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionGlobalPositive.
Import PCUICSubstCongr.

Section DeclaredArgumentAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis complete : forall Γ A s r t u answer,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true.
Theorem template_compare_declared_arguments_agree args : forall Γ C other answer,
 template_argument_types Σ Γ C args -> template_argument_types Σ Γ C other ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map trans args) (map trans other) = Some answer -> answer = true.
Proof.
 induction args as [|a args ih]; intros Γ C other answer left right pairs computed; depelim pairs.
 - now injection computed.
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (template_argument_types_sorted wfΣ left) as [sortC sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   destruct (template_argument_types_expose wfΣ hInj left converted) as [typed_a tail_left].
   destruct (template_argument_types_expose wfΣ hInj right converted) as [typed_b tail_right].
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   rw -erasedA in computed.
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance)) (trans a) (trans y))
     as [accepted|] eqn:compared; [|discriminate].
   destruct s as [X arguments].
   pose proof (atA := conv_retarget (wfΣ := wfΣ) arguments typed_a).
   pose proof (yes := complete _ _ _ _ _ _ _ domain (template_binder_relevance_sort binder)
     typed_a typed_b atA compared). subst accepted.
   pose proof (codomain := inversion_Prod_codom sortedH).
   pose proof (type_agreement := conv_subst0 (wfΣ := wfΣ) codomain typed_b typed_a
     (cumul_Sym typing Σ Γ Conv _ _ _ atA)).
   pose proof (tail_right' := template_argument_types_convert wfΣ type_agreement tail_right).
   rw -erasedB -(trans_subst B [a] 0) in computed.
   exact (ih Γ (subst0 [a] B) l' answer tail_left tail_right' pairs computed).
Qed.
End DeclaredArgumentAgreement.

End TemplateConversionGlobalAgreement.


Module TemplateConversionRecursivePositive.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionRecursivePositive.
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
  TemplateElaborationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive.
Lemma template_compare_list_positive_trace {X} (check : X -> X -> option bool) xs ys
 (computed : template_compare_list check xs ys = Some true) :
 All2 (fun x y => check x y = Some true) xs ys.
Proof.
 revert ys computed. induction xs as [|x xs ih]; intros [|y ys] computed;
   cbn [template_compare_list] in computed; try discriminate.
 - constructor.
 - destruct (check x y) as [b|] eqn:checked; [|discriminate].
   destruct b; [|discriminate]. constructor; [exact checked|now apply ih].
Qed.
Lemma template_compare_block_positive_trace compare_type compare_body ds es
 (computed : template_compare_block compare_type compare_body
   (map template_erased_definition ds) (map template_erased_definition es) = Some true) :
 All2 (fun d e => compare_type (trans d.(dtype)) (trans e.(dtype)) = Some true) ds es *
 All2 (fun d e => compare_body (template_erased_definition d) (trans d.(dbody)) (trans e.(dbody)) = Some true) ds es.
Proof.
 unfold template_compare_block in computed. rw !template_compare_list_map in computed.
 cbn [template_erased_definition] in computed.
 destruct (template_compare_list _ ds es) as [b|] eqn:types; [|discriminate].
 destruct b; [|discriminate]. split.
 - pose proof (pairs := template_compare_list_positive_trace _ _ _ types).
   eapply All2_impl; [exact pairs|]. intros d e pair.
   change ((if Nat.eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance) then compare_type (trans d.(dtype)) (trans e.(dtype)) else Some false) = Some true) in pair.
   destruct (Nat.eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)); [exact pair|discriminate].
 - exact (template_compare_list_positive_trace _ _ _ computed).
Qed.
End TemplateConversionRecursivePositive.


Module TemplateConversionHeadAgreement.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionHeadAgreement.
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
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionArgumentTypes
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionArgumentTypes
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionSimulations.TemplateConversionReadiness
  MetaRocq.LazyLegacy.TemplateConversionSimulationsFuel.TemplateConversionReadiness.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionGlobalPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionGlobalPositive.
Import PCUICSubstCongr.
Inductive template_declarative_head_agree {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ : term -> term -> Type :=
| tdha_neutral t u : declarative_neutral_agree Σ Γ t u -> template_declarative_head_agree Σ Γ t u
| tdha_ind ind u v args other :
 cmp_universe_instance (compare_universe Σ Conv) u v ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_declarative_head_agree Σ Γ (tInd ind u args) (tInd ind v other)
| tdha_constructor ind k u v args other :
 cmp_universe_instance (compare_universe Σ Conv) u v ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_declarative_head_agree Σ Γ (tConstruct ind k u args) (tConstruct ind k v other).
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionGlobalAgreement
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionGlobalAgreement.
End TemplateConversionHeadAgreement.


Module TemplateConversionRecordTelescope.
Import MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionRecordTelescope.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICCtxInst PCUICGlobalEnv
  PCUICAnnotatedProjection.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionCase
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionCaseTelescope
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionCaseTelescope
  PCUICConversionCongruence.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section RecordWalk.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Context {Γ ind md id cd inst args t u rawmd rawid}
 (declared : declared_constructor Σ (ind, 0) md id cd) (record : eta_record id = true)
 (left : typing Σ Γ t (tInd ind inst args)) (right : typing Σ Γ u (tInd ind inst args))
 (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid).
Local Abbreviation walk x y :=
 (template_compare_telescope (compare (trans_local Γ)) []
   (template_constructor_telescope ind inst rawmd
     (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
       (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd))
   (map trans args ++ template_record_projections ind rawmd.(Ast.Env.ind_npars) rawid.(Ast.Env.ind_projs) x)
   (map trans args ++ template_record_projections ind rawmd.(Ast.Env.ind_npars) rawid.(Ast.Env.ind_projs) y)).
Lemma template_record_walk_trans :
 walk (trans t) (trans u) =
 template_compare_telescope (compare (trans_local Γ)) [] (trans_local (List.rev (cstr_telescope ind md cd inst)))
   (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args t))
   (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args u)).
Proof.
 rw (template_constructor_telescope_trans (Σ := Σ) ind md cd rawmd inst block
   (annotated_scrutinee_instance (proj1 declared) left)).
 rw !map_app !(template_record_projections_trans ind md id rawmd rawid inst args _ _ _ _ _ block body).
 reflexivity.
Qed.
Theorem template_record_walk_sound
 (terms : forall Γ A s r t u,
   typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
   compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u A ∥)
 (computed : walk (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u (tInd ind inst args) ∥.
Proof.
 rw template_record_walk_trans in computed.
 apply (record_eta_conversion_walk (sq wfΣ) declared record (sq left) (sq right)).
 exact (template_compare_telescope_sound wfΣ compare terms Γ _ _ _
   (record_eta_telescope_wf (sq wfΣ) declared (sq left))
   (record_eta_walk (sq wfΣ) declared record (sq left))
   (record_eta_walk (sq wfΣ) declared record (sq right)) computed).
Qed.
Theorem template_record_walk_complete answer
 (complete : forall Γ A s r t u answer,
   typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true)
 (converted : cumulSpec0 typing Σ Γ Conv t u (tInd ind inst args))
 (computed : walk (trans t) (trans u) = Some answer) : answer = true.
Proof.
 rw template_record_walk_trans in computed.
 destruct (record_eta_conversion_walk_inverse (sq wfΣ) declared record (sq left) (sq right) (sq converted))
   as [related].
 exact (template_compare_telescope_complete wfΣ compare complete Γ _ _ _ answer
   (record_eta_telescope_wf (sq wfΣ) declared (sq left))
   (cumul_ctx_inst_impl related (fun _ _ _ d => d.1)) computed).
Qed.
End RecordWalk.

End TemplateConversionRecordTelescope.

Export MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionPositive
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionAgreement
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionAgreement
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionCaseTelescope
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionCaseTelescope
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionCasePositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionCasePositive
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionSingleton
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionSingleton
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionCaseSimulation
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionCaseSimulation
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionArgumentTypes
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionArgumentTypes
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionGlobalPositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionGlobalPositive
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionGlobalAgreement
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionGlobalAgreement
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionRecursivePositive
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionRecursivePositive
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionHeadAgreement
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionHeadAgreement
  MetaRocq.SafeChecker.TemplateConversionAgreements.TemplateConversionRecordTelescope
  MetaRocq.LazyLegacy.TemplateConversionAgreementsFuel.TemplateConversionRecordTelescope.
