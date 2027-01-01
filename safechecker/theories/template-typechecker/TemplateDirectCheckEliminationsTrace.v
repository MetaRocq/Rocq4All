From MetaRocq.SafeChecker Require Import TemplateDirectCheckEliminations .
From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes Reflect.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICEquality PCUICCases PCUICInstDef PCUICCtxInst PCUICContextSubst PCUICSubstitution PCUICCaseInstantiation PCUICConversionBoundary PCUICLiftSubst PCUICAnnotatedSpine PCUICWfUniverses PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICPrimitiveFree.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver PCUICContextSelfInstantiation PCUICUnivSubstitutionConv PCUICAlphaCase PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionAgreements TemplateBidirectional TemplateCaseTyping TemplateCheckCompleteness PCUICCaseParameters TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts TemplateAnnotationSearch TemplateConversionSimulations TemplateRecursiveTyping.
From Stdlib Require ssreflect ssrbool Lia.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICWeakeningTyp PCUICRenameTyp PCUICWeakeningEnvTyp.
From Partial Require Util Partial.
From Equations Require Equations.

(** * TemplateDirectCheckCaseShape *)
(** * Template case metadata checks *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes Reflect.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICEquality PCUICCases PCUICInstDef.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICConstructorObserver.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateConversionAgreements.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection
  PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction
  TemplateConversionSimulations TemplateCheckCompleteness TemplateAnnotationSearch TemplateDirectCheck
  TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts
  Util Partial.
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).


Lemma direct_projection_result_with_trace_sound Γ p c H s A
    (typed : Σ ⨾ Γ ⊢ c : H) (sorted : Σ ⨾ Γ ⊢ H : tSort s)
    (computed : direct_projection_result declarations p (trans c) (trans H) = Some A) :
  ∥ ∑ u pars sP T,
    ((source_surface_core H = tInd p.(proj_ind) u pars) *
      (Σ ⨾ Γ ⊢ tProj p u pars sP c : T)) *
    (trans T = A) ∥.
Proof.
  unfold direct_projection_result in computed.
  destruct (AstUtils.decompose_app (trans H)) as [head args] eqn:decomposed.
  destruct head; try discriminate.
  destruct (eqb ind p.(proj_ind) && Nat.eqb #|args| p.(proj_npars)) eqn:accepted;
    [|discriminate].
  move/andP: accepted=> [same count].
  apply eqb_eq in same. subst ind. apply Nat.eqb_eq in count.
  destruct (direct_projection_decl declarations p) as [rawpd|] eqn:lookup; [|discriminate].
  cbn [option_map] in computed. injection computed as <-.
  destruct (direct_projection_lookup translated _ _ lookup) as [md [id [cd [pd [declared <-]]]]].
  destruct (template_trans_inductive_inv wfΣ hInj hNorm sorted decomposed)
    as [pars [shape erased]].
  pose proof (typedI := typing_source_surface_core wfΣ hInj hNorm typed sorted).
  pose proof (sortedI := source_surface_core_typing_sort wfΣ hInj hNorm sorted).
  rw shape in typedI. destruct sortedI as [s' sortedI]. rw shape in sortedI.
  rw -erased length_map -(proj2 (proj2 declared)) in count.
  pose proof (parameters := typed_inductive_arguments wfΣ (proj1 (proj1 declared)) sortedI).
  rw (projection_parameter_telescope wfΣ declared u) in parameters.
  apply sq. exists u, pars, pd.(proj_sort)@[u], (subst0 (c :: List.rev pars) pd.(proj_type)@[u]).
  split; [split; [exact shape|]|].
  - exact (declared_projection_typing (wfΣ := wfΣ) declared typedI count parameters).
  - symmetry. rw -erased. apply direct_projection_type_trans.
Qed.



End Correctness.
