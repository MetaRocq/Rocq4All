(* Distributed under the terms of the MIT license. *)
(** * Legacy part of [MetaRocq.SafeChecker.TemplateAnnotationSearch]

    The definitions and proofs of [TemplateAnnotationSearch] (as of e4636bf62, the base of
    lv-lazy-pr) that unified-roundtrip-port removed and that [lazy/] still uses,
    directly or through each other, and nothing else: every command below is the
    e4636bf62 text in its original order, inside its original modules and
    sections, adapted only to the guard checker being a class parameter
    ([{gc : GuardChecker}], [{gcc : GuardCheckerCorrect}]).  The trimmed module
    is re-exported, so [TemplateAnnotationSearchFuel] is a superset of [TemplateAnnotationSearch];
    each reopened module first imports its trimmed namesake. *)
From MetaRocq.SafeChecker Require Import PCUICEqualityDec PCUICCaseParameters.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICConversionBoundary
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICWfUniverses PCUICCtxInst
  PCUICSubstitution PCUICSubslet PCUICEquality PCUICCases PCUICAnnotatedProjection PCUICGlobalEnv.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique PCUICConversionChain.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICLiftSubst PCUICContextSubst.
From MetaRocq.PCUIC Require Import PCUICSize.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp
  PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalInjectivity PCUICNormalCertificate PCUICComputationalNormalComparison.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICSafeConversionComplete
  PCUICCertifiedHeadExposure
  PCUICGlobalTelescopeClosure TemplateBidirectional TemplateCaseTyping TemplateRecursiveTyping PCUICCacheArguments.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require Export TemplateAnnotationSearch.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Close Scope levels_scope.
(** Retain the typings already supplied by a dependent argument walk. *)
(** ** Certificates for arguments already checked

    [ctx_inst] types every argument, so each one HAS a type; but the type is
    inside the derivation, which is a proposition here, so it cannot be read
    out.  The type is read from syntax by [principal_type] instead, and the
    derivation only justifies the reading.  [All] over the arguments is data,
    so the squash distributes over it. *)
Definition argument_certificates_typed {cf : checker_flags} {gc : GuardChecker} {Σ Γ args Δ}
    (typed : ctx_inst (typing Σ) Γ args Δ) :
    All (fun a => ∑ A : term, typing Σ Γ a A) args.
Proof.
  induction typed.
  - constructor.
  - constructor; [now eexists|exact IHtyped].
  - exact IHtyped.
Defined.
(** Canonical variables are certified by lookup, without examining the types
    stored in their declarations. *)
Fixpoint variable_certificates {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    Γ (hwΓ : ∥ wf_local Σ Γ ∥) args :
    option (All (metadata_result (Σ := Σ) Γ) args).
Proof.
  destruct args as [|arg args]; [exact (Some All_nil)|].
  refine (match arg as a return option (All (metadata_result (Σ := Σ) Γ) (a :: args)) with
    | tRel n => _ | _ => None end).
  refine (from_some (nth_error Γ n) _). intros d lookup.
  destruct (@variable_certificates cf _ Σ Γ hwΓ args) as [tail|]; [|exact None].
  refine (Some _). constructor; [|exact tail].
  exists (lift0 (S n) d.(decl_type)). sq. now eapply type_Rel.
Defined.
