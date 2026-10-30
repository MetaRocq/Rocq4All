(* Distributed under the terms of the MIT license. *)
(** * Legacy part of [MetaRocq.SafeChecker.TemplateMetadataCompleteness]

    The definitions and proofs of [TemplateMetadataCompleteness] (as of e4636bf62, the base of
    lv-lazy-pr) that unified-roundtrip-port removed and that [lazy/] still uses,
    directly or through each other, and nothing else: every command below is the
    e4636bf62 text in its original order, inside its original modules and
    sections, adapted only to the guard checker being a class parameter
    ([{gc : GuardChecker}], [{gcc : GuardCheckerCorrect}]).  The trimmed module
    is re-exported, so [TemplateMetadataCompletenessFuel] is a superset of [TemplateMetadataCompleteness];
    each reopened module first imports its trimmed namesake. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst
  PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICAnnotatedProjection PCUICWfUniverses PCUICEquality PCUICCases PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalForms.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional
  TemplateAnnotationSearch
  TemplateAnnotationCompleteness.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require Export TemplateMetadataCompleteness.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Lemma from_some_success {X Y : Type} reading next (value : X)
    (found : reading = Some value)
    (complete : forall proof, {result : Y & next value proof = Some result}) :
    {result : Y & from_some reading next = Some result}.
Proof.
  destruct reading as [present|]; [|discriminate found].
  injection found as equal. subst present. exact (complete eq_refl).
Qed.
