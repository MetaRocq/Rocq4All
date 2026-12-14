From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Recover the typed canonical inputs and formation callback for the nested
    checker from the existing direct constructor checks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityTypedCorrectness TemplateDirectKernelCore
 TemplateConversionFoundations TemplateNestedPositivity TemplateNestedPositivityRawSoundness
 TemplateDirectBlockPositivity TemplateDirectBlockConstructors TemplateDirectConstructorCheck
 TemplateDirectInductiveSorts TemplateIndCheck PCUICConstructorType PCUICTelescopeType PCUICNestedPositivityConstructorShape
 TemplateNestedInductiveCheck TemplateNestedPositivityLinks.
From Partial Require Import Util Partial.
Import TemplateConversionEnvironment.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma direct_nested_constructor_evidence_list {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 (Σ:global_env_ext) kn md i body raws datas (wfAr:wf(arities_env Σ kn md))
 (relevant:isSortRel body.(ind_sort) body.(ind_relevance))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raws datas) :
 ∑ cds,
   on_constructors (lift_typing typing) Σ kn md i body body.(ind_indices) cds
     (map (fun cd=>assumption_sorts cd.(cstr_args)) cds) *
   All2 (direct_constructor_encoding kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) cds datas *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md)) raws cds.
Proof.
 induction evidence as [|raw data raws datas head tail [cds [[formed encoded] readback]]].
 - exists []. repeat split; constructor.
 - exists (constructor_source _ _ _ _ _ _ _ _ _ _ head :: cds). repeat split.
   + constructor; [|exact formed].
     exact (direct_evidence_on_nested_constructor Σ kn md #|md.(ind_bodies)| i body raw data wfAr head relevant).
   + constructor; [apply direct_constructor_encoding_evidence|exact encoded].
   + constructor; [exact (constructor_source_readback _ _ _ _ _ _ _ _ _ _ head)|exact readback].
Qed.
