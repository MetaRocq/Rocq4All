(* Distributed under the terms of the MIT license. *)
(** * Readers of the indexed staged environment

    [TemplateFenv.sfenv] is the staged environment of an inductive block
    over the indexed environment: the completed declarations as an [fenv]
    and at most one pending signature. This file gives the inductive
    checker its readers over [sfenv] and states each against the list
    reader on [se_list se] (the staged declarations [se] stands for), under
    [fenv_built (se_env se)].  The two base readers, [se_view_lookup] (the
    completed view, pending names hidden, is
    [template_lookup (staged_completed_view (se_list se))]) and
    [se_fast_signature] (is [staged_signature (se_list se)]), live in
    [TemplateDirectConversionModel], where [old_engine]'s staged model
    [se_split_model] reads them; this file adds
    - [se_direct_signatures se] is the signature backend of the constructor
      checks; its contract is transported from
      [staged_direct_environment_contract].

    Deviation from the kernel: none in substance. Rocq's kernel adds the
    block's arities to the environment ([Environ.push_rel_context] of the
    arities plus [add_mind] after checking) and reads globals through its
    maps; here the pending block is one extra slot in front of the map. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateStaged TemplateFenv TemplateDirectConversionModel.
Set Default Goal Selector "!".

(** [se_view_lookup] and [se_fast_signature] (with their [_spec] lemmas)
    are in [TemplateDirectConversionModel]: [old_engine]'s staged model,
    [se_split_model], reads them. *)

(** ** The signature backend of the constructor checks *)

Definition se_direct_signatures (se : sfenv)
  : direct_signature_backend (staged_completed_view (se_list se)) := {|
  direct_signature_lookup := se_fast_signature se;
  direct_signature_read := se_view_lookup se
|}.

Definition se_direct_environment_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) (se : sfenv) (built : fenv_built se.(se_env))
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) (se_list se)) :
  direct_environment_contract Σ (staged_completed_view (se_list se)) (se_direct_signatures se).
Proof.
  destruct (staged_direct_environment_contract wfΣ (se_list se) translated)
    as [view reflection forward backward _].
  constructor.
  - exact view.
  - exact reflection.
  - intros ind md id declared. cbn [direct_signature_lookup se_direct_signatures].
    rewrite se_fast_signature_spec by exact built. exact (forward ind md id declared).
  - intros ind sm sb found. cbn [direct_signature_lookup se_direct_signatures] in found.
    rewrite se_fast_signature_spec in found by exact built. exact (backward ind sm sb found).
  - intros kn. cbn [direct_signature_read se_direct_signatures].
    now apply se_view_lookup_spec.
Qed.

(** [staged_direct_check_model] over an arbitrary signature backend of the
    staged view and an arbitrary staged conversion model, given their
    contracts (for instance [se_direct_signatures] and [se_split_model]). *)
Definition staged_check_model_with {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) ds
    (signatures : direct_signature_backend (staged_completed_view ds))
    (contract : direct_environment_contract Σ (staged_completed_view ds) signatures)
    (smodel : staged_conversion_model ds)
    (mcontract : direct_conversion_contract Σ (staged_completed_view ds) (smodel (template_universes Σ)))
    : direct_check_model Σ := {|
  direct_model_environment := wfΣ;
  direct_model_injectivity := hInj;
  direct_model_retro := retro;
  direct_model_normalization := hNorm;
  direct_model_comparison := hComparison;
  direct_model_declarations := staged_completed_view ds;
  direct_model_signatures := signatures;
  direct_model_backend := smodel (template_universes Σ);
  direct_model_translation := contract;
  direct_model_conversion := mcontract
|}.
