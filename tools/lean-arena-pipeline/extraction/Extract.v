(** Extraction of the Template checker to OCaml.

    Primitive integers, floats, strings and arrays are realized by the Rocq
    kernel's own implementations, so the extracted code links against
    [rocq-runtime.kernel]. *)
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import TemplateIndCheck
  TemplateConversion TemplateConversionTwoContexts
  TemplateDirectInductiveCheck TemplateDirectKernelEnvironment TemplateDirectUnguardedGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString ExtrOCamlPArray.
Set Warnings "-extraction-opaque-accessed,-extraction-logical-axiom,-extraction-reserved-identifier".
Extraction Language OCaml.
Set Extraction Output Directory "out".
From MetaRocq.Common Require Import config Universes.
(** The bounded checker runs at [unguarded_sprop_checker_flags], whose kernel
    has no guard condition ([guard_mode := GuardNone]): its guard decision is
    the kernel's own, [guard_dec], and its soundness theorem covers the run.
    The recovery-free direct checker runs at the same flags with the oracle
    [direct_unguarded_guard] (the syntactic restrictions [wf_fixpoint] and
    [wf_cofixpoint], no guard), whose specification at [GuardNone] is
    [direct_unguarded_guard_spec]. *)
Definition unguarded_res_guard (Σ : global_env_ext) kind Γ ds :
  {@guard (@guard_checking unguarded_sprop_checker_flags) kind Σ Γ ds} +
  {~ @guard (@guard_checking unguarded_sprop_checker_flags) kind Σ Γ ds} :=
  @guard_dec unguarded_sprop_checker_flags kind Σ Γ ds.

(** Besides the checkers, the direct partial comparator with the translation
    the conversion hook feeds it, the universe constructors the plugin's quoter
    builds values with, and the checker flags it runs under. *)
Separate Extraction check_template_kernel_environment direct_unguarded_guard
  check_template_environment_bounded unguarded_res_guard
  config.sprop_checker_flags config.unguarded_sprop_checker_flags
  Universes.Universe.of_level Universes.Universe.succ Universes.Universe.from_kernel_repr
  Universes.LevelSetProp.of_list Universes.UContext.make Universes.UContext.make'
  Universes.AUContext.make Universes.UnivConstraint.make
  Universes.UnivConstraintSet.add Universes.UnivConstraintSet.empty Universes.Sort.type0
  isconv_template_split infer_template_conversion_split template_constraint_universes
  PCUICToTemplate.trans_local PCUICToTemplate.trans_global_decls.
