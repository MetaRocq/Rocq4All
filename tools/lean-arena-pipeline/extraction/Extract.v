(** Extraction of the Template checker to OCaml.

    Primitive integers, floats, strings and arrays are realized by the Rocq
    kernel's own implementations, so the extracted code links against
    [rocq-runtime.kernel]. *)
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec PCUICGuardCondition
  PCUICGuardCheckingCorrect.
From MetaRocq.SafeChecker Require Import TemplateIndCheck
  TemplateConversion TemplateConversionTwoContexts
  TemplateDirectInductiveCheck TemplateGuardChecking TemplateDirectKernelEnvironment
  TemplateDirectUnguardedGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString ExtrOCamlPArray.
Set Warnings "-extraction-opaque-accessed,-extraction-logical-axiom,-extraction-reserved-identifier".
Extraction Language OCaml.
Set Extraction Output Directory "out".
From MetaRocq.Common Require Import config Universes.
(** The checkers run at [unguarded_sprop_checker_flags] with the guard
    [guard_checking] these flags select, the kernel without a guard condition
    ([guard_mode := GuardNone]).  The bounded checker's guard decision is the
    kernel's own, [guard_dec], and its soundness theorem covers the run.  The
    recovery-free direct checker runs the Template guard
    [direct_unguarded_template_guard] (the syntactic restrictions
    [wf_fixpoint] and [wf_cofixpoint], no guard), whose specification at
    [GuardNone] is [direct_unguarded_guard_spec]. *)
Definition unguarded_guard_checker : GuardChecker :=
  @guard_checking unguarded_sprop_checker_flags.

(* Its laws: the transport fields of [GuardCheckerCorrect] are informative,
   so the bounded checker takes them as an argument. *)
Definition unguarded_guard_checker_correct : @GuardCheckerCorrect unguarded_sprop_checker_flags unguarded_guard_checker :=
  @guard_checking_correct unguarded_sprop_checker_flags.

Definition unguarded_res_guard (Σ : global_env_ext) kind Γ ds :
  {@guard unguarded_guard_checker kind Σ Γ ds} +
  {~ @guard unguarded_guard_checker kind Σ Γ ds} :=
  @guard_dec unguarded_sprop_checker_flags kind Σ Γ ds.

(** Besides the checkers, the direct partial comparator with the translation
    the conversion hook feeds it, the universe constructors the plugin's quoter
    builds values with, and the checker flags it runs under. *)
Separate Extraction check_template_kernel_environment direct_unguarded_template_guard
  check_template_environment_bounded unguarded_guard_checker unguarded_guard_checker_correct
  unguarded_res_guard
  config.sprop_checker_flags config.unguarded_sprop_checker_flags
  Universes.Universe.of_level Universes.Universe.succ Universes.Universe.from_kernel_repr
  Universes.LevelSetProp.of_list Universes.UContext.make Universes.UContext.make'
  Universes.AUContext.make Universes.UnivConstraint.make
  Universes.UnivConstraintSet.add Universes.UnivConstraintSet.empty Universes.Sort.type0
  isconv_template_split infer_template_conversion_split template_constraint_universes
  PCUICToTemplate.trans_local PCUICToTemplate.trans_global_decls.
