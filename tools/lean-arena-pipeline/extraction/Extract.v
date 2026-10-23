(** Extraction of the Template checker to OCaml.

    Primitive integers, floats, strings and arrays are realized by the Rocq
    kernel's own implementations, so the extracted code links against
    [rocq-runtime.kernel]. *)
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec PCUICStructuralGuard.
From MetaRocq.SafeChecker Require Import TemplateIndCheck PCUICUncheckedGuard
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
(** The guard checker is a parameter, as [checker_flags].  The direct
    checker runs at [accept_all_guard] with the Template guard
    [direct_unguarded_template_guard] (the syntactic restrictions
    [wf_fixpoint] and [wf_cofixpoint], no guard), whose specification is
    [direct_unguarded_guard_spec].  The bounded checker runs at
    [accept_all_guard] with [liberal_res_guard] or at the structural guard
    [structural_guard_checker] with [structural_res_guard], which the drivers
    select ([METALEAN_GUARD]). *)
Definition liberal_res_guard (Σ : global_env_ext) kind Γ ds :
  {@guard accept_all_guard kind Σ Γ ds} + {~ @guard accept_all_guard kind Σ Γ ds} :=
  left I.

Definition structural_res_guard (Σ : global_env_ext) kind Γ ds :
  {@guard structural_guard_checker kind Σ Γ ds} + {~ @guard structural_guard_checker kind Σ Γ ds} :=
  structural_guard_dec kind Σ Γ ds.

(** Besides the checkers, the direct partial comparator with the translation
    the conversion hook feeds it, the universe constructors the plugin's quoter
    builds values with, and the checker flags it runs under. *)
Separate Extraction check_template_kernel_environment direct_unguarded_template_guard
  check_template_environment_bounded accept_all_guard structural_guard_checker
  liberal_res_guard structural_res_guard
  config.sprop_checker_flags
  Universes.Universe.of_level Universes.Universe.succ Universes.Universe.from_kernel_repr
  Universes.LevelSetProp.of_list Universes.UContext.make Universes.UContext.make'
  Universes.AUContext.make Universes.UnivConstraint.make
  Universes.UnivConstraintSet.add Universes.UnivConstraintSet.empty Universes.Sort.type0
  isconv_template_split infer_template_conversion_split template_constraint_universes
  PCUICToTemplate.trans_local PCUICToTemplate.trans_global_decls.
