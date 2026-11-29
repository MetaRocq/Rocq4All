(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityLinks
  TemplateUniformityPrimitives.
From Partial Require Import Util Partial PFix.

(** Compare acceptance of whole blocks. The callback observes the translated
    environment prefix and the block with its completed constructor lists. *)
Definition template_positivity_coincides
    (pc : PositivityCriterion) (check_template : nested_positivity_check) : Prop :=
  forall (Σ : global_env_ext) template_declarations kn mib template_mib,
    trans_global_decls Σ.1.(declarations) = Some template_declarations ->
    trans_minductive_body kn mib = Some template_mib ->
    check_template template_declarations (nested_positivity_environment_of Σ.1)
      kn template_mib ↦ true <->
    ∥ @positive_inductive pc Σ kn mib ∥.
