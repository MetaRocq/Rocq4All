(* Distributed under the terms of the MIT license. *)
(** * WP-INT: the value-level driver instantiated with the eager engine

    [ValueDriverVerdict] applied to [ValueEager.EagerValueM] (the module
    ascribed as [EagerValueM_check : VALUE_ENGINE]).  The concrete
    theorems [VDE.template_direct_acceptance_sound_value] and
    [VDE.template_direct_verdict_value] have no [L.*] parameter left;
    their assumptions are those of the term-level
    [TemplateConversionCompleteness.template_direct_verdict] (see
    [lazy/gates/WP-INT.md]). *)
From MetaRocq.Lazy Require Import ValueSpec ValueEager ValueDriverVerdict.

Module VDE := ValueDriverVerdict EagerValueM.
