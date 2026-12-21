(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.

(** * Comparison-based positivity

    This certificate supplies the positivity evidence used by the
    comparison-based proof. The generic constructor telescope requirement
    is in [SetModelPositivitySpecification]. *)
Class PositivityShape {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} : Type := {
  psh_ctor : forall Σ kn md i body j cd,
    on_inductive (lift_typing typing) Σ kn md ->
    nth_error md.(ind_bodies) i = Some body ->
    nth_error body.(ind_ctors) j = Some cd ->
    comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type) }.
