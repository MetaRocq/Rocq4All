(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Recursion.Specification Require Export RecursionHelpers.
Import PCUICEnvironment.

(** Compare acceptance of typed candidate constructors along declaration
    translation. The arity environment has no constructors, so its formation
    does not assume that the candidate passes positivity. [Property1] rules
    out malformed inductive application heads via type-constructor agreement. *)
Definition template_positivity_coincides {cf : checker_flags} {gc : GuardChecker}
    (pc : pcuic_positivity_checker)
    (check_template : template_positivity_checker) : Prop :=
  let _ : PositivityCriterion := constructor_positivity_criterion_of_bool pc in
  forall Σ template_Σ kn mib template_mib i component j ctor,
    let checking_Σ := arities_env (Σ.1, mib.(ind_universes)) kn mib in
    trans_global Σ = Some template_Σ ->
    trans_minductive_body kn mib = Some template_mib ->
    nth_error mib.(ind_bodies) i = Some component ->
    nth_error component.(ind_ctors) j = Some ctor ->
    wf checking_Σ ->
    Property1 checking_Σ ->
    welltyped checking_Σ [] ctor.(cstr_type) ->
    check_template template_Σ kn template_mib i
      (trans_constructor_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
        (abstract_ind_instance mib) ctor) = true <->
    pc Σ kn mib i ctor.(cstr_type) = true.
