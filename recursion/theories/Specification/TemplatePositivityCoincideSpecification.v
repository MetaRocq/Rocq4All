(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Recursion.Specification Require Export RecursionHelpers.
Import PCUICEnvironment.

(** Compare positivity for a block whose constructor types have been
    checked in the staged arity environment. *)
Definition template_positivity_coincides {cf : checker_flags} {gc : GuardChecker}
    (pc : PositivityCriterion)
    (check_template : template_positivity_checker) : Type :=
  let _ : PositivityCriterion := pc in
  forall Σ template_Σ kn mib template_mib,
    let checking_Σ := arities_env (Σ.1, mib.(ind_universes)) kn mib in
    trans_global Σ = Some template_Σ ->
    trans_minductive_body kn mib = Some template_mib ->
    wf checking_Σ ->
    Property1 checking_Σ ->
    (forall i component j ctor,
      nth_error mib.(ind_bodies) i = Some component ->
      nth_error component.(ind_ctors) j = Some ctor ->
      welltyped checking_Σ [] ctor.(cstr_type)) ->
    reflectT (@positive_inductive pc Σ kn mib)
      (check_template template_Σ kn template_mib).
