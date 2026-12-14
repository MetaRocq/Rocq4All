(* Distributed under the terms of the MIT license. *)
(** Acceptance of generated eliminators by an obligation-free guard. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.Recursion.Specification Require Export RecursionHelpers.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators Require Import
  PCUICUniformParameters.
Import PCUICEnvironment.

Section Specification.
Context {cf : checker_flags} {gc : GuardChecker}.
Context (pc : pcuic_positivity_checker).
Local Instance eliminator_positivity_criterion : PositivityCriterion := constructor_positivity_criterion_of_bool pc.
Context (generate_body : pcuic_eliminator_generator).
Let wf_inductive (Σ : global_env_ext) mind mib :=
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) mind mib.

Class GuardAcceptsEliminators := {
  eliminator_guard_no_obligations : forall Σ defs, guard_obligations Σ defs = [];
  eliminator_guard_accepts : forall (Σ : global_env_ext) mib ind u s defs,
    (* environment *)
    wf Σ ->
    lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
    (* inductive *)
    wf_inductive Σ ind.(inductive_mind) mib ->
    (* Temporary arity declarations cannot supply eliminators. *)
    All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
    (* syntax restrictions *)
    parameters_without_lets 0 (List.rev mib.(ind_params)) = true ->
    indices_without_lets mib = true ->
    (* generated eliminator and its fixpoint *)
    generate_body mib ind u s = Some (tFix defs ind.(inductive_ind)) ->
    fix_guard Σ [] defs
}.

End Specification.
