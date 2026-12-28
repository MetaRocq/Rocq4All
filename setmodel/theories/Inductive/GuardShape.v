(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICGuardDepth.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.

(** * The structural guard proof

    This certificate identifies the typing obligations used by the
    structural proof and rules out cofixpoints. The generic requirements
    for interpreting fixpoints are in [SetModelGuardSpecification]. *)
Class GuardShape {gc : GuardChecker} : Prop := {
  gsh_obligations : forall (Σ : global_env_ext) mfix,
    guard_obligations Σ mfix = FixShape.fix_obligation_list Σ mfix ;
  gsh_depth : forall (Σ : global_env_ext) d,
    PCUICGuardDepth.def_depth d <= guard_depth Σ d ;
  gsh_cofix : forall (Σ : global_env_ext) Γ mfix, cofix_guard Σ Γ mfix -> False }.
