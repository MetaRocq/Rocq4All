(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.

(** * Consistency

    REVIEW SURFACE.  The statement proved, in [Consistency.v], for every model
    of the set theory [SetTheory.IZFU]: in a well-formed environment, there is
    no closed proof of [forall P : SProp, P] (resp. [forall P : Prop, P] when
    the propositional sort is [Prop]).

    This first milestone restricts the environment to definitions: no
    inductive types and no axioms (constants without a body). *)

Definition no_inductives (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with InductiveDecl _ => False | ConstantDecl _ => True end)
    Σ.(declarations).

Definition no_axioms (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with ConstantDecl cb => cb.(cst_body) <> None | InductiveDecl _ => True end)
    Σ.(declarations).

Module Type ConsistencySig.

  Axiom sprop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext sprop_checker_flags Σ -> no_inductives Σ.1 -> no_axioms Σ.1 ->
    @typing sprop_checker_flags Σ []
      t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
    False.

  Axiom prop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext prop_checker_flags Σ -> no_inductives Σ.1 -> no_axioms Σ.1 ->
    @typing prop_checker_flags Σ []
      t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
    False.

End ConsistencySig.
