(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.

(** * Consistency

    REVIEW SURFACE.  The statement proved, in [Consistency.v], for every model
    of the set theory [SetTheory.IZFU]: in a well-formed environment, there is
    no closed proof of [forall P : SProp, P] (resp. [forall P : Prop, P] when
    the propositional sort is [Prop]).

    The environment may declare inductive types that are variants (see
    [only_variants]) but no axioms (constants without a body).  As a
    corollary, no closed term inhabits a declared inductive type without
    constructors, in any sort. *)

Definition no_axioms (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with ConstantDecl cb => cb.(cst_body) <> None | InductiveDecl _ => True end)
    Σ.(declarations).

(** Inductive blocks that are variants: no constructor argument or index
    mentions the block, so no type is recursive and no two types of a block
    refer to each other, there are no primitive projections, and no block is
    [Finite], so that no fixpoint is well formed. *)
Definition variant_ctor (kn : kername) (cdecl : constructor_body) : Prop :=
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
    cdecl.(cstr_args) /\
  forallb (no_ind_occ kn) cdecl.(cstr_indices).

Definition variant_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  mdecl.(ind_finite) <> Finite /\
  Forall (fun idecl => idecl.(ind_projs) = [] /\ Forall (variant_ctor kn) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition only_variants (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with InductiveDecl mdecl => variant_decl d.1 mdecl | ConstantDecl _ => True end)
    Σ.(declarations).

Module Type ConsistencySig.

  Axiom sprop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext sprop_checker_flags Σ -> only_variants Σ.1 -> no_axioms Σ.1 ->
    @typing sprop_checker_flags Σ []
      t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
    False.

  Axiom prop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext prop_checker_flags Σ -> only_variants Σ.1 -> no_axioms Σ.1 ->
    @typing prop_checker_flags Σ []
      t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
    False.

  Axiom empty_inductive : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
    wf_ext Σ -> only_variants Σ.1 -> no_axioms Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    Σ ;;; [] |- t : tInd ind u args -> False.

End ConsistencySig.
