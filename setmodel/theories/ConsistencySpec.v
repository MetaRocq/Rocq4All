(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect.

(** * Consistency

    REVIEW SURFACE.  The statement proved, in [Consistency.v], for every model
    of the set theory [SetTheory.IZFU]: in a well-formed environment, there is
    no closed proof of [forall P : SProp, P] (resp. [forall P : Prop, P] when
    the propositional sort is [Prop]).

    The environment may declare inductive types that are variants,
    recursive inductive types that are propositions, and recursive inductive
    types in [Type] whose recursive arguments are functions into the block
    at uniform parameters (see [only_supported]), but no fixpoints (no block
    is [Finite]) and no axioms (constants without a body).  As a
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

(** Inductive blocks whose types are all propositions may be recursive.  The
    [let]s of their constructors' arguments do not mention the block, there
    are no primitive projections, and no block is [Finite]. *)
Definition prop_block (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  mdecl.(ind_finite) <> Finite /\
  Forall (fun idecl =>
    idecl.(ind_projs) = [] /\ Sort.is_propositional idecl.(ind_sort) /\
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

(** The type [forall Δ, I pars idx] of a recursive argument of a constructor
    of a block [kn] in [Type], [k] arguments of the constructor before it.
    What each conjunct excludes:
    - [Δ] has no [let], and its products are into [Type] (as typing asks of
      products into a type of the block anyway);
    - a domain in [Δ] mentions the block (it is not strictly positive);
    - the conclusion is one of the block's types, at the block's own
      universe instance, with indices that do not mention the block (or the
      argument is not strictly positive);
    - non-uniform parameters: [pars] are the block's own parameters. *)
Fixpoint rec_concl_ok (kn : kername) (mdecl : mutual_inductive_body) (k : nat) (t : term) : bool :=
  match t with
  | tProd _ _ s2 A B =>
    negb (Sort.is_propositional s2) && no_ind_occ kn A && rec_concl_ok kn mdecl (S k) B
  | tInd ind u l =>
    (ind.(inductive_mind) == kn) && (ind.(inductive_ind) <? #|mdecl.(ind_bodies)|) &&
    (u == abstract_ind_instance mdecl) && forallb (no_ind_occ kn) l &&
    (firstn (context_assumptions mdecl.(ind_params)) l == to_extended_list_k mdecl.(ind_params) k)
  | _ => false
  end.

(** The arguments [T] of a constructor of a block [kn] in [Type], outermost
    first, [k] arguments of the constructor before them, [recs] the de Bruijn
    indices of the recursive arguments among those: an argument that
    mentions the block is recursive, of the shape above, and no later
    argument mentions it (this excludes arguments depending on an earlier
    recursive argument). *)
Fixpoint rec_args_ok (kn : kername) (mdecl : mutual_inductive_body) (recs : list nat) (k : nat)
    (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    forallb (fun i => noccur_between i 1 d.(decl_type) &&
                      option_default (noccur_between i 1) d.(decl_body) true) recs &&
    let isrec := match d.(decl_body) with
                 | None => negb (no_ind_occ kn d.(decl_type))
                 | Some _ => false
                 end in
    (negb isrec || rec_concl_ok kn mdecl k d.(decl_type)) &&
    rec_args_ok kn mdecl (if isrec then 0 :: map S recs else map S recs) (S k) T
  end.

(** Inductive blocks whose types are all in the same universe of [Type]
    (which excludes blocks of types in different universes) may be
    recursive when their recursive arguments are as above.  The [let]s of
    their constructors' arguments do not mention the block, there are no
    primitive projections, and no block is [Finite]. *)
Definition rel_block (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  mdecl.(ind_finite) <> Finite /\
  Forall (fun idecl =>
    idecl.(ind_projs) = [] /\ Sort.is_propositional idecl.(ind_sort) = false /\
    Forall (fun idecl' => idecl'.(ind_sort) = idecl.(ind_sort)) mdecl.(ind_bodies) /\
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args) /\
                         rec_args_ok kn mdecl [] 0 (List.rev cdecl.(cstr_args))) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition supported_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  variant_decl kn mdecl \/ prop_block kn mdecl \/ rel_block kn mdecl.

Definition only_supported (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with InductiveDecl mdecl => supported_decl d.1 mdecl | ConstantDecl _ => True end)
    Σ.(declarations).

Module Type ConsistencySig.

  Axiom sprop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext sprop_checker_flags Σ -> only_supported Σ.1 -> no_axioms Σ.1 ->
    @typing sprop_checker_flags Σ []
      t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
    False.

  Axiom prop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext prop_checker_flags Σ -> only_supported Σ.1 -> no_axioms Σ.1 ->
    @typing prop_checker_flags Σ []
      t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
    False.

  Axiom empty_inductive : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
    wf_ext Σ -> only_supported Σ.1 -> no_axioms Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    Σ ;;; [] |- t : tInd ind u args -> False.

End ConsistencySig.
