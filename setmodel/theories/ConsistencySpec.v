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
    at uniform parameters (see [only_supported]), but no axioms (constants
    without a body).  Two features of the kernel are excluded
    ([plain_decl]): positivity that needs reducing a constructor argument's
    type, and large elimination of a strict proposition with data fields
    determined by its indices.  All of them may be [Finite], so fixpoints over them
    are allowed, including fixpoints into [Type] over a recursive
    proposition with singleton elimination (the recursion of [Acc_rect]).
    As a corollary, no closed term inhabits a declared inductive type
    without constructors, in any sort.

    The statement depends on the guard condition of fixpoints: it is about
    the recursor-shaped guard, that is, the obligations [guard_obligations]
    that [type_Fix] asks of a block of fixpoints are those of
    [PCUICFixShape] ([guard_obligations_spec]), where the body of every
    definition is a minor premise of the recursor of the inductive type it
    recurses on. *)

Definition no_axioms (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with ConstantDecl cb => cb.(cst_body) <> None | InductiveDecl _ => True end)
    Σ.(declarations).

(** Inductive blocks that are variants: no constructor argument or index
    mentions the block, so no type is recursive and no two types of a block
    refer to each other.  They may be records with primitive projections. *)
Definition variant_ctor (kn : kername) (cdecl : constructor_body) : Prop :=
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
    cdecl.(cstr_args) /\
  forallb (no_ind_occ kn) cdecl.(cstr_indices).

Definition variant_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl => Forall (variant_ctor kn) idecl.(ind_ctors)) mdecl.(ind_bodies).

(** Inductive blocks whose types are all propositions may be recursive.  The
    [let]s of their constructors' arguments do not mention the block.  They
    may be [Finite], and recursion with an informative motive over them (as
    [Acc_rect] over [Acc]) is covered.  They may be records with primitive
    projections. *)
Definition prop_block (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) /\
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

(** The type [forall Δ, I pars idx] of a recursive argument of a constructor
    of a block in [Type], [k] arguments of the constructor before it, where
    [I] is one of the block's types (strict positivity says so, and that
    nothing else in it mentions the block).  What each conjunct excludes:
    - [Δ] has no [let];
    - non-uniform parameters: [pars] are the block's own parameters. *)
Fixpoint rec_concl_ok (kn : kername) (mdecl : mutual_inductive_body) (k : nat) (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => rec_concl_ok kn mdecl (S k) B

  | tInd _ _ l =>
    firstn (context_assumptions mdecl.(ind_params)) l == to_extended_list_k mdecl.(ind_params) k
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
    their constructors' arguments do not mention the block.  They may be
    records with primitive projections. *)
Definition rel_block (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) = false /\
    Forall
 (fun idecl' => idecl'.(ind_sort) = idecl.(ind_sort)) mdecl.(ind_bodies) /\
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args) /\
                         rec_args_ok kn mdecl [] 0 (List.rev cdecl.(cstr_args))) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition supported_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  variant_decl kn mdecl \/ prop_block kn mdecl \/ rel_block kn mdecl.

(** Two features of the kernel's inductive types that the model does not
    cover, and that every supported block avoids:
    - positivity up to reduction ([pos_arg_red]): every assumption of a
      constructor either does not mention the block or is a telescope of
      products ending in an inductive type, which positivity reads without
      reducing it;
    - large elimination of a strict proposition whose data fields are
      determined by its indices ([check_sprop_elimination]): a strict
      proposition that eliminates into a non-propositional sort has only
      proofs as fields ([constructor_fields_are_proofs]). *)
Fixpoint prod_ind_shape (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => prod_ind_shape B
  | tInd _ _ _ => true
  | _ => false
  end.

(** A telescope whose [let]s do not mention the block and whose
    assumptions do not mention it or are products ending in an inductive
    type. *)
Definition plain_tel (kn : kername) (Δ : context) : Prop :=
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true /\
    (d.(decl_body) = None -> is_true (no_ind_occ kn d.(decl_type) || prod_ind_shape d.(decl_type)))) Δ.

(** The parameters do not mention the block (in a well-formed environment
    they cannot), and the constructors' arguments are as above. *)
Definition plain_positivity (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
    mdecl.(ind_params) /\
  Forall (fun idecl => Forall (fun cdecl => plain_tel kn cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition sprop_elim_proofs (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl => idecl.(ind_sort) = sSProp ->
      forall s, Sort.is_propositional s = false -> is_allowed_ind_elimination idecl.(ind_kelim) s ->
      Forall (fun cdecl => constructor_fields_are_proofs cdecl) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition plain_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  plain_positivity kn mdecl /\ sprop_elim_proofs mdecl.

Definition only_supported (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with
                   | InductiveDecl mdecl => supported_decl d.1 mdecl /\ plain_decl d.1 mdecl
                   | ConstantDecl _ => True end)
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
