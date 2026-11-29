(* Distributed under the terms of the MIT license. *)
(** Shared declaration and context infrastructure instantiated for PElim.
    These modules select neither typing/conversion judgments nor a guard. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config EnvironmentTyping.
From MetaRocq.PElim Require Export PElimAst PElimAstUtils.

Section IrrelevantFree.
  Context (irr : nat -> bool).

  Definition irr_level (l : Level.t) :=
    match l with
    | Level.lvar n => irr n
    | _ => false
    end.

  Definition irr_free_universe (u : Universe.t) :=
    LevelExprSet.for_all (fun e => negb (irr_level (LevelExpr.get_level e))) u.

  Definition irr_free_sort (s : sort) :=
    match s with
    | sType u => irr_free_universe u
    | _ => true
    end.

  Definition irr_free_instance (u : Instance.t) := forallb irr_free_universe u.

  (** Recursive inductive occurrences may retain the block's own universe
      instance. Eliminator heads inspect their instance and elimination sort. *)
  Context (own : inductive -> Instance.t -> bool).

  Fixpoint irr_free (t : term) : bool :=
    match t with
    | tSort s => irr_free_sort s
    | tInd i u args => (own i u || irr_free_instance u) && forallb irr_free args
    | tConstruct _ _ u args => irr_free_instance u && forallb irr_free args
    | tConst _ u => irr_free_instance u
    | tEvar _ args => forallb irr_free args
    | tProd _ _ _ A B => irr_free A && irr_free B
    | tLambda _ _ _ A _ t => irr_free A && irr_free t
    | tApp _ _ _ _ _ f u => irr_free f && irr_free u
    | tLetIn _ _ b ty u _ => irr_free b && irr_free ty && irr_free u
    | tElim _ u s => irr_free_instance u && irr_free_sort s
    | tUp _ _ A => irr_free A
    | tUpA _ _ f => irr_free f
    | tProj _ _ _ _ c => irr_free c
    | tPrim p => test_primu irr_free_universe irr_free p
    | _ => true
    end.

  Definition irr_free_decl (d : context_decl) :=
    irr_free d.(decl_type) && option_default irr_free d.(decl_body) true.

  Definition irr_free_context (Γ : context) := forallb irr_free_decl Γ.
End IrrelevantFree.

Definition irrelevant_positions (v : list Variance.t) (n : nat) : bool :=
  match nth_error v n with
  | Some Variance.Irrelevant => true
  | _ => false
  end.

(** No occurrence is a recursive one. *)
Definition no_own : inductive -> Instance.t -> bool := fun _ _ => false.

(** Recognize this block at its own abstract universe instance. *)
Definition own_occurrence (kn : kername) (ninds : nat) (u : Instance.t) (i : inductive) (ui : Instance.t) : bool :=
  eqb i.(inductive_mind) kn && Nat.ltb i.(inductive_ind) ninds && eqb ui u.

(** The constructors' arguments and indices may mention the block itself at
    its own instance; the projection types are checked as they are.  The
    block's parameter and index TYPES, like its sort, may mention the
    irrelevant levels: a fully applied occurrence supplies the parameters and
    indices, whose own types then pin those levels, exactly as in Rocq's
    template polymorphism.  What must not mention them is the data an
    inhabitant stores or exposes. *)
Definition irrelevant_variance_ok_body (irr : nat -> bool) (own : inductive -> Instance.t -> bool)
    (idecl : one_inductive_body) :=
  forallb (fun c => irr_free_context irr own c.(cstr_args)
                   && forallb (irr_free irr own) c.(cstr_indices)) idecl.(ind_ctors)
  && forallb (fun p => irr_free irr no_own p.(proj_type)) idecl.(ind_projs).

(** The well-formedness condition on the variance declaration of the block
    [kn]. *)
Definition irrelevant_variance_ok (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  match mdecl.(ind_variance) with
  | None => true
  | Some v =>
    forallb (irrelevant_variance_ok_body (irrelevant_positions v)
      (own_occurrence kn #|mdecl.(ind_bodies)|
        (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))))
      mdecl.(ind_bodies)
  end.

(** The variance list, when present, has one entry per level of a
    universe-polymorphic block. *)
Definition variance_universes_ok (mdecl : mutual_inductive_body) : bool :=
  match mdecl.(ind_variance), mdecl.(ind_universes) with
  | None, _ => true
  | Some v, Polymorphic_ctx (names, _) => #|v| =? #|names|
  | Some _, Monomorphic_ctx => false
  end.

(** The variance condition of [on_inductive] ([onVariance]). *)
Definition pelim_inductive_variance_ok (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  variance_universes_ok mdecl && irrelevant_variance_ok kn mdecl.

(** Arity declarations carry no variance and pass the variance check. *)
Lemma pelim_inductive_variance_ok_arities kn mdecl :
  pelim_inductive_variance_ok kn (arities_decl mdecl) = true.
Proof. reflexivity. Qed.

Lemma pelim_inductive_variance_ok_arities_decl kn mdecl :
  pelim_inductive_variance_ok kn mdecl = true ->
  pelim_inductive_variance_ok kn (arities_decl mdecl) = true.
Proof. intros _. apply pelim_inductive_variance_ok_arities. Qed.

Module PElimTermUtils <: TermUtils PElimTerm PElimEnvironment.

Definition destArity := destArity.
Definition inductive_variance_ok := pelim_inductive_variance_ok.
Definition inductive_variance_ok_arities_decl := pelim_inductive_variance_ok_arities_decl.

End PElimTermUtils.


(** Generic judgments on local declarations, telescopes and universe instances. *)
Module PElimEnvTyping := EnvironmentTyping.EnvTyping
  PElimTerm PElimEnvironment PElimTermUtils.
Export PElimEnvTyping.

(** Generic typed relations on contexts, parameterized by term comparison. *)
Module PElimConversion := EnvironmentTyping.Conversion
  PElimTerm PElimEnvironment PElimTermUtils PElimEnvTyping.

(** Declaration lookup relations for PElim global environments. *)
Module PElimLookup := EnvironmentTyping.Lookup PElimTerm PElimEnvironment.
Export PElimLookup.

(** Generic formation of global declarations; its internal recursion interfaces
    are kept qualified, so no guard is selected or required by PElim. *)
Module PElimGlobalMaps := EnvironmentTyping.GlobalMaps
  PElimTerm PElimEnvironment PElimTermUtils PElimEnvTyping
  PElimConversion PElimLookup.

(** Instantiate a constructor's declared function type at a universe instance. *)
Definition type_of_constructor (mib : mutual_inductive_body)
    (cdecl : constructor_body) (c : inductive * nat) (u : Instance.t) : term :=
  subst_instance u cdecl.(cstr_type).

(** Telescope supplied to a saturated inductive node: parameters then indices,
    stored in innermost-first context order. *)
Definition ind_telescope (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) : context :=
  subst_instance u (mdecl.(ind_params) ,,, idecl.(ind_indices) : context).

(** Telescope supplied to a constructor node, including parameter and argument
    definitions. [ind] identifies the selected component at call sites. *)
Definition cstr_telescope (ind : inductive) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) (u : Instance.t) : context :=
  subst_instance u mdecl.(ind_params) ,,, subst_instance u cdecl.(cstr_args).

(** Instantiate constructor result indices with actual arguments. Expanding
    local definitions first ensures they consume no application argument. *)
Definition cstr_node_indices (ind : inductive) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) (u : Instance.t) (args : list term) : list term :=
  map (fun t => subst0 (List.rev args)
                  (expand_lets (cstr_telescope ind mdecl cdecl u) t))
      (map (subst_instance u) cdecl.(cstr_indices)).

(** A saturated constructor's type uses its actual parameters and its
    instantiated result indices, retaining the node's universe instance. *)
Definition cstr_node_type (ind : inductive) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) (u : Instance.t) (args : list term) : term :=
  tInd ind u
    (firstn (context_assumptions mdecl.(ind_params)) args
     ++ cstr_node_indices ind mdecl cdecl u args).

(** Definitional record eta applies to a single-constructor type without
    indices whose argument assumptions all have projections. *)
Definition eta_record (idecl : one_inductive_body) : bool :=
  match idecl.(ind_ctors), idecl.(ind_indices) with
  | [cdecl], [] =>
      Nat.eqb #|idecl.(ind_projs)| (context_assumptions cdecl.(cstr_args))
  | _, _ => false
  end.
