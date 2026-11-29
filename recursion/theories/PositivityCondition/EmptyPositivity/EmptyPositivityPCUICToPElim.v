(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Utils Require Import monad_utils.
Import MRMonadNotation.
Local Open Scope monad_scope.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.PElim Require Import PElimEnvironmentTyping.
From MetaRocq.PElim Require Import PElimEliminators.
From MetaRocq.PCUIC Require PCUICAst.
From MetaRocq.Recursion.Translation Require Import PCUICToPElim.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import
  EmptyPositivity EmptyPositivityEliminators.

Import PElimEnvironment.

(** Form the motive from the return clause and apply the empty eliminator. *)
Definition translate_empty_case (Σ : global_env_ext) (ind : inductive)
    (u : Instance.t) (s : sort) (names : list aname)
    (params indices : list term) (result scrutinee : term) : option term :=
  mlet '(mib, idecl) <- PElimLookup.lookup_inductive Σ.1 ind ;;
  if (match mib.(ind_finite) with CoFinite => false | _ => true end) &&
      pelim_empty_positivity_checker Σ ind.(inductive_mind) mib &&
      is_allowed_ind_elimination idecl.(ind_kelim) s &&
      Nat.eqb #|params| (context_assumptions mib.(ind_params)) &&
      Nat.eqb #|indices| (context_assumptions idecl.(ind_indices)) then
    let arguments := motive_arguments ind mib idecl u params in
    if Nat.eqb #|names| #|arguments| then
      Some (empty_case_application ind mib idecl u s names params indices result scrutinee)
    else None
  else None.

(** Empty matches have no methods to supply to the eliminator. *)
Definition translate_case (Σ : global_env_ext) (ci : case_info)
    (p : translated_predicate) (scrutinee : term)
    (branches : list (list aname * term)) : option term :=
  match branches with
  | [] => translate_empty_case Σ ci.(ci_ind) p.(case_instance) p.(case_sort)
      p.(predicate_names) p.(case_parameters) p.(case_indices) p.(case_return) scrutinee
  | _ :: _ => None
  end.

(** The always-reject guard rules out both kinds of recursive blocks. *)
Definition reject_recursive_block (_ : global_env_ext)
    (_ : BasicAst.mfixpoint sort PCUICAst.term) (_ : nat) : option term := None.

(** Temporary arity declarations are admitted independently of positivity. *)
Definition arities_only (mib : PCUICAst.PCUICEnvironment.mutual_inductive_body) : bool :=
  match mib.(PCUICAst.PCUICEnvironment.ind_variance) with
  | Some _ => false
  | None => forallb (fun component =>
      match component.(PCUICAst.PCUICEnvironment.ind_kelim),
        component.(PCUICAst.PCUICEnvironment.ind_ctors),
        component.(PCUICAst.PCUICEnvironment.ind_projs) with
      | None, [], [] => true
      | _, _, _ => false
      end) mib.(PCUICAst.PCUICEnvironment.ind_bodies)
  end.

(** Admit either an empty inductive declaration or a temporary arities view. *)
Definition admit_inductive (mib : PCUICAst.PCUICEnvironment.mutual_inductive_body) : bool :=
  singleton_constructor_free PCUICAst.PCUICEnvironment.ind_ctors
    mib.(PCUICAst.PCUICEnvironment.ind_bodies) || arities_only mib.
