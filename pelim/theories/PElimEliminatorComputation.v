(* Distributed under the terms of the MIT license. *)
(** Compute a saturated PElim eliminator on a constructor. *)
From MetaRocq.Utils Require Import utils MROption monad_utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PElim Require Import PElimEnvironmentTyping PElimEliminators.

Import PElimEnvironment.
Import MRMonadNotation.
Local Open Scope monad_scope.

(** Consume a parameter telescope in declaration order. Let declarations
    extend the substitution without consuming an argument. *)
Fixpoint parameter_substitution (params : context) (args values : list term)
    : option (list term) :=
  match params with
  | [] => match args with [] => Some values | _ :: _ => None end
  | decl :: params =>
    match decl.(decl_body), args with
    | Some value, _ =>
      parameter_substitution params args (subst values 0 value :: values)
    | None, arg :: args => parameter_substitution params args (arg :: values)
    | None, [] => None
    end
  end.

(** Constructors are flattened in component order, then in declaration order. *)
Definition constructor_method_index (mib : mutual_inductive_body)
    (ind : inductive) (ctor : nat) : nat :=
  fold_left (fun n component => n + #|component.(ind_ctors)|)
    (firstn ind.(inductive_ind) mib.(ind_bodies)) 0 + ctor.

Section MethodApplication.
Context (scheme : induction_hypothesis_scheme) (Σ : global_env_ext)
  (mib : mutual_inductive_body) (kn : kername) (u : Instance.t) (s : sort)
  (nuniform : nat) (predicates methods : list term).

(** Build a recursive eliminator application under the binders of a
    constructor argument. Inductive node arguments include all parameters. *)
Definition recursive_eliminator (depth : nat) (ind : inductive)
    (args : list term) (value : term) : option term_data :=
  if eqb ind.(inductive_mind) kn then
    mlet '(telescope, result_type) <- eliminator_signature scheme Σ mib ind u s ;;
    let params := firstn mib.(ind_npars) args in
    let indices := skipn mib.(ind_npars) args in
    let arguments :=
      firstn nuniform params ++ map (lift0 depth) predicates ++
      map (lift0 depth) methods ++ skipn nuniform params ++ indices ++ [value] in
    apply_telescope (List.rev telescope) result_type s (tElim ind u s) [] arguments
  else None.

(** Walk constructor declarations in order and interleave each argument
    with its optional induction hypothesis. Classification uses the original
    declaration; hypothesis construction sees the instantiated field type. *)
Fixpoint constructor_method_arguments (ctor_u : Instance.t)
    (decls : context) (values args : list term) : option (list term) :=
  match decls with
  | [] => match args with [] => Some [] | _ :: _ => None end
  | decl :: decls =>
    match decl.(decl_body), args with
    | Some body, _ =>
      constructor_method_arguments ctor_u decls
        (subst values 0 (subst_instance ctor_u body) :: values) args
    | None, arg :: args =>
      mlet hypothesis <- scheme Σ kn mib decl ;;
      mlet rest <- constructor_method_arguments ctor_u decls (arg :: values) args ;;
      match hypothesis with
      | None => Some (arg :: rest)
      | Some hypothesis =>
        let arg_type := subst values 0 (subst_instance ctor_u decl.(decl_type)) in
        mlet proof <- hypothesis.(build_hypothesis_value) s arg_type arg
          (subst_instance_sort ctor_u decl.(decl_sort)) recursive_eliminator ;;
        Some (arg :: proof.(generated_value) :: rest)
      end
    | None, [] => None
    end
  end.

End MethodApplication.

(** A full spine with a constructor of the focused component computes to
    its method application. A short spine or a neutral scrutinee stays stuck. *)
Definition generate_eliminator_reduct (scheme : induction_hypothesis_scheme)
    (Σ : global_env_ext) (ind : inductive) (u : Instance.t) (s : sort)
    (spine : list app_annot) : option term :=
  mlet arity <- eliminator_arity Σ ind ;;
  if Nat.eqb #|spine| arity then
    match List.rev spine with
    | scrutinee :: _ =>
      match scrutinee.(aa_arg) with
      | tConstruct ctor_ind ctor ctor_u ctor_args =>
        if eqb ctor_ind ind then
          mlet '(mib, _, cdecl) <- lookup_constructor Σ.1 ind ctor ;;
          let kn := ind.(inductive_mind) in
          let nuniform := count_uniform_parameters kn mib in
          let npredicates := #|mib.(ind_bodies)| in
          let arguments := map aa_arg spine in
          let predicates := firstn npredicates (skipn nuniform arguments) in
          let methods := firstn #|constructors mib|
            (skipn (nuniform + npredicates) arguments) in
          let method_index := constructor_method_index mib ind ctor in
          mlet '(telescope, result_type) <- eliminator_signature scheme Σ mib ind u s ;;
          mlet method <- nth_error (app_spine telescope s result_type arguments)
            (nuniform + npredicates + method_index) ;;
          let params := firstn mib.(ind_npars) ctor_args in
          mlet values <- parameter_substitution
            (List.rev (subst_instance ctor_u mib.(ind_params))) params [] ;;
          mlet method_args <- constructor_method_arguments scheme Σ mib kn u s
            nuniform predicates methods ctor_u (List.rev cdecl.(cstr_args))
            values (skipn mib.(ind_npars) ctor_args) ;;
          let '(method_telescope, method_result, method_sort) :=
            decompose_prod_decls method.(aa_dom) method.(aa_sdom) in
          mlet call <- apply_telescope (List.rev method_telescope) method_result method_sort
            method.(aa_arg) [] (skipn nuniform params ++ method_args) ;;
          Some call.(generated_value)
        else None
      | _ => None
      end
    | [] => None
    end
  else None.
