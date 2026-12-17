(* Distributed under the terms of the MIT license. *)
(** Uniform parameters of positive, non-nested PCUIC inductives.
    Positivity is an informal input requirement, not a hypothesis or a check.
    This pass uses de Bruijn indices directly, independently of the binder API.
    No local definitions are unfolded and no reduction is performed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
Import PCUICEnvironment.

(** Only original parameter binders have an identity. Local definitions
    occupy a position in the context but are never unfolded. *)
Fixpoint parameter_reference (refs : list (option nat)) (t : term) : option nat :=
  match t with
  | tRel i => nth i refs None
  | tUp _ _ t | tUpA _ _ t => parameter_reference refs t
  | _ => None
  end.

(** Read parameters in declaration order, assigning identities only to
    assumptions. Lets still occupy a position in the de Bruijn context. *)
Fixpoint parameter_references (params : context) (next : nat)
    (refs : list (option nat)) : list (option nat) :=
  match params with
  | [] => refs
  | d :: params =>
    match d.(decl_body) with
    | None => parameter_references params (S next) (Some next :: refs)
    | Some _ =>
      parameter_references params next (None :: refs)
    end
  end.

(** Count the initial arguments that are the corresponding parameters.
    A later unchanged parameter cannot extend a prefix broken earlier. *)
Fixpoint uniform_prefix (refs : list (option nat)) (next remaining : nat)
    (args : list term) : nat :=
  match remaining, args with
  | S remaining, arg :: args =>
    match parameter_reference refs arg with
    | Some p =>
      if Nat.eqb p next then S (uniform_prefix refs (S next) remaining args)
      else 0
    | None => 0
    end
  | _, _ => 0
  end.

(** Inspect a constructor field. Positivity lets us ignore product domains.
    Recursive heads name the mutual block directly. Foreign heads and their
    arguments are ignored: nesting is not supported. *)
Fixpoint uniform_field kn ninds npars (refs : list (option nat))
    (ty : term) : nat :=
  match ty with
  | tUp _ _ body | tUpA _ _ body => uniform_field kn ninds npars refs body
  | tProd _ _ _ _ body =>
    uniform_field kn ninds npars (None :: refs) body
  | tLetIn _ _ _ _ body _ =>
    uniform_field kn ninds npars (None :: refs) body
  | _ =>
    match ty with
    | tInd ind _ args =>
      if eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds)
      then uniform_prefix refs 0 npars args else npars
    | _ => npars
    end
  end.

(** Read constructor fields in declaration order, tracking binder positions.
    Definitions introduce no recursive argument of their own. *)
Fixpoint uniform_fields kn ninds npars (refs : list (option nat))
    (fields : context) : nat :=
  match fields with
  | [] => npars
  | d :: fields =>
    match d.(decl_body) with
    | Some _ =>
      uniform_fields kn ninds npars (None :: refs) fields
    | None =>
      Nat.min (uniform_field kn ninds npars refs d.(decl_type))
        (uniform_fields kn ninds npars (None :: refs) fields)
    end
  end.

(** Take the common uniform prefix across every constructor of the block.
    Without direct recursive fields, all parameters are uniform. The result
    counts assumptions, not parameter lets, just like [ind_npars]. *)
Definition count_uniform_parameters (kn : kername) (mib : mutual_inductive_body) : nat :=
  let refs := parameter_references (List.rev mib.(ind_params)) 0 [] in
  let ninds := #|mib.(ind_bodies)| in
  let npars := mib.(ind_npars) in
  fold_left (fun count ind =>
    fold_left (fun count ctor =>
      Nat.min count (uniform_fields kn ninds npars refs (List.rev ctor.(cstr_args))))
      ind.(ind_ctors) count) mib.(ind_bodies) npars.

(** Compare sorts using the global and local universe constraints. *)
Definition syntactic_eq_sort (Σ : global_env_ext) (s s' : sort) : bool :=
  if eq_sort_dec (ϕ := global_ext_constraints Σ) s s' then true else false.

Lemma syntactic_eq_sort_spec Σ s s' :
  syntactic_eq_sort Σ s s' = true <-> eq_sort (global_ext_constraints Σ) s s'.
Proof.
  unfold syntactic_eq_sort.
  destruct eq_sort_dec; intuition discriminate.
Qed.

(** An arity lift preserves the terminal sort and the stored codomain
    sort at every product, since [arity_up] recomputes these annotations. *)
Fixpoint trivial_arity_lift (Σ : global_env_ext) (T : term) (s' : sort) : bool :=
  match T with
  | tSort s => syntactic_eq_sort Σ s s'
  | tProd _ _ sB _ B =>
    syntactic_eq_sort Σ sB (arity_up_sort B s') && trivial_arity_lift Σ B s'
  | _ => false
  end.

(** A uniform argument is a variable wrapped in zero or more trivial lifts. *)
Fixpoint trivial_parameter_lifts (Σ : global_env_ext) (arg : term) : bool :=
  match arg with
  | tRel _ => true
  | tUp s s' t => syntactic_eq_sort Σ s s' && trivial_parameter_lifts Σ t
  | tUpA T s' t => trivial_arity_lift Σ T s' && trivial_parameter_lifts Σ t
  | _ => false
  end.

(** Check the first [count] arguments of the direct recursive head of a
    field. Lifts on the field itself only affect how we reach its head. *)
Fixpoint check_uniform_field_lifts (Σ : global_env_ext) kn ninds u count (ty : term) : bool :=
  match ty with
  | tUp _ _ body | tUpA _ _ body => check_uniform_field_lifts Σ kn ninds u count body
  | tProd _ _ _ _ body => check_uniform_field_lifts Σ kn ninds u count body
  | tLetIn _ _ _ _ body _ => check_uniform_field_lifts Σ kn ninds u count body
  | tInd ind instance args =>
    if (eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds)) && eqb instance u
    then forallb (trivial_parameter_lifts Σ) (firstn count args)
    else true
  | _ => true
  end.

(** Validate lifts at the uniform positions of all recursive fields using
    the block's abstract universe instance. Formation checks that recursive
    heads use this instance. *)
Definition check_uniform_parameter_lifts (Σ : global_env_ext) kn (mib : mutual_inductive_body) :=
  let check_field :=
    check_uniform_field_lifts Σ kn #|mib.(ind_bodies)|
      (abstract_ind_instance mib) (count_uniform_parameters kn mib) in
  forallb (fun body =>
    forallb (fun ctor =>
      forallb (fun field =>
        match field.(decl_body) with
        | None => check_field field.(decl_type)
        | Some _ => true
        end)
      ctor.(cstr_args))
    body.(ind_ctors))
  mib.(ind_bodies).

(** Split the declaration-order context after [n] assumptions, counting let-ins only as declarations. *)
Fixpoint split_parameter_prefix (n : nat) (params : context) : context * context :=
  match n, params with
  | 0, _ => ([], params)
  | S n', d :: params =>
    let remaining :=
      match d.(decl_body) with
      Some _ => n
      | None => n'
      end in
    let '(prefix, suffix) := split_parameter_prefix remaining params in
    (d :: prefix, suffix)
  | _, [] => ([], [])
  end.

(** Instantiate the parameter context and split it into uniform and non-uniform parameters. *)
Definition get_params_sep n (mib : mutual_inductive_body) (u : Instance.t) :=
  let '(uparams, nuparams) := split_parameter_prefix n (List.rev (subst_instance u mib.(ind_params))) in
  (List.rev uparams, List.rev nuparams).
