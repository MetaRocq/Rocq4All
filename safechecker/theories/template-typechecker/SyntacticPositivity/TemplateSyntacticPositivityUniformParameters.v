(* Distributed under the terms of the MIT license. *)
(** Uniform parameters of positive, non-nested Template inductives.
    Positivity is an informal input requirement, not a hypothesis or a check.
    This pass uses de Bruijn indices directly, independently of the binder API.
    No local definitions are unfolded and no reduction is performed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
Import TemplateBasicAst Ast.Env.

(** Only original parameter binders have an identity. Local definitions
    occupy a position in the context but are never unfolded. *)
Fixpoint parameter_reference (refs : list (option nat)) (t : term) : option nat :=
  match t with
  | tRel i => nth i refs None
  | tCast t _ _ => parameter_reference refs t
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

(** Read the head of an application through casts, preserving argument order. *)
Fixpoint decompose_cast_application (t : term) : term * list term :=
  match t with
  | tCast value _ _ => decompose_cast_application value
  | tApp head args =>
    let '(body, prior) := decompose_cast_application head in
    (body, prior ++ args)
  | _ => (t, [])
  end.

(** Inspect a constructor field. Positivity lets us ignore product domains.
    The mutual block is bound immediately outside the parameters and local
    fields, so its references occupy [length refs] through [length refs + ninds - 1].
    Foreign heads and their arguments are ignored: nesting is not supported. *)
Fixpoint uniform_field kn ninds npars (refs : list (option nat))
    (ty : term) : nat :=
  match ty with
  | tCast body _ _ => uniform_field kn ninds npars refs body
  | tProd _ _ body =>
    uniform_field kn ninds npars (None :: refs) body
  | tLetIn _ _ _ body =>
    uniform_field kn ninds npars (None :: refs) body
  | _ =>
    let '(head, args) := decompose_cast_application ty in
    let recursive :=
      match head with
      | tRel i => (#|refs| <=? i) && (i <? #|refs| + ninds)
      | tInd ind _ => eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds)
      | _ => false
      end in
    if recursive then
      uniform_prefix refs 0 npars args
    else npars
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

(** Split a declaration-order telescope after [n] assumptions, retaining intervening lets. *)
Fixpoint split_parameter_prefix (n : nat) (params : context) : context * context :=
  match n, params with
  | 0, _ => ([], params)
  | S n', d :: params =>
    let remaining := match d.(decl_body) with Some _ => n | None => n' end in
    let '(prefix, suffix) := split_parameter_prefix remaining params in
    (d :: prefix, suffix)
  | _, [] => ([], [])
  end.

(** Instantiate parameters at [u] and separate uniform from non-uniform parameters.
    Both resulting contexts retain the innermost-first representation. *)
Definition get_params_sep n (mib : mutual_inductive_body) (u : Instance.t) :=
  let params := map_context (Ast.subst_instance_constr u) mib.(ind_params) in
  let '(uparams, nuparams) := split_parameter_prefix n (List.rev params) in
  (List.rev uparams, List.rev nuparams).
