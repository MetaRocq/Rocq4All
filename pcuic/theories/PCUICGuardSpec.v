(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.

(** * The guard condition

    This file is REVIEW SURFACE: it is the whole definition of the guard
    condition the typing rules [type_Fix] and [type_CoFix] use.  Its
    correctness properties are stated in [PCUICGuardCorrectSpec.v] and proved
    elsewhere.

    The guard accepts primitive-recursion-shaped fixpoints only:

    - every definition's body starts with [rarg + 1] lambdas, the last of
      which binds the recursive argument;
    - every occurrence of a recursive function is applied to at least
      [rarg + 1] arguments, and its [rarg]-th argument is a STRICT SUBTERM;
    - the strict subterms are the variables bound at a recursive position of
      a [match] on the recursive argument or on a strict subterm (so deep
      matches are fine), a strict subterm applied to arguments (a functional
      recursive argument, as in [Acc]), and a [let] bound to a strict subterm.

    Nothing flows out of a [match], there is no reduction, no unfolding of
    constants, and an inner fixpoint gets no information about its own
    arguments.  Cofixpoints are rejected.

    The guard reads neither the local context nor any universe or sort
    annotation, and it reads the global environment only to find which
    arguments of a constructor are recursive, so a declaration missing from
    the environment only makes it more conservative.  Type annotations are
    traversed like everything else: a recursive function may not occur in
    them unguarded either. *)

Inductive FixCoFix : Type := Fix | CoFix.

Module GuardDef.

(** What a local variable is known to be, relative to the recursive argument
    of the definition being checked. *)
Inductive subterm_spec : Type :=
| NoInfo
| Large (* the recursive argument itself *)
| Strict (* a strict subterm of it *)
| Rec (rarg : nat). (* a recursive function, with its recursive argument *)

(** The specification of [tRel i]: variables bound outside the definitions
    being checked are [NoInfo]. *)
Definition spec_at (ρ : list subterm_spec) (i : nat) : subterm_spec :=
  nth i ρ NoInfo.

Fixpoint guard_app_head (t : term) : term :=
  match t with
  | tApp _ _ _ _ _ u _ => guard_app_head u
  | _ => t
  end.

(** A strict subterm, possibly applied to arguments. *)
Definition is_strict (ρ : list subterm_spec) (t : term) : bool :=
  match guard_app_head t with
  | tRel i => match spec_at ρ i with Strict => true | _ => false end
  | _ => false
  end.

(** The specification of a term: the one of a variable that is the recursive
    argument or a subterm of it, or [Strict] for an applied strict subterm. *)
Definition spec_of (ρ : list subterm_spec) (t : term) : subterm_spec :=
  match t with
  | tRel i => match spec_at ρ i with Large => Large | Strict => Strict | _ => NoInfo end
  | _ => if is_strict ρ t then Strict else NoInfo
  end.

Definition informative (s : subterm_spec) : bool :=
  match s with Large | Strict => true | _ => false end.

(** The conclusion of a constructor argument's type is the block [kn]: the
    argument is recursive.  Its type is [forall Δ, tInd ind u args] up to
    [let]s, with [ind] in the block, by positivity. *)
Fixpoint is_recursive_type (kn : kername) (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => is_recursive_type kn B
  | tLetIn _ _ _ _ t _ => is_recursive_type kn t
  | tInd ind _ _ => kn == ind.(inductive_mind)
  | _ => false
  end.

(** The [m]-th variable bound by the branch of constructor [c] (that is,
    [tRel m] in the branch body, and the [m]-th declaration of [cstr_args],
    both counted from the end) is a recursive argument. *)
Definition recursive_position (Σ : global_env) (ind : inductive) (c m : nat) : bool :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl mdecl) =>
    match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
    | Some idecl =>
      match nth_error idecl.(ind_ctors) c with
      | Some cdecl =>
        match nth_error cdecl.(cstr_args) m with
        | Some decl =>
          match decl.(decl_body) with
          | None => is_recursive_type ind.(inductive_mind) decl.(decl_type)
          | Some _ => false
          end
        | None => false
        end
      | None => false
      end
    | None => false
    end
  | _ => false
  end.

(** The specifications of the [n] variables a branch binds. *)
Definition branch_specs (Σ : global_env) (ind : inductive) (c n : nat) (info : bool) :
    list subterm_spec :=
  map (fun m => if info && recursive_position Σ ind c m then Strict else NoInfo)
    (seq 0 n).

Section Guarded.
  Context (Σ : global_env).

  (** [guarded ρ stk t]: every recursive function occurring in [t] is applied
      to a strict subterm at its recursive argument.  [stk] holds the
      arguments [t] is applied to; they are checked on their own. *)
  Fixpoint guarded (ρ : list subterm_spec) (stk : list term) (t : term) {struct t} : bool :=
    match t with
    | tRel i =>
      match spec_at ρ i with
      | Rec r =>
        match nth_error stk r with
        | Some a => is_strict ρ a
        | None => false
        end
      | _ => true
      end
    | tVar _ | tSort _ | tConst _ _ => true
    | tEvar _ args => forallb (guarded ρ []) args
    | tProd _ _ _ A B => guarded ρ [] A && guarded (NoInfo :: ρ) [] B
    | tLambda _ _ _ A B t =>
      guarded ρ [] A && guarded (NoInfo :: ρ) [] B && guarded (NoInfo :: ρ) [] t
    | tLetIn _ _ b B t T =>
      guarded ρ [] b && guarded ρ [] B &&
      guarded (spec_of ρ b :: ρ) [] t && guarded (spec_of ρ b :: ρ) [] T
    | tApp _ _ _ A B u v =>
      guarded ρ [] A && guarded (NoInfo :: ρ) [] B &&
      guarded ρ [] v && guarded ρ (v :: stk) u
    | tInd _ _ args => forallb (guarded ρ []) args
    | tConstruct _ _ _ args => forallb (guarded ρ []) args
    | tCase ci p c brs =>
      let info := informative (spec_of ρ c) in
      forallb (guarded ρ []) p.(pparams) &&
      forallb (guarded ρ []) p.(pindices) &&
      guarded (repeat NoInfo #|p.(pcontext)| ++ ρ) [] p.(preturn) &&
      guarded ρ [] c &&
      (fix guarded_branches (n : nat) (brs : list (branch term)) : bool :=
         match brs with
         | [] => true
         | br :: brs =>
           guarded (branch_specs Σ ci.(ci_ind) n #|br.(bcontext)| info ++ ρ) []
             br.(bbody) &&
           guarded_branches (S n) brs
         end) 0 brs
    | tProj _ _ pars _ c => forallb (guarded ρ []) pars && guarded ρ [] c
    | tFix mfix _ | tCoFix mfix _ =>
      forallb (fun d => guarded ρ [] d.(dtype) &&
                        guarded (repeat NoInfo #|mfix| ++ ρ) [] d.(dbody)) mfix
    | tPrim p => test_prim (guarded ρ []) p
    end.

  (** The [rarg + 1] leading lambdas of a body; the last binds the recursive
      argument. *)
  Fixpoint guarded_lambdas (ρ : list subterm_spec) (rarg : nat) (t : term) : bool :=
    match rarg, t with
    | 0, tLambda _ _ _ A B t =>
      guarded ρ [] A && guarded (Large :: ρ) [] B && guarded (Large :: ρ) [] t
    | S rarg, tLambda _ _ _ A B t =>
      guarded ρ [] A && guarded (NoInfo :: ρ) [] B &&
      guarded_lambdas (NoInfo :: ρ) rarg t
    | _, _ => false
    end.

  (** In a body, [tRel j] is the [(#|mfix| - 1 - j)]-th definition, as in
      [fix_context]. *)
  Definition fix_specs (mfix : mfixpoint) : list subterm_spec :=
    List.rev (map (fun d => Rec d.(rarg)) mfix).

  Definition guarded_fix (mfix : mfixpoint) : bool :=
    forallb (fun d => guarded_lambdas (fix_specs mfix) d.(rarg) d.(dbody)) mfix.
End Guarded.

Definition structural_guard (b : FixCoFix) (Σ : global_env) (mfix : mfixpoint) : bool :=
  match b with
  | Fix => guarded_fix Σ mfix
  | CoFix => false
  end.

End GuardDef.

(** The kernel sees the guard through this signature only, so that no proof
    about typing can depend on how it is computed. *)
Module Type GuardSig.
  Parameter guard : FixCoFix -> global_env_ext -> context -> mfixpoint -> Prop.
  Axiom guard_spec : forall b Σ Γ mfix,
    guard b Σ Γ mfix <-> GuardDef.structural_guard b Σ.1 mfix = true.
End GuardSig.

Module Guard : GuardSig.
  Definition guard b (Σ : global_env_ext) (Γ : context) mfix :=
    GuardDef.structural_guard b Σ.1 mfix = true.
  Lemma guard_spec b Σ Γ mfix :
    guard b Σ Γ mfix <-> GuardDef.structural_guard b Σ.1 mfix = true.
  Proof. reflexivity. Qed.
End Guard.

Definition guard_dec b Σ Γ mfix :
  {Guard.guard b Σ Γ mfix} + {~ Guard.guard b Σ Γ mfix} :=
  match GuardDef.structural_guard b Σ.1 mfix as g
    return GuardDef.structural_guard b Σ.1 mfix = g -> _ with
  | true => fun e => left (proj2 (Guard.guard_spec b Σ Γ mfix) e)
  | false => fun e => right (fun h =>
      diff_false_true (eq_trans (eq_sym e) (proj1 (Guard.guard_spec b Σ Γ mfix) h)))
  end eq_refl.
