(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.

(** * A decidable guard for recursion through [list] (run 292)

    [list_nested_guard] accepts what the structural guard accepts, and one
    more class of fixpoints, recognised by [nested_listb] on the syntax:

      fix f (x_0 .. x_n : ..) {struct x_n} :=
        match x_n with
        | C y_1 .. y_k => .. (fix g (l : L A) {struct l} :=
                                match l with
                                | nil => e_nil
                                | cons a l' => e_cons
                                end) y_j ..
        end

    - one definition, its recursive argument [x_n] matched at once;
    - in a branch, [f] occurs only inside inner fixpoints applied to a
      field [y_j] of the branch (the applications around them may be
      anything not mentioning [f]);
    - an inner fixpoint has one definition, recursive argument [0], a
      single [λ l] whose body matches [l] on a block [L] of [list] shape
      ([list_shapedb]: one parameter, two constructors of arities 0 and 2);
    - [e_nil] mentions neither [f] nor [g]; in [e_cons], [f] occurs only as
      [f a] and [g] only as [g l'] ([calls_only]).

    The inductive matched by the outer [match] and the list block are read
    from the term and the environment: nothing is fixed to one family or
    one helper constant.  The obligations of an accepted nested fixpoint
    are none; every other fixpoint has the structural obligations
    [FixShape.fix_obligation_list]. *)

Module NestedListGuard.

(** [t] mentions [f] only as [f a] (both de Bruijn indices of the
    current scope); every other position is checked with [noccur_between],
    which shifts under binders. *)
Fixpoint calls_only (f a : nat) (t : term) : bool :=
  match t with
  | tApp _ _ _ A B u w =>
    if (match u, w with tRel n, tRel m => (n == f) && (m == a) | _, _ => false end)
    then noccur_between f 1 A && noccur_between (S f) 1 B
    else calls_only f a u && calls_only f a w && noccur_between f 1 A && noccur_between (S f) 1 B
  | _ => noccur_between f 1 t
  end.

(** Run 293 side conditions on the inductives the checker matches on.
    [single_declb]: the name is declared once, so the block met through
    [lookup_env] is the one whose least fixed point [genv_of] takes over
    the later declarations (otherwise the container in the model of the
    outer block need not be the one the typing sees).
    [plain_blockb]: the matched body is not propositional (proofs are
    interpreted as [∅], so a node and its fields coincide in the model),
    has no indices, and no constructor has a let-in among its arguments
    (a branch variable is then a field of the matched value). *)
Definition single_declb (Σ : global_env) (kn : kername) : bool :=
  #|filter (fun d => eqb d.1 kn) Σ.(declarations)| == 1.

Definition no_letsb (ctx : context) : bool :=
  forallb (fun d => match d.(decl_body) with None => true | Some _ => false end) ctx.

Definition plain_blockb (Σ : global_env) (ind : inductive) : bool :=
  single_declb Σ ind.(inductive_mind) &&
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl md) =>
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some b => negb (Sort.is_propositional b.(ind_sort)) && (#|b.(ind_indices)| == 0) &&
                forallb (fun c => no_letsb c.(cstr_args)) b.(ind_ctors)
    | None => false
    end
  | _ => false
  end.

(** A block of [list] shape. *)
Definition list_shapedb (Σ : global_env) (ind : inductive) : bool :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl md) =>
    (ind.(inductive_ind) == 0) && (md.(ind_npars) == 1) &&
    match md.(ind_bodies) with
    | [b] => match b.(ind_ctors) with
             | [cn; cc] => (cn.(cstr_arity) == 0) && (cc.(cstr_arity) == 2) &&
                           (#|cn.(cstr_args)| == 0) && (#|cc.(cstr_args)| == 2) &&
                           plain_blockb Σ ind
             | _ => false
             end
    | _ => false
    end
  | _ => false
  end.

Definition pred_noccur (k : nat) (p : predicate term) : bool :=
  forallb (noccur_between k 1) p.(pparams) && forallb (noccur_between k 1) p.(pindices) &&
  noccur_between (#|p.(pcontext)| + k) 1 p.(preturn).

(** An inner fixpoint on a list, the outer [f] being [tRel F] outside it. *)
Definition inner_okb (Σ : global_env) (F : nat) (d : def sort term) : bool :=
  (d.(rarg) == 0) && noccur_between F 1 d.(dtype) &&
  match d.(dbody) with
  | tLambda _ _ _ A B (tCase ci p (tRel 0) [bn; bc]) =>
    (* under [g] and [λ l]: [l] = 0, [g] = 1, [f] = F + 2 *)
    noccur_between (S F) 1 A && noccur_between (2 + F) 1 B &&
    list_shapedb Σ ci.(ci_ind) &&
    pred_noccur 1 p && pred_noccur (2 + F) p &&
    (#|bn.(bcontext)| == 0) && noccur_between 1 1 bn.(bbody) && noccur_between (2 + F) 1 bn.(bbody) &&
    (* under [cons a l']: [l'] = 0, [a] = 1, [g] = 3, [f] = F + 4 *)
    (#|bc.(bcontext)| == 2) && calls_only 3 0 bc.(bbody) && calls_only (4 + F) 1 bc.(bbody)
  | _ => false
  end.

(** A branch body with [k] fields, the outer [f] being [tRel F]. *)
Fixpoint branch_okb (Σ : global_env) (F k : nat) (t : term) : bool :=
  match t with
  | tApp _ _ _ A B u w =>
    noccur_between F 1 A && noccur_between (S F) 1 B &&
    match u, w with
    | tFix [d] 0, tRel j => (j <? k) && inner_okb Σ F d
    | _, _ => branch_okb Σ F k u && branch_okb Σ F k w
    end
  | _ => noccur_between F 1 t
  end.

(** The outer definition: [S (rarg d)] binders, then a match on the last.
    Run 293: [rarg d] must be [0]. With a parameter before the tree, a
    partial call [f a] passes [calls_only] and can be applied to the
    original tree: [f n (node [a]) = S (f a (node [a]))] has no solution
    in [nat], so [nested_list_semantics] was false for [rarg d > 0]. *)
Definition outer_okb (Σ : global_env) (d : def sort term) : bool :=
  (d.(rarg) == 0) &&
  match FixShape.strip_lambdas (S d.(rarg)) d.(dbody) with
  | Some (tCase ci p (tRel 0) brs) =>
    plain_blockb Σ ci.(ci_ind) &&
    pred_noccur (S d.(rarg)) p &&
    forallb (fun br => branch_okb Σ (#|br.(bcontext)| + S d.(rarg)) #|br.(bcontext)| br.(bbody)) brs
  | _ => false
  end.

Definition nested_listb (Σ : global_env) (mfix : mfixpoint) : bool :=
  match mfix with [d] => outer_okb Σ d | _ => false end.

Definition list_nested_guard : GuardChecker :=
  {| guard := fun b Σ Γ mfix =>
       match b with
       | Fix => @guard structural_guard_checker Fix Σ Γ mfix \/ nested_listb Σ.1 mfix = true
       | CoFix => False
       end;
     guard_obligations := fun Σ mfix =>
       if nested_listb Σ.1 mfix then [] else FixShape.fix_obligation_list Σ.1 mfix |}.

(** The guard is decidable. *)
Definition list_nested_guardb (b : FixCoFix) (Σ : global_env_ext) (mfix : mfixpoint) : bool :=
  match b with
  | Fix => GuardDef.structural_guard Fix Σ.1 mfix || nested_listb Σ.1 mfix
  | CoFix => false
  end.

Lemma list_nested_guardb_spec b Σ Γ mfix :
  @guard list_nested_guard b Σ Γ mfix <-> list_nested_guardb b Σ mfix = true.
Proof.
  destruct b; cbn; [|split; [intros []|discriminate]].
  rw orb_true_iff (structural_guard_spec Fix Σ Γ mfix). reflexivity.
Qed.

Lemma list_nested_rejects_cofix Σ Γ mfix : @cofix_guard list_nested_guard Σ Γ mfix -> False.
Proof. intros []. Qed.

(** Off the nested class, the obligations are the structural ones. *)
Lemma list_nested_obligations Σ mfix :
  nested_listb Σ.1 mfix = false ->
  @guard_obligations list_nested_guard Σ mfix = FixShape.fix_obligation_list Σ.1 mfix.
Proof. cbn. intros ->. reflexivity. Qed.

End NestedListGuard.
