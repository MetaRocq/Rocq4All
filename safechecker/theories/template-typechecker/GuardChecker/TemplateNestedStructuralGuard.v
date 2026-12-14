(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool Arith.PeanoNat.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard.
Import ListNotations.
Module E := Ast.Env.
Module B := TemplateBasicAst.

(** A local helper may inherit an enclosing fixpoint's subterm information
    from the actual major argument only when it is a singleton fixpoint.
    The helper's own recursive calls must descend from that major argument. *)
Inductive guard_slot :=
| Unknown
| Subterm (origins strict : list nat)
| FunctionalField (arity : nat) (strict : list nat)
| Recursive (origin argument : nat).

Definition value slot :=
  match slot with Recursive _ _ => Unknown | _ => slot end.

Definition major_slot origin slot :=
  match slot with
  | Subterm roots strict => Subterm (origin :: roots) strict
  | _ => Subterm [origin] []
  end.

Definition strict_slot slot :=
  match slot with
  | Subterm roots strict => Subterm [] (roots ++ strict)
  | _ => Unknown
  end.

Definition descends origin slot :=
  match slot with
  | Subterm _ strict => existsb (Nat.eqb origin) strict
  | _ => false
  end.

Definition known_inductive ds ind :=
  match staged_completed_lookup ds ind.(inductive_mind) with
  | Some (E.InductiveDecl m) =>
    match m.(E.ind_finite) with
    | CoFinite => None
    | _ => option_map (fun body => (m, body)) (nth_error m.(E.ind_bodies) ind.(inductive_ind))
    end
  | _ => None
  end.

Fixpoint field_arity (t : Ast.term) :=
  match t with
  | Ast.tProd _ _ body => S (field_arity body)
  | _ => 0
  end.

Definition field_slot source field :=
  match strict_slot source, field_arity field with
  | Subterm _ strict, S arity => FunctionalField (S arity) strict
  | slot, _ => slot
  end.

Definition known_field ds p : option Ast.term :=
  match known_inductive ds p.(proj_ind) with
  | Some (m, body) =>
    if Nat.eqb m.(E.ind_npars) p.(proj_npars) then
      match nth_error body.(E.ind_projs) p.(proj_arg), body.(E.ind_ctors) with
      | Some _, [ctor] =>
        let fields := filter (fun field =>
          match field.(B.decl_body) with None => true | Some _ => false end)
          (rev ctor.(E.cstr_args)) in
        option_map B.decl_type (nth_error fields p.(proj_arg))
      | _, _ => None
      end
    else None
  | None => None
  end.

Fixpoint observe ds ctx (t : Ast.term) : guard_slot :=
  match t with
  | Ast.tRel n => nth n ctx Unknown
  | Ast.tCast t _ _ => observe ds ctx t
  | Ast.tLetIn _ v _ b => observe ds (value (observe ds ctx v) :: ctx) b
  | Ast.tProj p t =>
    match known_field ds p with
    | Some field => field_slot (observe ds ctx t) field
    | None => Unknown
    end
  | Ast.tApp f args =>
    match observe ds ctx f with
    | FunctionalField arity strict =>
      if Nat.eqb (length args) arity then Subterm [] strict else Unknown
    | _ => Unknown
    end
  | _ => Unknown
  end.

Fixpoint recursive_domain ds index (t : Ast.term) :=
  match t with
  | Ast.tProd _ domain body =>
    match index with
    | O =>
      match template_guard_skeleton domain with
      | PCUICAst.tInd ind _ _ =>
        match known_inductive ds ind with Some _ => true | None => false end
      | _ => false
      end
    | S index => recursive_domain ds index body
    end
  | _ => false
  end.

Fixpoint consumes_major index (t : Ast.term) :=
  match t with
  | Ast.tLambda _ _ body =>
    match index with O => true | S index => consumes_major index body end
  | _ => false
  end.

Definition guarded_definition ds (d : B.def Ast.term) :=
  recursive_domain ds d.(B.rarg) d.(B.dtype) &&
  consumes_major d.(B.rarg) d.(B.dbody).

Definition branch_slots ds ind ctor (b : Ast.branch Ast.term) slot :=
  let n := length b.(Ast.bcontext) in
  let fields := match known_inductive ds ind with
                | Some (_, body) => nth_error body.(E.ind_ctors) ctor
                | None => None
                end in
  match fields with
  | Some c =>
    let args := c.(E.cstr_args) in
    if Nat.eqb (length args) n then
      map (fun d => match d.(B.decl_body) with
                    | None => field_slot slot d.(B.decl_type)
                    | Some _ => Unknown
                    end) args
    else repeat Unknown n
  | None => repeat Unknown n
  end.

Definition recursive_context origin (defs : B.mfixpoint Ast.term) :=
  rev (map (fun d => Recursive origin d.(B.rarg)) defs).

Definition major_arguments origin (d : B.def Ast.term) incoming :=
  repeat Unknown d.(B.rarg) ++ [major_slot origin incoming].

Fixpoint check_nested ds depth ctx pending (t : Ast.term) : bool :=
  match t with
  | Ast.tRel n =>
    match nth n ctx Unknown with
    | Recursive origin arg => descends origin (nth arg pending Unknown)
    | _ => true
    end
  | Ast.tApp f args =>
    forallb (check_nested ds depth ctx []) args &&
    check_nested ds depth ctx (map (fun x => value (observe ds ctx x)) args ++ pending) f
  | Ast.tLambda _ a b =>
    check_nested ds depth ctx [] a &&
    match pending with
    | [] => check_nested ds depth (Unknown :: ctx) [] b
    | x :: xs => check_nested ds depth (x :: ctx) xs b
    end
  | Ast.tProd _ a b =>
    check_nested ds depth ctx [] a && check_nested ds depth (Unknown :: ctx) [] b
  | Ast.tLetIn _ v a b =>
    check_nested ds depth ctx [] a && check_nested ds depth ctx [] v &&
    check_nested ds depth (value (observe ds ctx v) :: ctx) pending b
  | Ast.tCast t _ a => check_nested ds depth ctx [] a && check_nested ds depth ctx pending t
  | Ast.tCase ci p c bs =>
    check_nested ds depth ctx [] c &&
    forallb (check_nested ds depth ctx []) p.(Ast.pparams) &&
    (match p.(Ast.pinvert) with
     | None => true
     | Some args => forallb (check_nested ds depth ctx []) args
     end) &&
    check_nested ds depth (repeat Unknown (length p.(Ast.pcontext)) ++ ctx) [] p.(Ast.preturn) &&
    let field := observe ds ctx c in
    let fix branches i bs :=
      match bs with
      | [] => true
      | b :: rest =>
        check_nested ds depth (branch_slots ds ci.(ci_ind) i b field ++ ctx) pending b.(Ast.bbody) &&
        branches (S i) rest
      end
    in branches 0 bs
  | Ast.tFix defs i =>
    forallb (fun d => guarded_definition ds d && check_nested ds depth ctx [] d.(B.dtype)) defs &&
    let incoming := match defs, i with [d], O => nth d.(B.rarg) pending Unknown | _, _ => Unknown end in
    let inner := recursive_context depth defs ++ ctx in
    forallb (fun d => check_nested ds (S depth) inner (major_arguments depth d incoming) d.(B.dbody)) defs
  | Ast.tCoFix _ _ => false
  | Ast.tProj _ t | Ast.tStr _ _ t => check_nested ds depth ctx [] t
  | Ast.tArray _ elems default type =>
    check_nested ds depth ctx [] type && check_nested ds depth ctx [] default &&
    forallb (check_nested ds depth ctx []) elems
  | Ast.tEvar _ args => forallb (check_nested ds depth ctx []) args
  | _ => true
  end.

Definition nested_structural_fix_guard ds (defs : B.mfixpoint Ast.term) :=
  match defs with
  | [] => false
  | _ =>
    let ctx := recursive_context 0 defs in
    forallb (fun d =>
      guarded_definition ds d &&
      check_nested ds 1 [] [] d.(B.dtype) &&
      check_nested ds 1 ctx (major_arguments 0 d Unknown) d.(B.dbody)) defs
  end.

Lemma recursive_call_descends ds depth ctx args n origin arg :
  nth n ctx Unknown = Recursive origin arg ->
  check_nested ds depth ctx args (Ast.tRel n) = true ->
  exists roots strict, nth arg args Unknown = Subterm roots strict /\ In origin strict.
Proof.
  intros ref check. cbn in check. rewrite ref in check.
  destruct (nth arg args Unknown) as [|roots strict|? ?|? ?] eqn:actual; try discriminate.
  apply existsb_exists in check as [id [present eq]].
  apply Nat.eqb_eq in eq. subst id. now exists roots, strict.
Qed.

(** The erased guard shares the relevance check between direct and nested
    recursion. A recursive call accepted by the nested worker has a strict
    origin mark. Connecting that provenance to typed PCUIC obligations
    requires a separate correctness theorem. *)
Definition nested_structural_template_guard : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix _ defs =>
      if is_cofix then false
      else template_fix_relevance_uniform defs &&
        (template_structural_fix_guard ds defs || nested_structural_fix_guard ds defs) |}.
