(* Distributed under the terms of the MIT license. *)
(** Direct descent through constructor cases and list eliminators. Outer references must be in scope. Local recursive
    bindings are checked twice, once against their own major
    and once against the original block. Only the major inherits a mark. *)
From Stdlib Require Import List Bool Arith.PeanoNat.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import
  TemplateStructuralGuard TemplateNestedStructuralGuard.
Import ListNotations.
Module DirectList.

Fixpoint access ds (t : term) :=
  match t with
  | tRel _ => true
  | tProj _ x => access ds x
  | tApp (tProj p x) [tRel _] => thunk_field ds p && access ds x
  | _ => false
  end.

Definition accessible ds k x := closedn k x && access ds x.

(** A computed argument may itself contain decreasing calls. Only a
    local access path can transfer a descent mark to the lambda binder. *)
Definition lambda_mark ds ctx x :=
  if accessible ds (length ctx) x then observe ds ctx x else Unknown.

Definition call_ok outer ds (arities : list nat) ctx n args :=
  let k := length ctx in
  if Nat.ltb n k then true else
  match nth_error arities (n - k) with
  | None => Nat.ltb (n - k - length arities) outer
  | Some i =>
    match nth_error args i with
    | None => false
    | Some x => accessible ds k x && descends 0 (observe ds ctx x)
    end
  end.

Definition callback t :=
  match t with
  | tLambda _ _ (tLambda _ _ (tLambda _ _ _)) => true
  | _ => false
  end.

Fixpoint on_major ds i (t : term) :=
  match i, t with
  | S j, tLambda _ _ b => on_major ds j b
  | 0, tLambda _ _ (tCase _ _ (tRel 0) _) => true
  | 0, tLambda _ _ (tApp (tConst _ _ as f) [_; _; _; step; tRel 0]) =>
    callback step && descends 0 (list_fold_head ds [Subterm [0] []] f (tRel 0))
  | _, _ => false
  end.

(** The current block occupies indices [k] through [k + n - 1].
    The occurrence check alone also allows dangling references, so check
    the full scope including the ambient context. *)
Definition independent_application outer k n (t : term) :=
  noccur_between k n t && closedn (k + n + outer) t.

(** A computed method can consume recursive results without itself
    referring to the block. Check the entire head, including any binding
    and its type, before checking the actuals individually. *)
Definition computed_method (f : term) :=
  match f with
  | tLetIn _ _ _ _ | tCase _ _ _ _ | tProj _ _ | tCast _ _ _ => true
  | _ => false
  end.

Definition method_head (f : term) :=
  match f with tFix _ _ => true | _ => computed_method f end.

Definition replay_head (f : term) :=
  match f with tRel _ => true | _ => method_head f end.

(** [ctx] counts exactly the local binders, with the recursive block
    immediately outside them. Closed subterms cannot name a member.
    An applied lambda may return a function before consuming every
    argument. The application has already checked all actuals, so such
    a function is safe if it is in scope and independent of the block.
    An applied local fixpoint independent of this block is a method.
    Its own recursion is checked when typing it. Only a helper referring
    back to this block needs descent marks from its arguments. A fold
    binds head, tail and IH in that order. *)
Fixpoint scan outer ds arities (heads : bool) ctx pending (t : term) : bool :=
  let k := length ctx in
  match pending, t with
  | mark :: rest, tLambda _ ty b =>
    independent_application outer k (length arities) ty && scan outer ds arities heads (mark :: ctx) rest b
  | _ :: _, tFix [d] 0 =>
    let i := d.(B.rarg) in
    guarded_definition ds d && independent_application outer k (length arities) d.(B.dtype) &&
    on_major ds i d.(B.dbody) && Nat.eqb (length pending) (S i) &&
    scan (k + length arities + outer) ds [i] heads []
      (major_arguments 0 d Unknown) d.(B.dbody) &&
    scan outer ds arities heads (Unknown :: ctx)
      (repeat Unknown i ++ [nth i pending Unknown]) d.(B.dbody)
  | _ :: _, tFix _ _ => false
  | _ :: _, _ => independent_application outer k (length arities) t
  | [], tLambda _ ty b =>
    independent_application outer k (length arities) ty && scan outer ds arities heads (Unknown :: ctx) [] b
  | [], tApp f args =>
    if independent_application outer k (length arities) t then true else
    if computed_method f then
      independent_application outer k (length arities) f &&
      forallb (scan outer ds arities heads ctx []) args
    else match f, args with
    | tRel n, _ =>
      call_ok outer ds arities ctx n args && forallb (scan outer ds arities heads ctx []) args
    | tLambda _ _ _, _ =>
      forallb (scan outer ds arities heads ctx []) args &&
      (independent_application outer k (length arities) f ||
       scan outer ds arities heads ctx (map (lambda_mark ds ctx) args) f)
    | tFix _ _, _ =>
      if independent_application outer k (length arities) f
      then forallb (scan outer ds arities heads ctx []) args
      else forallb (accessible ds k) args &&
           scan outer ds arities heads ctx (map (observe ds ctx) args) f
    | tConst _ _, [a; q; b; s; xs] =>
      closedn k s && forallb (closedn k) [a;q;b;xs] ||
      (heads && forallb (closedn k) [a;q;b] && accessible ds k xs &&
       callback s &&
       let mark := list_fold_head ds ctx f xs in
       descends 0 mark &&
       scan outer ds arities heads ctx [mark; Unknown; Unknown] s)
    | _, _ => closedn k t
    end
  | [], tCase ci p c bs =>
    accessible ds k c && test_predicate_k (fun _ => true) closedn k p &&
    let fix branches i bs :=
      match bs with
      | [] => true
      | b :: rest =>
        let fields := branch_slots ds ci.(ci_ind) i b (observe ds ctx c) in
        scan outer ds arities heads (fields ++ ctx) [] b.(bbody) && branches (S i) rest
      end in branches 0 bs
  | [], _ => closedn k t
  end.

Definition check_body outer ds arities heads (d : B.def term) :=
  scan outer ds arities heads [] (major_arguments 0 d Unknown) d.(B.dbody).

(** Signatures are scoped in the ambient context. Lambda domains and
    local helper signatures can use ambient variables but must avoid the
    enclosing recursive binders. Every member must match or fold over its major argument. A case under a
    wrapper (for example Option or Except) can expose a smaller field
    without passing through a list callback. *)
Definition guard outer ds (defs : B.mfixpoint term) :=
  let arities := rev (map (fun d => d.(B.rarg)) defs) in
  negb (Nat.eqb (length defs) 0) &&
  forallb (fun d => guarded_definition ds d && closedn outer d.(B.dtype) &&
    on_major ds d.(B.rarg) d.(B.dbody) && check_body outer ds arities true d) defs.

(** Classification only. Both routes require the same certificate. *)
Definition cases_only outer ds (defs : B.mfixpoint term) :=
  let arities := rev (map (fun d => d.(B.rarg)) defs) in
  forallb (check_body outer ds arities false) defs.

End DirectList.

Inductive guard_route := Structural | CasePath | Eliminator | Rejected.

Definition list_guard_route outer ds is_cofix defs :=
  if negb is_cofix && template_fix_relevance_uniform defs then
    if template_structural_fix_guard ds defs then Structural
    else if DirectList.guard outer ds defs then
      if DirectList.cases_only outer ds defs then CasePath else Eliminator
    else Rejected
  else Rejected.

Definition list_template_guard : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix gamma defs =>
      match list_guard_route (length gamma) ds is_cofix defs with
      | Rejected => false
      | _ => true
      end |}.
