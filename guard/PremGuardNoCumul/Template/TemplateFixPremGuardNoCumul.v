(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNamelessDef.
From MetaRocq.PCUIC.PremGuardNoCumul Require PCUICFixPremGuardNoCumul.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard.

Import PCUICEnvironment.

Module P := PCUICFixPremGuardNoCumul.
Module B := TemplateBasicAst.

(** The direct checker exposes completed declarations through staged lookups.
    Only the declaration matched by the entry cases is needed. *)
Definition recover_source_environment (ds : template_staged_declarations)
    (defs : mfixpoint) : option global_env :=
  match defs with
  | [] => None
  | d :: _ =>
    match P.structural_view d with
    | Some (_, ind, _, _) =>
      let kn := ind.(inductive_mind) in
      option_map
        (fun mib => add_global_decl empty_global_env (kn, InductiveDecl mib))
        (template_guard_lookup ds kn)
    | None => None
    end
  end.

(** Scope checks in positions that will be moved out of their current binders.
    [noccur_between] also checks targets of casts nested inside a target. *)
Fixpoint cast_targets_avoid (depth width : nat) (raw : Ast.term) : bool :=
  let check := cast_targets_avoid depth width in
  let under n := cast_targets_avoid (n + depth) width in
  match raw with
  | Ast.tCast body _ target => Ast.noccur_between depth width target && check body
  | Ast.tProd _ domain codomain | Ast.tLambda _ domain codomain =>
      check domain && under 1 codomain
  | Ast.tLetIn _ value dtype body => check value && check dtype && under 1 body
  | Ast.tApp head args => check head && forallb check args
  | Ast.tCase _ pred scrutinee branches =>
      Ast.test_predicate (fun _ => true) check (under #|Ast.pcontext pred|) pred &&
      check scrutinee &&
      forallb (fun br => under #|Ast.bcontext br| (Ast.bbody br)) branches
  | Ast.tProj _ subject | Ast.tStr _ _ subject => check subject
  | Ast.tFix defs _ | Ast.tCoFix defs _ =>
      forallb (B.test_def check (under #|defs|)) defs
  | Ast.tEvar _ args => forallb check args
  | Ast.tArray _ items default dtype =>
      forallb check items && check default && check dtype
  | _ => true
  end.

Fixpoint raw_application_arguments (raw : Ast.term) : list Ast.term :=
  match raw with
  | Ast.tApp head args => raw_application_arguments head ++ args
  | Ast.tCast head _ _ => raw_application_arguments head
  | _ => []
  end.

Fixpoint raw_structural_arguments (position : nat) (signature : Ast.term)
    : option (list Ast.term) :=
  match signature with
  | Ast.tCast signature _ _ => raw_structural_arguments position signature
  | Ast.tProd _ domain codomain =>
      match position with
      | 0 => Some (raw_application_arguments domain)
      | S preceding => raw_structural_arguments preceding codomain
      end
  | _ => None
  end.

Definition uniform_cast_targets_avoid (nuniform nfixed : nat) (member : B.def Ast.term) : bool :=
  match raw_structural_arguments member.(B.rarg) member.(B.dtype) with
  | Some args =>
      (nuniform <=? #|args|) &&
      forallb (cast_targets_avoid 0 (member.(B.rarg) - nfixed)) (firstn nuniform args)
  | None => false
  end.

Definition raw_binder na : context_decl :=
  vass (anonymize na) Sort.type0 (tSort Sort.type0).

Definition raw_tags (binders : list aname) : P.subterm_context :=
  P.tag_context P.NotSubterm (map raw_binder binders).

Section Casts.
Context (view : Ast.term -> Ast.term) (Σ : global_env) (defs : mfixpoint) (fixed : nat).

(** Every target has its own application spine. The surrounding application
    can supply arguments to the operand because a noncumulative cast leaves
    the operand itself intact. *)
Definition check_target (tags : P.subterm_context) (target : Ast.term) : bool :=
  P.check_annotated_body #|defs| defs fixed tags
    (template_guard_skeleton (view target)) [].

Fixpoint check_body_casts (tags : P.subterm_context) (raw : Ast.term) : bool :=
  let check := check_body_casts tags in
  match raw with
  | Ast.tCast operand _ target =>
      check_target tags target && check target && check operand
  | Ast.tProd na domain codomain | Ast.tLambda na domain codomain =>
      check domain && check_body_casts ((raw_binder na, P.NotSubterm) :: tags) codomain
  | Ast.tLetIn na value dtype body =>
      check value && check dtype &&
      check_body_casts ((raw_binder na, P.NotSubterm) :: tags) body
  | Ast.tApp head args => check head && forallb check args
  | Ast.tCase _ pred scrutinee branches =>
      Ast.test_predicate (fun _ => true) check
        (check_body_casts (raw_tags pred.(Ast.pcontext) ++ tags)) pred &&
      check scrutinee &&
      forallb (fun br => check_body_casts (raw_tags br.(Ast.bcontext) ++ tags) br.(Ast.bbody))
        branches
  | Ast.tProj _ subject | Ast.tStr _ _ subject => check subject
  | Ast.tFix nested _ | Ast.tCoFix nested _ =>
      let nested_tags := raw_tags (map B.dname nested) ++ tags in
      forallb (B.test_def check (check_body_casts nested_tags)) nested
  | Ast.tEvar _ args => forallb check args
  | Ast.tArray _ items default dtype =>
      forallb check items && check default && check dtype
  | _ => true
  end.

(** In the entry match only, the fields selected by the inductive declaration
    are strict recursive subterms. All other case binders have the same
    conservative classification as in the PCUIC body check. *)
Fixpoint check_entry_casts (tags : P.subterm_context) (remaining : nat)
    (raw : Ast.term) : bool :=
  match raw with
  | Ast.tCast operand _ target =>
      (* The entry telescope has no strict recursive field in scope. *)
      Ast.noccur_between #|tags| #|defs| target &&
      check_entry_casts tags remaining operand
  | Ast.tLambda na domain body =>
      match remaining with
      | 0 => false
      | S preceding =>
        let tag := match preceding with 0 => P.LargeSubterm | S _ => P.NotSubterm end in
        Ast.noccur_between #|tags| #|defs| domain &&
        check_entry_casts ((raw_binder na, tag) :: tags) preceding body
      end
  | Ast.tCase ci predicate scrutinee branches =>
      match remaining with
      | S _ => false
      | 0 =>
        Ast.test_predicate (fun _ => true) (check_body_casts tags)
          (check_body_casts (raw_tags predicate.(Ast.pcontext) ++ tags)) predicate &&
        check_body_casts tags scrutinee &&
        forallb id
          (mapi (fun k br =>
            let branch_tags := P.tag_branch_context Σ ci k P.StrictSubterm
              (map raw_binder br.(Ast.bcontext)) in
            check_body_casts (branch_tags ++ tags) br.(Ast.bbody)) branches)
      end
  | _ => false
  end.
End Casts.

Definition check_casts (view : Ast.term -> Ast.term) (Σ : global_env)
    (defs : mfixpoint) (prefix : P.fixpoint_prefix) (raw : B.mfixpoint Ast.term) : bool :=
  let fixed := prefix.(P.prefix_nfixed) in
  let nuniform := #|prefix.(P.prefix_uniform)| in
  forallb (fun d =>
    uniform_cast_targets_avoid nuniform fixed d &&
    check_entry_casts view Σ defs fixed [] (S d.(B.rarg)) d.(B.dbody)) raw.

Definition check_raw_fix univs udecl ds (raw : B.mfixpoint Ast.term) : bool :=
  let view := staged_term_guard_view univs udecl ds in
  let defs := map (fun d => template_guard_definition (B.map_def view view d)) raw in
  match recover_source_environment ds defs with
  | None => false
  | Some Σ =>
    P.check_fix_shape Σ defs &&
    match P.recover_fixpoint_block Σ defs with
    | None => false
    | Some (_, _, _, prefix) => check_casts view Σ defs prefix raw
    end
  end.

Definition prem_guard_checker : TemplateGuardChecker :=
  {| template_guard := fun univs udecl _ ds is_cofix _ raw =>
      if is_cofix then false else check_raw_fix univs udecl ds raw |}.
