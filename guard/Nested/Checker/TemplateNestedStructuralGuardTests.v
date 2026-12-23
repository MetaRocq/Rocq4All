(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool Arith.PeanoNat Lia.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard TemplateDirectListGuard TemplateLeanGuard TemplateMethodSubstitution.
Import ListNotations.

Local Definition run defs :=
  match trans_global_decls g_env.(declarations) with
  | Some ds => nested_structural_fix_guard (stage_completed ds)
      (map template_erased_definition defs)
  | None => false
  end.

Example accepts_successor_field : run structural = true.
Proof. vm_compute. reflexivity. Qed.

Example rejects_unverified_functional_field : run functional = false.
Proof. vm_compute. reflexivity. Qed.

Example rejects_nondecreasing_or_unsaturated_calls :
  forallb (fun defs => negb (run defs))
    [on_itself; on_bigger; on_scrutinee; on_outer; unapplied; under_applied; no_lambda]
    = true.
Proof. vm_compute. reflexivity. Qed.

Example arity_does_not_authorize_forcing :
  let ctx := [FunctionalField 1 [0]] in
  descends 0 (observe (stage_completed []) ctx (Ast.tRel 0)) = false /\
  descends 0 (observe (stage_completed []) ctx (Ast.tApp (Ast.tRel 0) [Ast.tRel 1])) = false /\
  descends 0 (observe (stage_completed []) ctx (Ast.tApp (Ast.tRel 0) [Ast.tRel 1; Ast.tRel 2])) = false.
Proof. repeat split; reflexivity. Qed.

(* In the successor branch the helper receives either its field or the
   original scrutinee. In the helper body, index 4 is the outer fixpoint
   and index 1 is the helper itself. *)
Local Definition nested_helper_call helper_argument callee :=
  let helper := tFix (fix1 0 (lam (app (tRel callee) (tRel 0)))) 0 in
  fix1 0 (lam (case_nat (tRel 0) (app helper (tRel helper_argument)))).

Example nested_helper_inherits_strict_argument :
  run (nested_helper_call 0 4) = true.
Proof. vm_compute. reflexivity. Qed.

Example nested_helper_cannot_treat_outer_scrutinee_as_strict :
  run (nested_helper_call 1 4) = false.
Proof. vm_compute. reflexivity. Qed.

Example nested_helper_checks_descent_from_its_own_argument :
  run (nested_helper_call 0 1) = false.
Proof. vm_compute. reflexivity. Qed.

(** Guard-only fixtures. As in [g_env], annotations are dummy values.
    The existing [vec] test block supplies a nullary and a binary constructor.
    The authorized callback must get exactly the first field of the latter. *)
From MetaRocq.Common Require Import BasicAst Universes Kernames.

Module FoldTests.
Local Definition dummy := Ast.tSort g_sort.
Local Definition lambda := Ast.tLambda g_name dummy.

(** At depth one, index zero is local and index one may be recursive.
    A rule which ignores its argument must never hide a recursive reference. *)
Example expose_local_rule_only :
  let local := Ast.tApp (lambda (Ast.tRel 0)) [Ast.tRel 0] in
  let outer := Ast.tApp (lambda dummy) [Ast.tRel 1] in
  let typed := Ast.tApp (Ast.tLambda g_name (Ast.tRel 1) dummy) [Ast.tRel 0] in
  let nested := Ast.tApp (lambda dummy) [Ast.tApp (Ast.tRel 1) [Ast.tRel 0]] in
  LeanGuard.rule 1 local = Ast.tRel 0 /\
  LeanGuard.rule 1 outer = outer /\
  LeanGuard.rule 1 typed = typed /\
  LeanGuard.rule 1 nested = nested.
Proof. repeat split; reflexivity. Qed.

Local Definition fold (head : nat) :=
  let step := Ast.tApp (Ast.tRel 3)
    [Ast.tRel head; Ast.tRel 0;
      Ast.tApp (Ast.tRel 7) [Ast.tRel 6; Ast.tRel 5; Ast.tRel 4; Ast.tRel 3; Ast.tRel 0]] in
  let body := Ast.tCase
    {| ci_ind := mkInd vec_kn 0; ci_npar := 1; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := [dummy]; Ast.pcontext := [g_name];
       Ast.preturn := dummy; Ast.pinvert := None |} (Ast.tRel 0)
    [{| Ast.bcontext := []; Ast.bbody := Ast.tRel 2 |};
     {| Ast.bcontext := [g_name; g_name]; Ast.bbody := step |}] in
  Ast.tFix [{| TemplateBasicAst.dname := g_name; TemplateBasicAst.dtype := dummy;
      TemplateBasicAst.rarg := 4;
      TemplateBasicAst.dbody := lambda (lambda (lambda (lambda (lambda body)))) |}] 0.

Local Definition declaration head := Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := dummy; Ast.Env.cst_body := Some (fold head);
       Ast.Env.cst_relevance := Relevant; Ast.Env.cst_height := 1;
       Ast.Env.cst_opaque := false; Ast.Env.cst_quot := None;
       Ast.Env.cst_abbrev := false; Ast.Env.cst_universes := Monomorphic_ctx |}.

Local Definition try_fold (enabled : bool) (head arg : nat) :=
  let c := declaration head in
  let step := lambda (lambda (lambda (Ast.tApp (Ast.tRel 4) [Ast.tRel arg]))) in
  match trans_global_decls g_env.(declarations) with
  | Some ds =>
    check_nested_using enabled (stage_completed ((ivec_kn, c) :: ds)) 1
      [Subterm [0] []; Recursive 0 0] []
      (Ast.tApp (Ast.tConst ivec_kn []) [dummy; dummy; dummy; step; Ast.tRel 0])
  | None => false
  end.

Example only_verified_head_descends :
  try_fold true 1 2 = true /\ try_fold false 1 2 = false /\
  try_fold true 1 0 = false /\ try_fold true 1 1 = false /\
  try_fold true 1 3 = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Same constant name, changed callback input. *)
Example changed_eliminator_rejected : try_fold true 0 2 = false.
Proof. vm_compute. reflexivity. Qed.
Example no_functional_or_missing_fields :
  list_fields [Subterm [] [0]; FunctionalField 1 [0]] = Unknown /\
  list_fields [Unknown; Subterm [] [0]] = Unknown /\
  list_fields [Subterm [] [0]; Unknown] = Unknown.
Proof. repeat split; reflexivity. Qed.

(** The outer case binds one field, passed through a beta redex to the
    list eliminator. The callback sees IH, tail, head, lambda argument,
    field and major before the block. *)
Local Definition member arg callee :=
  let call := Ast.tApp (Ast.tRel callee) [Ast.tRel arg] in
  let step := lambda (lambda (lambda call)) in
  let elim := Ast.tApp (Ast.tConst ivec_kn []) [dummy;dummy;dummy;step;Ast.tRel 0] in
  let branch := Ast.tApp (lambda elim) [Ast.tRel 0] in
  let body := Ast.tCase
    {| ci_ind := mkInd nat_kn 0; ci_npar := 0; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [g_name];
       Ast.preturn := dummy; Ast.pinvert := None |} (Ast.tRel 0)
    [{| Ast.bcontext := []; Ast.bbody := dummy |};
     {| Ast.bcontext := [g_name]; Ast.bbody := branch |}] in
  {| TemplateBasicAst.dname := g_name;
     TemplateBasicAst.dtype := Ast.tProd g_name (Ast.tInd (mkInd nat_kn 0) []) dummy;
     TemplateBasicAst.rarg := 0; TemplateBasicAst.dbody := lambda body |}.

Local Definition direct head defs :=
  match trans_global_decls g_env.(declarations) with
  | Some ds => DirectList.guard 0 (stage_completed ((ivec_kn, declaration head) :: ds)) defs
  | None => false
  end.

Example direct_list_callbacks :
  direct 1 [member 2 6] = true /\
  direct 1 [member 2 6; member 2 7] = true /\
  direct 1 [member 2 6; member 0 7] = false /\
  direct 1 [member 2 7] = false /\
  direct 0 [member 2 6] = false /\
  direct 1 [member 0 6] = false /\
  direct 1 [member 1 6] = false /\
  direct 1 [member 5 6] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** In a second case, the field is at index zero, the outer major at
    three, and the block begins at four. No fold is present. *)
Local Definition split_field subject branch :=
  Ast.tCase
    {| ci_ind := mkInd nat_kn 0; ci_npar := 0; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [g_name];
       Ast.preturn := dummy; Ast.pinvert := None |} subject
    [{| Ast.bcontext := []; Ast.bbody := dummy |};
     {| Ast.bcontext := [g_name]; Ast.bbody := branch |}].

Local Definition case_member arg callee :=
  let call := Ast.tApp (Ast.tRel callee) [Ast.tRel arg] in
  let inner := lambda (split_field (Ast.tRel 0) call) in
  let outer := split_field (Ast.tRel 0) (Ast.tApp inner [Ast.tRel 0]) in
  {| TemplateBasicAst.dname := g_name;
     TemplateBasicAst.dtype := Ast.tProd g_name (Ast.tInd (mkInd nat_kn 0) []) dummy;
     TemplateBasicAst.rarg := 0; TemplateBasicAst.dbody := lambda outer |}.

Example case_path_requires_descent :
  direct 1 [] = false /\
  direct 1 [case_member 0 4] = true /\
  direct 1 [case_member 3 4] = false /\
  direct 1 [case_member 0 5] = false /\
  direct 1 [case_member 0 4; case_member 3 5] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example case_path_without_fold :
  match trans_global_decls g_env.(declarations) with
  | Some ds => list_guard_route 0 (stage_completed ds) false [case_member 0 4]
  | None => Rejected
  end = CasePath.
Proof. vm_compute. reflexivity. Qed.
(** In the helper branch, the inner major is at index one, the helper
    at two, the original major at four and the enclosing function at
    five. In particular index one can be smaller than the original
    major while still being an invalid argument to the helper itself. *)
Local Definition unary body :=
  {| TemplateBasicAst.dname := g_name;
     TemplateBasicAst.dtype := Ast.tProd g_name (Ast.tInd (mkInd nat_kn 0) []) dummy;
     TemplateBasicAst.rarg := 0; TemplateBasicAst.dbody := lambda body |}.

Local Definition local_fix incoming inner outer :=
  let call n i := Ast.tApp (Ast.tRel n) [Ast.tRel i] in
  let branch := Ast.tApp (Ast.tRel 0) [call 2 inner; call 5 outer] in
  let d := unary (split_field (Ast.tRel 0) branch) in
  unary (split_field (Ast.tRel 0) (Ast.tApp (Ast.tFix [d] 0) [Ast.tRel incoming])).

Example local_and_enclosing_majors :
  direct 1 [local_fix 0 0 1] = true /\
  direct 1 [local_fix 0 1 1] = false /\
  direct 1 [local_fix 1 0 1] = false /\
  direct 1 [local_fix 0 0 4] = false /\
  direct 1 [local_fix 1 0 0] = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example enclosing_reference_requires_a_binder :
  match trans_global_decls g_env.(declarations) with
  | Some ds =>
    DirectList.guard 1 (stage_completed ds) [case_member 0 5] = true /\
    DirectList.guard 1 (stage_completed ds) [case_member 0 6] = false /\
    DirectList.guard 1 (stage_completed ds) [case_member 3 4] = false
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** With one local, the mutual block occupies indices 1 and 2.
    Index 3 is an ambient variable only when the outer context is nonempty. *)
Local Definition app_scan outer f args :=
  DirectList.scan outer (stage_completed []) [0;0] true [Unknown] [] (Ast.tApp f args).

Example independent_applications :
  app_scan 0 (lambda (Ast.tRel 0)) [dummy] = true /\
  app_scan 1 (lambda (Ast.tRel 4)) [dummy] = true /\
  app_scan 0 (lambda (Ast.tRel 4)) [dummy] = false /\
  app_scan 1 (lambda (Ast.tRel 2)) [dummy] = false /\
  app_scan 1 (lambda (Ast.tRel 3)) [dummy] = false /\
  app_scan 1 (lambda (Ast.tRel 0)) [Ast.tApp (Ast.tRel 1) [Ast.tRel 0]] = false /\
  app_scan 1 (Ast.tLambda g_name (Ast.tRel 2) (Ast.tRel 0)) [dummy] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The innermost binder is a strict field, followed by the original
    major and the recursive function. Computed results are safe to pass
    but cannot serve as new witnesses of descent. *)
Local Definition applied_scan body args :=
  DirectList.scan 0 (stage_completed []) [0] true [Subterm [] [0]; Subterm [0] []] []
    (Ast.tApp (lambda body) args).
Local Definition recursive_actual n := Ast.tApp (Ast.tRel 2) [Ast.tRel n].

(** A local method may consume a computed result. Its type and every
    body must avoid the enclosing block, and every argument is checked. *)
Example fix_method_actuals :
  let scan f args := DirectList.scan 0 (stage_completed []) [0] true
    [Subterm [] [0]; Subterm [0] []] [] (Ast.tApp f args) in
  let id := unary (Ast.tRel 0) in
  let bad := unary (Ast.tRel 4) in
  let bad_ty := {| TemplateBasicAst.dname := g_name;
                   TemplateBasicAst.dtype := Ast.tRel 2;
                   TemplateBasicAst.rarg := 0;
                   TemplateBasicAst.dbody := lambda (Ast.tRel 0) |} in
  scan (Ast.tFix [id] 0) [recursive_actual 0] = true /\
  scan (Ast.tFix [id] 0) [recursive_actual 1] = false /\
  scan (Ast.tFix [id] 0) [recursive_actual 0; recursive_actual 1] = false /\
  scan (Ast.tFix [id] 0) [Ast.tRel 2] = false /\
  scan (Ast.tFix [bad_ty] 0) [recursive_actual 0] = false /\
  scan (Ast.tFix [bad] 0) [recursive_actual 0] = false /\
  scan (Ast.tFix [unary (Ast.tRel 5)] 0) [recursive_actual 0] = false /\
  scan (Ast.tFix [id; unary (Ast.tRel 5)] 0) [recursive_actual 0] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** A partial method contributes captured arguments before the call.
    Neither an unbound capture nor a bare mutual reference is safe. *)
Example partial_method_actuals :
  let scan f args := DirectList.scan 1 (stage_completed []) [0] true
    [Subterm [] [0]; Subterm [0] []] [] (Ast.tApp f args) in
  let first := lambda (lambda (Ast.tRel 1)) in
  let c := Ast.tConst ivec_kn [] in
  scan first [Ast.tRel 3; recursive_actual 0] = true /\
  scan first [Ast.tRel 4; recursive_actual 0] = false /\
  scan first [Ast.tRel 2; recursive_actual 0] = false /\
  scan first [Ast.tRel 3; recursive_actual 1] = false /\
  scan c [Ast.tRel 3; recursive_actual 0] = true /\
  scan c [recursive_actual 1] = false /\
  scan c [Ast.tRel 2; recursive_actual 0] = false /\
  scan c [dummy; dummy; dummy; dummy; recursive_actual 0] = true /\
  scan c [dummy; dummy; dummy; lambda (lambda (lambda (Ast.tRel 5))); Ast.tRel 0] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The second argument controls descent. Substitution changes the
    first argument and flattens the surrounding method's captured input. *)
Local Definition slots := [Subterm [] [0]; Subterm [0] []].
Local Definition replacements :=
  [Ast.tApp (lambda (lambda (Ast.tRel 1))) [Ast.tRel 0]; dummy].
Local Definition wrapped h :=
  Ast.tApp (Ast.tRel 3) [Ast.tApp (Ast.tRel 2) [Ast.tRel 4; Ast.tRel h]].

Lemma second_major_preserved h : h < 2 ->
  DirectList.scan 1 (stage_completed []) [1] true slots [] (Ast.subst replacements 3 (wrapped h)) =
  DirectList.scan 2 (stage_completed []) [1] true slots [] (wrapped h).
Proof.
  intro local. unfold wrapped.
  apply (MethodSubstitution.chain_scan (stage_completed []) [1] true slots replacements 1).
  apply (MethodSubstitution.method [1] slots replacements 1 0 (hd dummy replacements)); try reflexivity.
  constructor; [|constructor].
  apply (MethodSubstitution.recursive [1] slots replacements 1 0 1); [reflexivity| |].
  - change (Some (Ast.subst replacements 3 (Ast.tRel h)) = Some (Ast.tRel h)).
    cbn [Ast.subst]. now rewrite (proj2 (Nat.leb_gt 3 h) (Nat.lt_lt_succ_r _ _ local)).
  - constructor; [apply (MethodSubstitution.captured [1] slots replacements 1 1 dummy); reflexivity|].
    constructor; [apply MethodSubstitution.local; exact local|constructor].
Qed.

Example second_major_decisions :
  DirectList.scan 1 (stage_completed []) [1] true slots [] (Ast.subst replacements 3 (wrapped 0)) = true /\
  DirectList.scan 1 (stage_completed []) [1] true slots [] (Ast.subst replacements 3 (wrapped 1)) = false.
Proof. vm_compute. split; reflexivity. Qed.

(** A two-member block with two successive cases. At the second
    successor the locals occupy slots 0..2, the mutual definitions
    3 and 4, and the ambient method 5. Each member calls its sibling. *)
Local Definition siblings h :=
  let arm callee := unary (split_field (Ast.tRel 0)
    (split_field (Ast.tRel 0) (Ast.tApp (Ast.tRel 5)
      [Ast.tApp (Ast.tRel callee) [Ast.tRel h]]))) in
  [arm 3; arm 4].
Local Definition captured_method_args :=
  [Ast.tApp (lambda (lambda (Ast.tRel 1))) [Ast.tRel 0]].
Local Definition numbers := stage_completed
  (match trans_global_decls g_env.(declarations) with Some env => env | None => [] end).
Local Definition ambient_number := [Ast.Env.vass g_name dummy].

Module MS := MethodSubstitution.

Local Ltac split_arms :=
  apply MS.cases; [reflexivity|reflexivity|];
  intros [|[|[|i]]] br idx; try discriminate; injection idx as <-;
  [apply MS.leaf; reflexivity|].

Lemma sibling_fragment h : h < 3 ->
  MS.block numbers captured_method_args 1 (LeanGuard.block (siblings h)).
Proof.
  intro lt. unfold MS.block. constructor; [|constructor; [|constructor]].
  all: unfold MS.member; split; [reflexivity|]; split; [apply MS.bare|];
    split; [apply MS.here|]; apply MS.bind; [reflexivity|].
  all: split_arms.
  all: split_arms.
  all: apply MS.calls; apply (MS.method [0;0]
      [Subterm [] [0]; Subterm [] [0]; Subterm [0] []]
      captured_method_args 1 0 (hd dummy captured_method_args));
      [reflexivity|reflexivity|reflexivity|]; constructor; [|constructor].
  - apply (MS.recursive [0;0] [Subterm [] [0]; Subterm [] [0]; Subterm [0] []]
      captured_method_args 1 0 0); [reflexivity| |].
    + destruct h as [|[|[|h]]]; try reflexivity; lia.
    + constructor; [apply MS.local; exact lt|constructor].
  - apply (MS.recursive [0;0] [Subterm [] [0]; Subterm [] [0]; Subterm [0] []]
      captured_method_args 1 1 0); [reflexivity| |].
    + destruct h as [|[|[|h]]]; try reflexivity; lia.
    + constructor; [apply MS.local; exact lt|constructor].
Qed.


(** Substitution turns a variable-headed branch into an enabled rule.
    Reduction exposes the captured ambient variable. The two views differ
    even though the guard accepts the result. *)
Local Definition branch_method :=
  [unary (split_field (Ast.tRel 0) (Ast.tApp (Ast.tRel 3) [Ast.tRel 0]))].
Local Definition return_capture := [lambda (Ast.tRel 1)].

Example fresh_expansion :
  LeanGuard.block (MS.substitute return_capture branch_method) <>
    MS.substitute return_capture (LeanGuard.block branch_method) /\
  LeanGuard.rule 2 (Ast.subst return_capture 3 (Ast.tApp (Ast.tRel 3) [Ast.tRel 0])) = Ast.tRel 3.
Proof. vm_compute. split; congruence. Qed.

Example fresh_expansion_accepted u decl retro :
  @template_recursive_guard lean_template_guard u decl retro numbers false ambient_number
    (MS.substitute return_capture branch_method) = true.
Proof.
  apply MS.executable_subst; try reflexivity.
  unfold MS.block. constructor; [|constructor].
  unfold MS.member. split; [reflexivity|]. split; [apply MS.bare|].
  split; [apply MS.here|]. apply MS.bind; [reflexivity|]. split_arms.
  apply MS.calls. apply (MS.method [0] [Subterm [] [0]; Subterm [0] []]
    return_capture 1 0 (hd dummy return_capture)); try reflexivity.
  constructor; [apply MS.local; cbn; lia|constructor].
Qed.

Example branch_capture_limits :
  let test i := DirectList.guard 1 numbers
    [unary (split_field (Ast.tRel 0) (Ast.tRel i))] in
  test 2 = false /\ test 3 = true /\ test 4 = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example sibling_accept u decl retro :
  @template_recursive_guard lean_template_guard u decl retro numbers false ambient_number
    (MS.substitute captured_method_args (siblings 0)) = true.
Proof.
  apply MS.executable_subst; try reflexivity.
  apply sibling_fragment. lia.
Qed.

Example sibling_reject :
  DirectList.guard 1 numbers (MS.substitute captured_method_args (siblings 2)) = false.
Proof.
  rewrite (MS.guard_subst numbers captured_method_args 1 eq_refl (siblings 2)
    (sibling_fragment 2 ltac:(lia))). reflexivity.
Qed.

Example lambda_actuals :
  applied_scan (Ast.tRel 0) [recursive_actual 0] = true /\
  applied_scan (Ast.tApp (Ast.tRel 3) [Ast.tRel 0]) [recursive_actual 0] = false /\
  applied_scan dummy [recursive_actual 1] = false /\
  applied_scan dummy [Ast.tRel 2] = false /\
  applied_scan (lambda (Ast.tApp (Ast.tRel 4) [Ast.tRel 0]))
    [recursive_actual 0; Ast.tRel 0] = true /\
  applied_scan (lambda (Ast.tApp (Ast.tRel 4) [Ast.tRel 1]))
    [recursive_actual 0; Ast.tRel 0] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** A let-headed method may consume a decreasing call. Never erase a
    reference hidden in its value, type, body or another argument. *)
Example let_method_actuals :
  let scan f args := DirectList.scan 0 (stage_completed []) [0] true
    [Subterm [] [0]; Subterm [0] []] [] (Ast.tApp f args) in
  let id := lambda (Ast.tRel 0) in
  let method := Ast.tLetIn g_name id dummy (Ast.tRel 0) in
  scan method [recursive_actual 0] = true /\
  scan method [recursive_actual 1] = false /\
  scan method [recursive_actual 0; recursive_actual 1] = false /\
  scan method [Ast.tRel 2] = false /\
  scan (Ast.tLetIn g_name (recursive_actual 1) dummy id) [recursive_actual 0] = false /\
  scan (Ast.tLetIn g_name id (Ast.tRel 2) (Ast.tRel 0)) [recursive_actual 0] = false /\
  scan (Ast.tLetIn g_name id dummy (Ast.tRel 3)) [recursive_actual 0] = false /\
  scan (Ast.tLetIn g_name id dummy (Ast.tRel 4)) [recursive_actual 0] = false /\
  scan (split_field (Ast.tRel 0) id) [recursive_actual 0] = true /\
  scan (split_field (Ast.tRel 0) (Ast.tRel 3)) [recursive_actual 0] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The ambient variable follows two locals, the recursive binder
    and the method binder. Reject the recursive binder and dangling
    indices, regardless of whether the result is used. *)
Example captured_method :
  let scan f x := DirectList.scan 1 (stage_completed []) [0] true
    [Subterm [] [0]; Subterm [0] []] [] (Ast.tApp f [recursive_actual x]) in
  scan (lambda (Ast.tRel 4)) 0 = true /\
  scan (lambda (Ast.tRel 4)) 1 = false /\
  scan (lambda (Ast.tRel 3)) 0 = false /\
  scan (lambda (Ast.tRel 5)) 0 = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Template flattens [(fun g => g) id (f j)]. The returned function
    must be independent of the recursive block, even with arguments left. *)
Example higher_order_actuals :
  let id := lambda (Ast.tRel 0) in
  applied_scan (Ast.tRel 0) [id; recursive_actual 0] = true /\
  applied_scan (Ast.tRel 0) [id; recursive_actual 1] = false /\
  applied_scan (Ast.tRel 0) [lambda (Ast.tApp (Ast.tRel 3) [Ast.tRel 0]); recursive_actual 0] = false /\
  applied_scan (Ast.tRel 0) [Ast.tRel 2; recursive_actual 0] = false /\
  applied_scan (Ast.tRel 3) [id; recursive_actual 0] = false /\
  applied_scan (Ast.tRel 4) [id; recursive_actual 0] = false /\
  applied_scan (Ast.tApp (Ast.tRel 0) [Ast.tRel 1]) [id; recursive_actual 0] = true /\
  applied_scan (Ast.tApp (Ast.tRel 0) [Ast.tRel 3]) [id; recursive_actual 0] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** One local, two mutually recursive definitions and one outer variable.
    A pending argument cannot bypass the check of a local fixpoint. *)
Example returned_head_scope :
  let pending := DirectList.scan 1 (stage_completed []) [0;0] true [Unknown] [Unknown] in
  pending (Ast.tRel 0) = true /\
  pending (Ast.tRel 1) = false /\
  pending (Ast.tRel 2) = false /\
  pending (Ast.tRel 3) = true /\
  pending (Ast.tRel 4) = false /\
  pending (Ast.tFix [unary (Ast.tRel 0)] 0) = false /\
  pending (Ast.tFix [unary (Ast.tRel 0); unary (Ast.tRel 0)] 0) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The argument of the unapplied lambda has unknown provenance. A bare
    function receives no descent privilege, even at its exact arity. *)
Local Definition under_lambda actual :=
  DirectList.scan 0 (stage_completed []) [0] true [FunctionalField 1 [0]] []
    (lambda (Ast.tApp (Ast.tRel 2) [actual])).

Example raw_function_rejected :
  under_lambda (Ast.tApp (Ast.tRel 1) [Ast.tRel 0]) = false /\
  under_lambda (Ast.tRel 0) = false /\
  under_lambda (Ast.tRel 1) = false /\
  under_lambda (Ast.tApp (Ast.tRel 1) []) = false /\
  under_lambda (Ast.tApp (Ast.tRel 1) [Ast.tRel 0; Ast.tRel 0]) = false /\
  under_lambda (Ast.tApp (Ast.tRel 1) [Ast.tRel 2]) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The original direct checker still handles this recursive function. *)
Example functional_requires_original_guard :
  direct 1 (map template_erased_definition functional) = false.
Proof. vm_compute. reflexivity. Qed.
(** A nested auxiliary may itself start with an authenticated fold. *)
Local Definition fold_member arg :=
  let step := lambda (lambda (lambda (Ast.tApp (Ast.tRel 4) [Ast.tRel arg]))) in
  unary (Ast.tApp (Ast.tConst ivec_kn []) [dummy;dummy;dummy;step;Ast.tRel 0]).

Example major_fold :
  direct 1 [fold_member 2] = true /\
  direct 0 [fold_member 2] = false /\
  direct 1 [fold_member 0] = false /\
  direct 1 [fold_member 1] = false /\
  direct 1 [fold_member 3] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** A lambda domain may refer to a local or outer type. Both recursive
    members and the first dangling index are forbidden. *)
Example domain_scope :
  let test := fun i =>
    DirectList.scan 1 (stage_completed []) [0;0] true [Unknown] [Unknown]
      (Ast.tLambda g_name (Ast.tRel i) (Ast.tRel 0)) in
  test 0 = true /\ test 1 = false /\ test 2 = false /\
  test 3 = true /\ test 4 = false.
Proof. vm_compute. repeat split; reflexivity. Qed.
End FoldTests.
