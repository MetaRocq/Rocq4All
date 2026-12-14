(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard.
Import ListNotations.

Local Definition run defs :=
  match trans_global_decls g_env.(declarations) with
  | Some ds => nested_structural_fix_guard (stage_completed ds)
      (map template_erased_definition defs)
  | None => false
  end.

Example accepts_successor_field : run structural = true.
Proof. vm_compute. reflexivity. Qed.

Example accepts_fully_applied_functional_field : run functional = true.
Proof. vm_compute. reflexivity. Qed.

Example rejects_nondecreasing_or_unsaturated_calls :
  forallb (fun defs => negb (run defs))
    [on_itself; on_bigger; on_scrutinee; on_outer; unapplied; under_applied; no_lambda]
    = true.
Proof. vm_compute. reflexivity. Qed.

Example functional_provenance_requires_exact_arity :
  let ctx := [FunctionalField 1 [0]] in
  descends 0 (observe [] ctx (Ast.tRel 0)) = false /\
  descends 0 (observe [] ctx (Ast.tApp (Ast.tRel 0) [Ast.tRel 1])) = true /\
  descends 0 (observe [] ctx (Ast.tApp (Ast.tRel 0) [Ast.tRel 1; Ast.tRel 2])) = false.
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
