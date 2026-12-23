(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateDirectEnvCheck
  TemplateConversionFoundations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import ReadbackEnvironment NestedCertificate StagedReadback.
Import TemplateConversionContexts.

Module EnvironmentTests.
Module R := ReadbackEnvironment.
Module E := Ast.Env.
Local Existing Instance sprop_checker_flags.
Local Instance gc : GuardChecker := NestedCertificate.policy (fun _ _ => False).

Definition field := vass g_name g_sort natT.
Definition ctor_at (n : ident) args : constructor_body :=
  {| cstr_name := n; cstr_args := args; cstr_indices := [];
     cstr_type := it_mkProd_or_LetIn args g_sort natT;
     cstr_arity := context_assumptions args |}.
Definition numbers := block_with
  {| ind_name := "nat"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
     ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny;
     ind_ctors := [ctor_at "O" []; ctor_at "S" [field]];
     ind_projs := []; ind_relevance := Relevant |}.
Definition raw := trans_global_decl nat_kn (InductiveDecl numbers).
Definition u := empty_global_env.(universes).
Definition r := empty_global_env.(retroknowledge).
Definition cache := match raw with
  | Some d => R.extend u r [] nat_kn d
  | None => []
  end.

Example cache_successor : (cache == [(nat_kn,InductiveDecl numbers)]) = true.
Proof. vm_compute. reflexivity. Qed.

Definition arm := case_nat_at
  {| puinst := g_inst; pparams := []; pindices := []; psort := g_sort;
     pcontext := [field]; preturn := natT |} (tRel 0).
Definition chain i := fix1 0 (tLambda g_name g_sort g_sort natT natT
  (arm (arm (tApp g_name g_sort g_sort natT natT (tRel 3) (tRel i))))).
Definition inputs := match raw with Some d => [(nat_kn,d)] | None => [] end.
Definition accepts ds i := R.guard StagedReadback.decision ds u Monomorphic_ctx r
  (stage_completed inputs) false [] (map template_erased_definition (chain i)).

Example needs_prefix : accepts [] 0 = false /\ accepts cache 0 = true.
Proof. vm_compute. split; reflexivity. Qed.

Example nondecreasing : accepts cache 2 = false.
Proof. vm_compute. reflexivity. Qed.

(** In the zero branch the two innermost binders are the argument
    and the recursive function. The next one is the captured variable. *)
Definition capture base i := fix1 0 (tLambda g_name g_sort g_sort natT natT
  (tCase (mk_case_info (mkInd nat_kn 0) 0 Relevant)
    {| puinst := g_inst; pparams := []; pindices := []; psort := g_sort;
       pcontext := [field]; preturn := natT |} (tRel 0)
    [mk_branch [] base; mk_branch [field]
      (tApp g_name g_sort g_sort natT natT (tRel 2) (tRel i))])).
Definition accepts_in Γ mf := R.guard StagedReadback.decision cache u Monomorphic_ctx r
  (stage_completed inputs) false (trans_local Γ)
  (map template_erased_definition mf).
Definition captured Γ base i := accepts_in Γ (capture base i).
Definition arrow := tProd g_name g_sort g_sort natT natT.
Definition method := vass g_name g_sort arrow.
Definition use_method := tApp g_name g_sort g_sort natT natT (tRel 2) zero.

(** Two successive matches, followed by applying the captured method
    to the result of the recursive call. *)
Definition apply_nat f a := tApp g_name g_sort g_sort natT natT f a.
Definition nested_method i := fix1 0 (tLambda g_name g_sort g_sort natT natT
  (arm (arm (apply_nat (tRel 4) (apply_nat (tRel 3) (tRel i)))))).

Example nested_capture : accepts_in [method] (nested_method 0) = true.
Proof. vm_compute. reflexivity. Qed.

Example wrong_nested_capture : accepts_in [field] (nested_method 0) = false.
Proof. vm_compute. reflexivity. Qed.

Example outer_variable : captured [field] (tRel 2) 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example outer_function : captured [method] use_method 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example second_variable : captured [method; field] (tRel 3) 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example swapped_variables : captured [field; method] (tRel 3) 0 = false.
Proof. vm_compute. reflexivity. Qed.

Example let_variable : captured [vdef g_name g_sort zero natT] (tRel 2) 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example missing_variable : captured [] (tRel 2) 0 = false.
Proof. vm_compute. reflexivity. Qed.

Example wrong_type : captured [method] (tRel 2) 0 = false.
Proof. vm_compute. reflexivity. Qed.

Example captured_nondecreasing : captured [field] (tRel 2) 1 = false.
Proof. vm_compute. reflexivity. Qed.

Definition name : kername := (MPfile ["StructuralGuard"], "chain").
Definition definition ty body : constant_body :=
  {| cst_type := ty; cst_body := Some body;
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None;
     cst_height := 1; cst_abbrev := false; cst_opaque := false |}.
Definition named ty body := (name,E.ConstantDecl (trans_constant_body (definition ty body))).
Definition constant i := named arrow (tFix (chain i) 0).
Definition environment i := direct_prefix u r (constant i :: inputs).
(** Extract the partial computations to exercise the entire fold. *)
Definition run i := R.run (fun _ _ => False) (environment i).
Definition duplicate i := R.run (fun _ _ => False)
  (direct_prefix u r (constant i :: constant i :: inputs)).
Definition forward_reference i := R.run (fun _ _ => False)
  (direct_prefix u r (inputs ++ [constant i])).
Definition check_body ty body := R.run (fun _ _ => False)
  (direct_prefix u r (named ty body :: inputs)).
Definition enclosing_run A mf := check_body (tProd g_name g_sort g_sort A arrow)
  (tLambda g_name g_sort g_sort A arrow (tFix mf 0)).
Definition let_run i := check_body arrow
  (tLetIn g_name g_sort zero natT (tFix (capture (tRel 2) i) 0) arrow).
Definition two_run i :=
  let ty := tProd g_name g_sort g_sort arrow arrow in
  check_body (tProd g_name g_sort g_sort natT ty)
    (tLambda g_name g_sort g_sort natT ty
      (tLambda g_name g_sort g_sort arrow arrow (tFix (capture (tRel 3) i) 0))).
Definition variable_run i := enclosing_run natT (capture (tRel 2) i).
Definition method_run i := enclosing_run arrow (capture use_method i).
Definition mismatch_run i := enclosing_run arrow (capture (tRel 2) i).
Definition nested_run i := enclosing_run arrow (nested_method i).
End EnvironmentTests.
