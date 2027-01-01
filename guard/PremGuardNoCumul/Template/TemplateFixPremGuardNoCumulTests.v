(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC.ElimGuard Require PCUICFixElimGuardTests.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification.
From MetaRocq.SafeChecker.PremGuardNoCumul Require Import TemplateFixPremGuardNoCumul.

Import PCUICEnvironment.
Module Fixtures := PCUICFixElimGuardTests.
Local Open Scope bs_scope.

Local Definition nat_env := Fixtures.test_env.
Local Definition staged := stage_completed
  (option_default id (trans_global_decls nat_env.1.(declarations)) []).
Local Definition name := Fixtures.test_name.
Local Definition nat_type := Ast.tInd Fixtures.nat_ind [].
Local Definition zero := Ast.tConstruct Fixtures.nat_ind 0 [].
Local Definition cast t A := Ast.tCast t Cast A.

Local Definition copy (domain successor_branch : Ast.term) : TemplateBasicAst.def Ast.term :=
  let entry := Ast.tCase (mk_case_info Fixtures.nat_ind 0 Relevant)
    {| Ast.puinst := []; Ast.pparams := []; Ast.pinvert := None;
       Ast.pcontext := [name]; Ast.preturn := nat_type |}
    (Ast.tRel 0)
    [{| Ast.bcontext := []; Ast.bbody := zero |};
     {| Ast.bcontext := [name]; Ast.bbody := successor_branch |}] in
  {| TemplateBasicAst.dname := name; TemplateBasicAst.rarg := 0;
     TemplateBasicAst.dtype := Ast.tProd name nat_type nat_type;
     TemplateBasicAst.dbody := Ast.tLambda name domain entry |}.

Local Definition checked (member : TemplateBasicAst.def Ast.term) :=
  check_raw_fix nat_env.1.(universes) nat_env.2 staged [member].

(** [f] is two binders out in the successor branch. The type computes
    to [nat], and its argument can survive in the reconstructed type. *)
Local Definition test_family (argument : nat) :=
  Ast.tApp (Ast.tLambda name nat_type nat_type)
    [Ast.tApp (Ast.tRel 2) [Ast.tRel argument]].

Example guarded_call_in_cast_target :
  checked (copy nat_type (cast zero (test_family 0))) = true.
Proof. vm_compute. reflexivity. Qed.

Example unguarded_call_in_cast_target :
  checked (copy nat_type (cast zero (test_family 1))) = false.
Proof. vm_compute. reflexivity. Qed.

Example nested_cast_target_still_checked :
  checked (copy nat_type (cast zero (cast nat_type (test_family 1)))) = false.
Proof. vm_compute. reflexivity. Qed.

Example cast_target_cannot_borrow_the_outer_spine :
  checked (copy nat_type (Ast.tApp (cast (Ast.tRel 2) (Ast.tRel 2)) [Ast.tRel 0])) = false.
Proof. vm_compute. reflexivity. Qed.

Example cast_on_recursive_head :
  let function_type := Ast.tProd name nat_type nat_type in
  checked (copy nat_type (Ast.tApp (cast (Ast.tRel 2) function_type) [Ast.tRel 0])) = true.
Proof. vm_compute. reflexivity. Qed.

Example cast_on_structural_argument :
  checked (copy nat_type (Ast.tApp (Ast.tRel 2) [cast (Ast.tRel 0) nat_type])) = true.
Proof. vm_compute. reflexivity. Qed.

Example entry_domain_has_no_hidden_recursive_dependency :
  checked (copy (cast nat_type (Ast.tRel 0)) zero) = false.
Proof. vm_compute. reflexivity. Qed.

Example cast_around_entry_telescope_has_no_recursive_dependency :
  let member := copy nat_type zero in
  let entry_type := member.(TemplateBasicAst.dtype) in
  checked (TemplateBasicAst.map_def id (fun t => cast t entry_type) member) = true /\
  checked (TemplateBasicAst.map_def id (fun t => cast t (Ast.tRel 0)) member) = false.
Proof. vm_compute. split; reflexivity. Qed.

Example uniform_parameter_cast_target_depends_on_index :
  let base := Ast.tSort Sort.type0 in
  let parameter := Ast.tLetIn name base base
    (cast base (Ast.tLetIn name (Ast.tRel 1) base base)) in
  let signature := Ast.tProd name base
    (Ast.tProd name (Ast.tApp nat_type [parameter; Ast.tRel 0]) base) in
  let member := {| TemplateBasicAst.dname := name; TemplateBasicAst.dtype := signature;
    TemplateBasicAst.dbody := base; TemplateBasicAst.rarg := 1 |} in
  uniform_cast_targets_avoid 1 0 member = false.
Proof. reflexivity. Qed.

From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICGuardSpecification
  PCUICPositivityDefault PCUICComparisonPositivity PCUICEnvUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICBodyWeakeningEnv.
From MetaRocq.PCUIC.PremGuardNoCumul Require
  PCUICFixPremGuardNoCumul PCUICFixPremGuardNoCumulCorrect.
From MetaRocq.SafeChecker Require Import TemplateGuardSoundness TemplateDirectInductiveCorrectness.
From MetaRocq.SafeChecker.PremGuardNoCumul Require Import TemplateFixPremGuardNoCumulInstance.
From Partial Require Import Util Partial.

Module P := PCUICFixPremGuardNoCumul.
Module T := TemplateFixPremGuardNoCumul.

Section CheckerInstance.

  Example premguard_correctness_resolves :
    @GuardCheckerCorrect prop_noncumulative_checker_flags P.prem_guard_checker.
  Proof. typeclasses eauto. Qed.

  Example premguard_body_stability_resolves :
    @GuardBodyStable sprop_noncumulative_checker_flags P.prem_guard_checker.
  Proof. typeclasses eauto. Qed.

  Context (prop_assumptions :
    @direct_kernel_assumptions prop_noncumulative_checker_flags P.prem_guard_checker
      (@pcuic_positivity_criterion prop_noncumulative_checker_flags P.prem_guard_checker)
      (@comparison_positivity_stable prop_noncumulative_checker_flags P.prem_guard_checker
        (PCUICFixPremGuardNoCumulCorrect.prem_guard_checker_correct))).
  Context (sprop_assumptions :
    @direct_kernel_assumptions sprop_noncumulative_checker_flags P.prem_guard_checker
      (@pcuic_positivity_criterion sprop_noncumulative_checker_flags P.prem_guard_checker)
      (@comparison_positivity_stable sprop_noncumulative_checker_flags P.prem_guard_checker
        (PCUICFixPremGuardNoCumulCorrect.prem_guard_checker_correct))).

  Example prop_certificate :
    @reconstruction_kernel_environment_certificate_with_flags
      P.prem_guard_checker T.prem_guard_checker prop_noncumulative_checker_flags.
  Proof. exact (prem_guard_certificate false prop_assumptions). Qed.

  Example sprop_certificate :
    @reconstruction_kernel_environment_certificate_with_flags
      P.prem_guard_checker T.prem_guard_checker sprop_noncumulative_checker_flags.
  Proof. exact (prem_guard_certificate true sprop_assumptions). Qed.

  Fail Check (prem_guard_certificate true prop_assumptions).
  Fail Check (prem_guard_certificate false sprop_assumptions).

  Context (cumulative_assumptions :
    @direct_kernel_assumptions prop_checker_flags P.prem_guard_checker
      (@pcuic_positivity_criterion prop_checker_flags P.prem_guard_checker)
      (@comparison_positivity_stable prop_checker_flags P.prem_guard_checker
        (PCUICFixPremGuardNoCumulCorrect.prem_guard_checker_correct))).

  Fail Check (prem_guard_soundness cumulative_assumptions eq_refl).
  Fail Check (prem_guard_certificate false cumulative_assumptions).

  Example direct_checker_is_defined raw : defined (run_direct false raw).
  Proof. exact (run_direct_defined false prop_assumptions raw). Qed.

  (** Exercise the public soundness entry points with the same certificate. *)
  Local Definition direct_sound := run_direct_sound false prop_assumptions.
  Local Definition nested_sound := run_nested_sound false prop_assumptions.
  Local Definition sealed_sound := run_sealed_sound true sprop_assumptions.
  Local Definition ln_sound := run_ln_sound false prop_assumptions.
  Local Definition ln_sealed_sound := run_ln_sealed_sound true sprop_assumptions.
End CheckerInstance.

From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateConversion TemplateConversionBackend TemplateConversionTwoContexts TemplateDirectEnvCheck
  TemplateLNKernelTyping TemplateLNKernelReadback.

Module LNTyping := TemplateLNKernelTyping.TemplateLNKernelTyping.
Module LNReadback := TemplateLNKernelReadback.TemplateLNKernelReadback.

Local Definition test_declarations :=
  option_default id (trans_global_decls nat_env.1.(declarations)) [].
Local Definition instance_universes :=
  template_environment_universes_with false UnivConstraintSet.empty
    nat_env.1.(retroknowledge) (template_summary_of test_declarations).
Local Definition instance_guard :=
  @template_recursive_guard T.prem_guard_checker
    nat_env.1.(universes) nat_env.2 nat_env.1.(retroknowledge) staged.

(** Supply the observations from signature and body checking to the recursive
    workers. The remaining check must use the original block's cast target. *)
Local Definition run_direct_recursive (member : TemplateBasicAst.def Ast.term) :=
  @direct_recursive test_declarations instance_universes
    (@template_backend_driver _ _ (template_completed_backend test_declarations instance_universes)) instance_guard
    [] false [member]
    [(member, (fun _ => p_ret (Some (Ast.tSort Sort.type0, Some Sort.type0)),
               fun _ _ => p_ret (Some tt)))] 0.

Local Definition run_ln_recursive (member : TemplateBasicAst.def Ast.term) :=
  LNTyping.finish_recursive instance_guard [] false [member] [member] 0.

Local Ltac observe_worker :=
  first [ solve [apply hasdef_ret]
        | solve [apply template_backend_graph_value; repeat constructor]
        | eapply hasdef_bind; [observe_worker | cbv beta iota zeta; observe_worker] ].

Example direct_recursive_worker_checks_cast_target :
  let good := copy nat_type (cast zero (test_family 0)) in
  let bad := copy nat_type (cast zero (test_family 1)) in
  (run_direct_recursive good ↦ Some (TemplateBasicAst.dtype good)) /\
  (run_direct_recursive bad ↦ None).
Proof.
  cbv zeta.
  split; unfold run_direct_recursive, direct_recursive;
    cbn [direct_recursive_types direct_recursive_bodies direct_recursive_definitions];
    unfold direct_sort, direct_head, direct_bind;
    observe_worker.
Qed.

Example ln_recursive_worker_checks_cast_target :
  let good := copy nat_type (cast zero (test_family 0)) in
  let bad := copy nat_type (cast zero (test_family 1)) in
  (run_ln_recursive good ↦ Some (LNReadback.read 0 (TemplateBasicAst.dtype good))) /\
  (run_ln_recursive bad ↦ None).
Proof.
  cbv zeta.
  split; apply hasdef_ret.
Qed.

Local Lemma premguard_empty_universes : on_global_univs ContextSet.empty.
Proof.
  repeat split.
  - intros c member. exfalso. now apply UnivConstraintSet.empty_spec in member.
  - intros l member. unfold global_levels in member. cbn in member.
    apply LevelSet.singleton_spec in member. now subst l.
  - exists {| valuation_mono := fun _ => xH; valuation_poly := fun _ => 0 |}.
    intros c member. exfalso. now apply UnivConstraintSet.empty_spec in member.
Qed.

Example direct_and_ln_accept_empty_environment :
  (run_direct false Ast.Env.empty_global_env ↦ Some Ast.Env.empty_global_env) /\
  (run_ln true Ast.Env.empty_global_env ↦ Some Ast.Env.empty_global_env).
Proof.
  split;
    change
      ((if on_global_univs_dec ContextSet.empty then
          direct_bind (p_ret (Some [])) (fun declarations =>
            p_ret (Some (direct_prefix ContextSet.empty
              Ast.Env.empty_global_env.(Ast.Env.retroknowledge) declarations)))
        else p_ret None) ↦ Some Ast.Env.empty_global_env);
    destruct (on_global_univs_dec ContextSet.empty) as [_|bad].
  all: try contradiction (bad premguard_empty_universes).
  all: unfold direct_bind; eapply hasdef_bind; apply hasdef_ret.
Qed.
