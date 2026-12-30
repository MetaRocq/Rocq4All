(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard PCUICGuardCorrectSpec.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateConversionFoundations TemplateDirectCheckEliminations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import NestedCertificate NestedReadback StagedReadback.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests PCUICLeanGuard.
Module EnumerationTest.
Local Existing Instance sprop_checker_flags.
Local Instance gc : GuardChecker := NestedCertificate.policy (fun _ _ => False).
Local Definition one := StagedReadback.constructor_at nat_kn [] 0
  {| Ast.Env.cstr_name := "one"; Ast.Env.cstr_args := [];
     Ast.Env.cstr_indices := []; Ast.Env.cstr_type := Ast.tRel 0; Ast.Env.cstr_arity := 0 |}.
Local Definition two := StagedReadback.constructor_at nat_kn [] 0
  {| Ast.Env.cstr_name := "two"; Ast.Env.cstr_args := [];
     Ast.Env.cstr_indices := []; Ast.Env.cstr_type := Ast.tRel 0; Ast.Env.cstr_arity := 0 |}.
Local Definition md := block_with (body_with "enum" [one;two]).
Local Definition Σ := empty_ext (add_global_decl empty_global_env (nat_kn,InductiveDecl md)).
Local Definition ds := GuardStage.stage Σ.1.(declarations).
Local Definition arm t := tCase (mk_case_info (mkInd nat_kn 0) 0 Relevant)
  {| pparams := []; pindices := []; psort := g_sort; puinst := g_inst;
     pcontext := [vass g_name g_sort natT]; preturn := natT |} (tRel 0) [mk_branch [] t; mk_branch [] zero].
Local Definition example := fix1 0 (tLambda g_name g_sort g_sort natT natT (arm zero)).
Local Definition raw := (map template_erased_definition example).
Local Definition run := @template_recursive_guard (StagedReadback.nested (fun _ _ => False))
  Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false.
Example enumeration : run [] raw = true.
Proof. vm_compute. reflexivity. Qed.

Example local_method :
  let body := arm (tApp g_name g_sort g_sort natT natT (tFix example 0) (tRel 0)) in
  let outer := fix1 0 (tLambda g_name g_sort g_sort natT natT body) in
  run [] (map template_erased_definition outer) = true.
Proof. vm_compute. reflexivity. Qed.

Example no_descent :
  let body := arm (tApp g_name g_sort g_sort natT natT (tRel 1) (tRel 0)) in
  let outer := fix1 0 (tLambda g_name g_sort g_sort natT natT body) in
  run [] (map template_erased_definition outer) = false.
Proof. vm_compute. reflexivity. Qed.
End EnumerationTest.

From MetaRocq.SetModel Require Import SetTheory MultipleBlocksTests.
Module AutomaticReadbackTests (Z : IZFU) (C : ChoiceOp Z).
Module T := CombinedExample Z C.
Module B := T.B.
Module U := T.U.
Local Existing Instance sprop_checker_flags.
Local Instance policy : GuardChecker := B.checker 8 T.blocks.
Local Abbreviation E := T.M.local_env.
Local Definition check Γ mf := B.automatic_run 8 T.blocks E
  T.M.staged_numbers Γ false (trans_local Γ) (map template_erased_definition mf).

Example open_block : check T.R.ambient U.captured = true.
Proof. vm_compute. reflexivity. Qed.
Example nested_mutual : check T.R.ambient (PCUICGuardCorrectSpec.inst_mfix U.captured T.inner) = true.
Proof. vm_compute. reflexivity. Qed.
Example local_predecessor : check [] U.T.replaced = true.
Proof. vm_compute. reflexivity. Qed.
Example wrong_context : check [] U.captured = false.
Proof. vm_compute. reflexivity. Qed.

Example looping : check [] U.T.unsafe_method = false.
Proof. vm_compute. reflexivity. Qed.

Example staged_rejects_successor_field :
  @template_recursive_guard (StagedReadback.nested (fun _ _ => False))
    E.1.(universes) E.2 E.1.(retroknowledge) T.M.staged_numbers false []
    (map template_erased_definition U.T.replaced) = false.
Proof. vm_compute. reflexivity. Qed.

(** The readback theorem is conditional on the typed domain obligations
    of the registry, as the tests of [MultipleBlocksTests] are. *)
Section TypedDomains.
Hypothesis domains : T.typed_domains T.blocks.

Theorem recovered Γ raw :
  direct_recursive_witness_at (Σ:=E)
    (B.automatic_run 8 T.blocks E T.M.staged_numbers Γ) Γ false raw.
Proof. apply B.automatic_blocks. exact domains. Qed.
End TypedDomains.
End AutomaticReadbackTests.

From MetaRocq.SafeChecker Require Import TemplateStaged.
From MetaRocq.PCUIC Require Import PCUICWfUniverses PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory ReplayObligations ModelLeanGuardTests LeanGuardBoundary.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests PCUICLeanGuard.

Module HiddenField (Z : IZFU) (C : ChoiceOp Z).
Module R := ReplayTests Z C.
Module Original := R.MethodSubstitution.
Local Existing Instance sprop_checker_flags.

(** A reflexive universe lift is invisible to Template, including in
    the type of the successor field. *)
Local Definition lifted := tUp g_sort g_sort natT.
Local Definition number := vass g_name g_sort lifted.
Local Definition numbers : one_inductive_body :=
  {| ind_name := "nat"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
     ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny;
     ind_ctors := [Original.mk_ctor "O" [] [] natT; Original.mk_ctor "S" [number] [] natT];
     ind_projs := []; ind_relevance := Relevant |}.
Local Definition nums := block_with numbers.
Local Definition prefix := add_global_decl empty_global_env (nat_kn, InductiveDecl nums).

Section Typed.
Context {gc : GuardChecker}.
Local Abbreviation Ar := (arities_env (empty_ext empty_global_env) nat_kn nums).
Lemma lifted_field : Ar ⨾ [] ⊢ lifted : tSort g_sort.
Proof.
  apply type_Up.
  - apply (ReplayObligations.check_sound Ar 8); [constructor|reflexivity].
  - apply wf_sort_type0.
  - apply leq_sort_refl.
Qed.
Local Ltac verify w :=
  apply (ReplayObligations.check_sound _ 8); [apply w|vm_compute; reflexivity].
Local Ltac sorted s :=
  split; [exact tt|]; exists s; split;
    [verify (@localenv_nil)|constructor; split; [exact I|reflexivity]].
Local Ltac field := apply ReplayObligations.checked_binder; [reflexivity|exact lifted_field].

Lemma numbers_ok :
  on_inductive (lift_typing typing) (empty_ext empty_global_env) nat_kn nums.
Proof.
  refine {| onInductives := _; onParams := _; onNpars := _; onVariance := _; onNparsRec := _ |}.
  - constructor; [|constructor]. refine {| ind_cunivs := [[];[g_sort]] |}.
    + reflexivity.
    + reflexivity.
    + sorted (Sort.super g_sort).
    + constructor; [|constructor; [|constructor]].
      * constructor; try reflexivity; [sorted g_sort|constructor].
      * constructor; try reflexivity.
        -- split; [exact tt|]. exists (Sort.sort_of_product g_sort g_sort).
           split; [|constructor; split; [exact I|reflexivity]].
           apply (type_Prod Ar [] g_name lifted natT g_sort g_sort); [field|].
           apply (ReplayObligations.check_sound Ar 8); [constructor; [constructor|field]|reflexivity].
        -- split; [exact tt|]. split; [field|constructor; reflexivity].
        -- constructor.
    + exact tt.
    + split; constructor; [left; reflexivity|].
      repeat first [right; apply leq_sort_refl | constructor].
    + reflexivity.
  - constructor.
  - reflexivity.
  - reflexivity.
  - constructor.
  - exact (bodies_sorts_uniform_singleton _).
  - reflexivity.
  - right. constructor; [|constructor].
    constructor; [apply cpc_outer_conclusion; constructor|].
    constructor; [|constructor]. apply cpc_outer_product.
    + apply cpa_up. apply cpa_recursive with (body:=numbers); [reflexivity|constructor|split; reflexivity].
    + apply cpc_outer_conclusion. constructor.
  - repeat constructor.
Qed.

Local Definition local_env := empty_ext prefix.
Lemma prefix_wf : wf local_env.
Proof.
  assert (empty : wf_ext (empty_ext empty_global_env)).
  { apply on_global_env_ext_empty_ext. split; [exact LeanGuardBoundary.LeanGuardBoundary.environment_wf.1|constructor]. }
  split; [exact empty.1.1|].
  constructor; [constructor|]. constructor;
    [constructor|exact (unbox empty.2)|exact numbers_ok].
Qed.

Theorem ambiguous :
  wf Original.local_env × wf local_env × (
  GuardStage.stage Original.prefix.(declarations) = GuardStage.stage prefix.(declarations) /\
  Original.prefix.(declarations) <> prefix.(declarations)).
Proof.
  split; [apply Original.prefix_wf|]. split; [apply prefix_wf|].
  split; [reflexivity|discriminate].
Qed.

(** Exact reconstruction cannot hold even when both input environments
    are well formed. This only rules out exact inversion. *)
Theorem no_inverse
    (read : TemplateStaged.template_staged_declarations -> global_declarations)
    (complete : forall Σ : global_env_ext, wf Σ ->
      read (GuardStage.stage Σ.1.(declarations)) = Σ.1.(declarations)) : False.
Proof.
  destruct ambiguous as [a [b [same ne]]]. apply ne.
  exact (eq_trans (eq_sym (complete _ a)) (eq_trans (f_equal read same) (complete _ b))).
Qed.
End Typed.

Section Compatible.
Local Instance policy : GuardChecker := NestedCertificate.policy (fun _ _ => False).
Local Instance laws : PCUICGuardSpecification.GuardCheckerCorrect :=
  NestedCertificate.C.correct (fun _ _ => False) sprop_checker_flags.
Local Definition staged := GuardStage.stage prefix.(declarations).
Local Definition chain := fix1 0 (R.lam_nat natT
  (R.X.target_case 1 (R.X.target_case 2 (R.apply_nat (tRel 3) (tRel 0))))).
Local Definition source := map template_erased_definition chain.
Local Definition run (Σ : global_env_ext) :=
  @template_recursive_guard (StagedReadback.annotated (fun _ _ => False) Σ.1.(declarations))
    Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) staged false [].

Example compatible :
  run Original.local_env source = true /\ run local_env source = true.
Proof. vm_compute. split; reflexivity. Qed.

Local Definition pred := fix1 0 (R.lam_nat natT (R.X.target_case 1 (tRel 0))).
Local Definition wrapped method arg := map template_erased_definition
  (fix1 0 (R.lam_nat natT (R.X.target_case 1 (R.X.target_case 2
    (R.apply_nat method (R.apply_nat (tRel 3) (tRel arg))))))).
Local Definition local_method := wrapped (tFix pred 0) 0.
Local Definition loop := fix1 0 (R.lam_nat natT (R.apply_nat (tRel 1) (tRel 0))).

Example compatible_method :
  run Original.local_env local_method = true /\ run local_env local_method = true.
Proof. vm_compute. split; reflexivity. Qed.

Example reject_bad_calls :
  run local_env (wrapped (tFix pred 0) 2) = false /\
  run local_env (wrapped (tFix loop 0) 0) = false.
Proof. vm_compute. split; reflexivity. Qed.

Definition represents (Σ : global_env_ext) raw :=
  ∥ ∑ out : mfixpoint, ProofProduct
    (map template_erased_definition out = raw)
    (forall n d, nth_error out n = Some d -> Σ ⨾ [] ⊢ tFix out n : d.(dtype)) ∥.

(** The typing of a recovered block is conditional on the typed domain
    obligations of the blocks the decision accepts. *)
Hypothesis domains : CandidateTyping.CandidateTyping.domains_typed StagedReadback.decision.

Lemma typed (Σ : global_env_ext) raw : wf Σ -> run Σ raw = true -> represents Σ raw.
Proof.
  intro well. exact (StagedReadback.prefix_sound _
    (StagedReadback.decision_sound (fun _ _ => False)) domains
    Σ staged [] raw well ltac:(constructor)).
Qed.

Theorem both_typed :
  represents Original.local_env local_method /\ represents local_env local_method.
Proof.
  split.
  - exact (typed _ _ Original.prefix_wf (proj1 compatible_method)).
  - exact (typed _ _ prefix_wf (proj2 compatible_method)).
Qed.
End Compatible.
End HiddenField.
