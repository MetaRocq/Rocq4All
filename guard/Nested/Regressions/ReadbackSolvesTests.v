(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard PCUICLiftSubst PCUICFixObligation PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification TemplateConversionFoundations
  TemplateDirectCheckEliminations TemplateConversionDeltaHeightSoundness.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests PCUICFixShape PCUICNestedMatches.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets NestedMatchesDirect ReadbackSolves ScopedIndependence CandidateTyping
  ReadbackEnvironmentTests RecursorView ScopedDescent ReplayDepth.
Import EnvironmentTests TemplateConversionContexts.

Module ReadbackSolvesTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module S := ReadbackSolves.ReadbackSolves Z C.
Local Existing Instance sprop_checker_flags.
Definition Σ := (mk_global_env u cache r, Monomorphic_ctx).
Definition check := @CandidateTyping.certificate sprop_checker_flags Σ S.recursor
  (RecursorView.decision Σ) 2 [].

Definition first (mf : mfixpoint) := hd (@mkdef sort term g_name arrow zero 0 g_sort) mf.

Example recursor_checks :
  check (chain 0) = true /\ check (wrapped 0) = true /\ check (wrapped 1) = false.
Proof. vm_compute. repeat split. Qed.

(** Structural obligations are unchanged. Successive matches need no
    obligations beyond the typing of the recursive body. *)
Example original_obligations :
  S.required Σ (capture zero 0) = @guard_obligations RecursorView.checker Σ (capture zero 0) /\
  S.required Σ (chain 0) = @guard_obligations ScopedDescent.policy Σ (chain 0).
Proof. vm_compute. split; reflexivity. Qed.

(** The structural proof solves a block whose checked obligations
    differ from those obtained by inspecting the original application. *)
Example wrapped_structural :
    @guard_obligations RecursorView.checker Σ (wrapped 0) =
      FixShape.fix_obligation_list Σ.1 (RecursorView.block (wrapped 0)) /\
    @guard_obligations RecursorView.checker Σ (wrapped 0) <>
      FixShape.fix_obligation_list Σ.1 (wrapped 0).
Proof. vm_compute. split; [reflexivity|discriminate]. Qed.

Example original_guard {pc : PositivityCriterion} (em : S.D.em_hyp) :
    @S.D.GuardSolves sprop_checker_flags RecursorView.checker pc true :=
  S.original_recursor_solves em.

Example independent_body :
  check (fix1 0 (tLambda g_name g_sort g_sort natT natT zero)) = true.
Proof. vm_compute. reflexivity. Qed.

Example wrapped_typed :
  @typing sprop_checker_flags S.recursor Σ [] (tFix (wrapped 0) 0) arrow.
Proof.
  exact (@CandidateTyping.certificate_sound sprop_checker_flags Σ S.recursor (CandidateTyping.with_domains Σ (RecursorView.decision Σ))
    (fun _ _ h => proj1 (andb_prop _ _ h)) (CandidateTyping.with_domains_typed Σ _)
    2 [] (wrapped 0) ltac:(constructor) ltac:(vm_compute; reflexivity)
    0 (first (wrapped 0)) eq_refl).
Qed.

Section OriginalScoped.
Local Existing Instance ScopedDescent.policy.

Lemma staged : staged_declarations_translation Σ.1.(declarations) (stage_completed inputs).
Proof. apply staged_translation_completed. vm_compute. reflexivity. Qed.

Lemma scoped_guard : fix_guard Σ [] (chain 0).
Proof.
  exists Σ.1, (chain 0), (stage_completed inputs).
  split; [exact (sq staged)|]. split; [|constructor].
  exists 0. split; [vm_compute; reflexivity|]. split.
  - exists sprop_checker_flags, ScopedDescent.policy, [], Monomorphic_ctx. split; [reflexivity|].
    constructor. constructor; [|constructor].
    destruct (@CandidateTyping.block_sound sprop_checker_flags Σ ScopedDescent.policy [] (chain 0)
      ltac:(constructor) ltac:(vm_compute; reflexivity)) as [_ bodies].
    inversion bodies as [|? ? hd _]. exact (rewrites_refl _ _ _ hd.1).
  - apply ScopedDescent.certify. vm_compute. reflexivity.
Qed.

Example scoped_typed : Σ ⨾ [] ⊢ tFix (chain 0) 0 : arrow.
Proof.
  have local : wf_local Σ [] by constructor.
  destruct (CandidateTyping.block_sound Σ [] (chain 0) local
    ltac:(vm_compute; reflexivity)) as [sigs bodies].
  apply (type_Fix Σ [] (chain 0) 0 (first (chain 0))); [exact local|exact scoped_guard|reflexivity|
    exact (All_def_type_c_of sigs)|exact (All_def_body_c_of bodies)|reflexivity|constructor|constructor].
Qed.

(** The recursive signature can be inhabited using a constructor even
    though the scoped checker emits no outside typing obligation. *)
Definition always_zero := fix1 0 (tLambda g_name g_sort g_sort natT natT zero).

Lemma scoped_zero_guard : fix_guard Σ [] always_zero.
Proof.
  exists Σ.1, always_zero, (stage_completed inputs).
  split; [exact (sq staged)|]. split; [|constructor].
  exists 0. split; [vm_compute; reflexivity|]. split.
  - exists sprop_checker_flags, ScopedDescent.policy, [], Monomorphic_ctx. split; [reflexivity|].
    constructor. constructor; [|constructor].
    destruct (@CandidateTyping.block_sound sprop_checker_flags Σ ScopedDescent.policy [] always_zero
      ltac:(constructor) ltac:(vm_compute; reflexivity)) as [_ bodies].
    inversion bodies as [|? ? hd _]. exact (rewrites_refl _ _ _ hd.1).
  - apply ScopedDescent.certify. vm_compute. reflexivity.
Qed.

Example scoped_zero_typed : Σ ⨾ [] ⊢ tFix always_zero 0 : arrow.
Proof.
  have local : wf_local Σ [] by constructor.
  destruct (CandidateTyping.block_sound Σ [] always_zero local
    ltac:(vm_compute; reflexivity)) as [sigs bodies].
  apply (type_Fix Σ [] always_zero 0 (first always_zero)); [exact local|exact scoped_zero_guard|reflexivity|
    exact (All_def_type_c_of sigs)|exact (All_def_body_c_of bodies)|reflexivity|constructor|constructor].
Qed.

Import S.D S.D.L.

Example scoped_zero_solution g (env : guard_environment Σ g) Γ
    (hp : @fix_prems sprop_checker_flags ScopedDescent.policy Σ g Γ always_zero) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ always_zero) (fix_bods g v γ always_zero)))).
Proof.
  refine (S.independent_seed_solution Σ g env Γ always_zero hp _ _).
  { apply (ScopedIndependence.family_free _ _ _ _
      (ScopedDescent.source Fix Σ.1 always_zero)). vm_compute. reflexivity. }
  intros d [<-|[]]. exists (tLambda g_name g_sort g_sort natT natT zero).
  apply S.seed_product.
  (* Use the actual cached declaration. Only its arity and constructor
     fields matter here, so no equality of declaration records is needed. *)
  let cached := constr:(match cache with
    | (_, InductiveDecl d) :: _ => d
    | _ => numbers end) in
  eapply S.seed_constructor with (md:=cached) (k:=0).
  1: { split; [left|]; reflexivity. }
  all: reflexivity.
Qed.

Example scoped_solution g (env : guard_environment Σ g) Γ
    (hp : @fix_prems sprop_checker_flags ScopedDescent.policy Σ g Γ (chain 0))
    (hdepth : forall d, MetaRocq.PCUIC.PCUICGuardDepth.def_depth d <= @guard_depth ScopedDescent.policy Σ d) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ (chain 0)) (fix_bods g v γ (chain 0))))).
Proof.
  refine (S.block_solution Σ g env Γ (chain 0) hp hdepth _).
  rw (proj2 original_obligations). apply incl_refl.
Qed.
End OriginalScoped.

Section StructuralView.
Import S.D S.D.L.
(** No constructor-field or spine-induction premise for this route. *)
Example wrapped_structural_solution (em : em_hyp) g
    (env : guard_environment (cf:=sprop_checker_flags) Σ g) Γ
    (hp : @fix_prems sprop_checker_flags RecursorView.checker Σ g Γ (wrapped 0)) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ (wrapped 0))
      (fix_bods g v γ (wrapped 0))))).
Proof.
  apply (S.original_recursor_fix Σ g Γ (wrapped 0) hp env em).
  right. left. vm_compute. reflexivity.
Qed.
End StructuralView.

Local Existing Instance S.scoped.

(** Use the actual annotated predicate, and return the recursive
    result directly. The alias supplies the fixed parameter. *)
Definition alias i : mfixpoint :=
  [{| dname := g_name; rarg := 1; dsort := g_sort;
      dtype := tProd g_name g_sort g_sort natT arrow;
      dbody := tLambda g_name g_sort g_sort natT arrow
        (tLambda g_name g_sort g_sort natT natT
          (tLetIn g_name g_sort
            (tApp g_name g_sort g_sort natT arrow (tRel 2) (tRel 1)) arrow
            (case_nat_at {| puinst := g_inst; pparams := []; pindices := []; psort := g_sort;
              pcontext := [field]; preturn := natT |} (tRel 1)
              (apply_nat (tRel 1) (tRel i))) natT)) |}].

Example alias_obligations :
  forallb (CandidateTyping.resolves Σ CandidateTyping.plain [])
    (guard_obligations Σ (alias 0)) = true /\
  forallb (CandidateTyping.resolves Σ CandidateTyping.plain [])
    (guard_obligations Σ (alias 2)) = false.
Proof. vm_compute. split; reflexivity. Qed.
End ReadbackSolvesTests.

(** This successor branch applies an explicit method to the predecessor.
    The original guard contracts the application when checking descent.
    Solve the original equations directly from whole-body typing. *)
Module WrappedSolution (Import Z : IZFU) (Import C : ChoiceOp Z).
Module N := NestedMatchesDirect.NestedMatchesDirect Z C.
Import N N.D N.R N.D.L.
Set Default Goal Selector "!".
Definition Σ := (mk_global_env u [(nat_kn,InductiveDecl numbers)] r, Monomorphic_ctx).
Example original_typed :
  @typing sprop_checker_flags RecursorView.checker Σ [] (tFix (wrapped 0) 0) arrow.
Proof.
  exact (@CandidateTyping.certificate_sound sprop_checker_flags Σ RecursorView.checker
    (CandidateTyping.with_domains Σ (RecursorView.decision Σ))
    (fun _ _ h => proj1 (andb_prop _ _ h)) (CandidateTyping.with_domains_typed Σ _) 2 [] (wrapped 0) ltac:(constructor)
    ltac:(vm_compute; reflexivity) 0 (hd (@mkdef sort term g_name arrow zero 0 g_sort) (wrapped 0)) eq_refl).
Qed.

(** The proof applies to any method reading the same predecessor, even
    when the method consumes its result more than once. *)
Lemma method_descent step (leaf : reads (mkInd nat_kn 0) 2 step) :
    unary_descent Σ.1 (fix1 0 (tLambda g_name g_sort g_sort natT natT (arm step))).
Proof.
  exists (hd (@mkdef sort term g_name arrow zero 0 g_sort)
    (fix1 0 (tLambda g_name g_sort g_sort natT natT (arm step)))),
    g_name, g_sort, g_sort, (mkInd nat_kn 0), g_name, g_sort, g_sort, natT, natT, (arm step), numbers.
  repeat split; try reflexivity.
  apply on_case; try reflexivity. apply at_predecessor; [lia|exact leaf].
Qed.

(** Use the checker's whole contraction rule, including method spines
    whose intermediate domains need not be syntactically [natT]. *)
Lemma contracted_method_solution {cf : checker_flags} {gc : GuardChecker}
    g (env : guard_environment (cf:=cf) Σ g) Γ step
    (leaf : reads (mkInd nat_kn 0) 2 (RecursorView.rule 2 1 step))
    (mf := fix1 0 (tLambda g_name g_sort g_sort natT natT (arm step)))
    (hp : @fix_prems cf gc Σ g Γ mf)
    (hdepth : forall d, MetaRocq.PCUIC.PCUICGuardDepth.def_depth d <= @guard_depth gc Σ d) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  exact (descent_solution Σ g env Γ mf hp (typed_fix_dom_ok Σ g Γ mf hdepth hp.2.2.2.2.2.2) (method_descent _ (read_rule _ _ _ leaf))).
Qed.

Lemma wrapped_solution {cf : checker_flags} {gc : GuardChecker} g (env : guard_environment (cf:=cf) Σ g)
    Γ (hp : @fix_prems cf gc Σ g Γ (wrapped 0))
    (hdepth : forall d, MetaRocq.PCUIC.PCUICGuardDepth.def_depth d <= @guard_depth gc Σ d) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ (wrapped 0)) (fix_bods g v γ (wrapped 0))))).
Proof.
  unfold wrapped in hp |- *.
  refine (contracted_method_solution g env Γ _ _ hp hdepth).
  change (reads (mkInd nat_kn 0) 2 (apply_nat (tRel 2) (tRel 0))).
  apply read_call_here.
Qed.

(** The outer application contracts to a second predecessor match.
    Its body is checked before contraction. *)
Definition wrapped_chain := fix1 0 (tLambda g_name g_sort g_sort natT natT
  (arm (apply_nat (tLambda g_name g_sort g_sort natT natT
    (arm (apply_nat (tRel 4) (tRel 0)))) (tRel 0)))).

Example wrapped_chain_typed :
  @typing sprop_checker_flags RecursorView.checker Σ [] (tFix wrapped_chain 0) arrow.
Proof.
  exact (@CandidateTyping.certificate_sound sprop_checker_flags Σ RecursorView.checker
    (CandidateTyping.with_domains Σ (RecursorView.decision Σ))
    (fun _ _ h => proj1 (andb_prop _ _ h)) (CandidateTyping.with_domains_typed Σ _) 2 [] wrapped_chain ltac:(constructor)
    ltac:(vm_compute; reflexivity) 0 (hd (@mkdef sort term g_name arrow zero 0 g_sort) wrapped_chain) eq_refl).
Qed.

Lemma wrapped_chain_solution {cf : checker_flags} {gc : GuardChecker} g (env : guard_environment (cf:=cf) Σ g)
    Γ (hp : @fix_prems cf RecursorView.checker Σ g Γ wrapped_chain) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ wrapped_chain) (fix_bods g v γ wrapped_chain)))).
Proof.
  eapply (recursor_matches_solution Σ g env Γ wrapped_chain hp (fun d => le_n _)). vm_compute. reflexivity.
Qed.

Example repeated_result :
  let call := apply_nat (tRel 2) (tRel 0) in
  reads (mkInd nat_kn 0) 2 (apply_nat
    (tApp g_name g_sort g_sort natT arrow (tRel 3) call) call).
Proof.
  intro call. apply read_app; [apply read_app; [apply read_free; reflexivity|]|]; apply read_call_here.
Qed.
End WrappedSolution.
