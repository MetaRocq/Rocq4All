(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICGuardSpecification PCUICReflect PCUICCumulativitySpec PCUICCases.
From MetaRocq.PCUIC Require Import PCUICAst PCUICContextInsertion PCUICAstUtils PCUICUnivSubst PCUICGuard.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateConversionFoundations TemplateStaged.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard TemplateLeanGuard PCUICStructuralGuard TemplateDirectListGuard.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedStructural PCUICNestedStructuralCorrect PCUICNestedMatchesCorrect PCUICNestedMatches.
From MetaRocq.SafeChecker.GuardChecker Require PCUICStructuralGuardTests.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import SetTheory ModelLeanGuard ModelNestedGuardTests ReplayDepth ReplayObligations ReplayCases ReplaySelection.

From MetaRocq.Common Require Import BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICInstDef PCUICEnvUniverses PCUICWfUniverses PCUICEquality
  PCUICPositivityDefault PCUICFixObligation.
From MetaRocq.SetModel Require LeanGuardBoundary CertifiedCallbacks CandidateTyping.

From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralCallbacks.
Module ReplayTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module X := AlignmentTest Z C.
Module G := PCUICStructuralGuardTests.
Module M := ModelLeanGuard.ModelLeanGuard Z C.
Module Select := ReplaySelectionF Z C M.
Import M ListNotations.
Set Default Goal Selector "!".

Local Definition Σ := empty_ext G.g_env.
Local Definition hint n arg : source_hint :=
  {| hint_decls := X.ds; hint_defs := X.defs arg; hint_depth := n |}.
Local Definition propose n arg : hints := fun _ _ => Some (hint n arg).

(** No hand-written Template source or typing obligations. *)
Example erased_cases :
  replay_guardb (from_erasure 2) Σ [] X.mf = true.
Proof. vm_compute. reflexivity. Qed.

Example two_cases :
  replay_guardb (propose 2 0) Σ [] X.mf = true.
Proof. vm_compute. reflexivity. Qed.

(** The base cases are under one and two local assumptions respectively.
    There is no obligation for the call on the strictly smaller field. *)
Local Definition x := vass G.g_name G.g_sort G.natT.
Local Definition zero_ob Δ := mk_fix_obligation Δ G.zero G.natT G.g_sort.

Example base_obligations :
  @guard_obligations (replay_guard (propose 2 0)) Σ X.mf =
    [zero_ob [x]; zero_ob [vass G.g_name (subst_instance G.g_inst G.g_sort) G.natT;x]].
Proof. vm_compute. reflexivity. Qed.

Example absent_entry :
  @replay_check (with_obs (fun _ _ => [zero_ob [x]])) Σ [] X.mf
    (hint 2 0) G.nat_kn G.nat_block G.g_inst = false.
Proof. vm_compute. reflexivity. Qed.

(** Keep the accepted Template term but change the PCUIC call to use
    the original input. The nested guard on the source cannot see this. *)
Local Definition bad_body := X.target_case 1 (X.target_case 2
  (tApp G.g_name G.g_sort G.g_sort G.natT G.natT (tRel 3) (tRel 2))).
Local Definition bad_mf := G.fix1 0 (tLambda G.g_name G.g_sort G.g_sort G.natT G.natT bad_body).

Example erased_original_input :
  replay_guardb (from_erasure 2) Σ [] bad_mf = false.
Proof. vm_compute. reflexivity. Qed.

Example reject_non_decreasing_target :
  replay_guardb (propose 2 0) Σ [] bad_mf = false.
Proof. vm_compute. reflexivity. Qed.

Example reject_non_decreasing_source :
  replay_guardb (propose 2 2) Σ [] X.mf = false.
Proof. vm_compute. reflexivity. Qed.

Module Y := DependentCallTest Z C.
Local Definition call_result A :=
  @verify_call (with_obs (fun _ _ => [])) Σ Y.block Y.definitions
    Y.ar (fun _ => 0) (fun _ => []) true
    (fun q => if Nat.eqb q 0 then Some (0,[],true) else None)
    Y.ctx Y.call_context 4 1 Y.args (mkApps (tRel 4) (insert_args Y.block 4 Y.args)) A.

Example specialize_mutual :
  call_result (G.vecT (tRel 3)) = true /\ call_result (G.vecT (tRel 0)) = false.
Proof. vm_compute. split; reflexivity. Qed.
(** Derive the actual closed PCUIC judgments requested by [type_Fix]
    for the two base cases, including both product sorts. *)
Section Obligations.
Context {cf : checker_flags}.
Local Instance guard_for_test : GuardChecker := replay_guard (from_erasure 2).
Example typed_obligations :
  All (on_obligation (typing Σ) []) (guard_obligations Σ X.mf).
Proof.
  apply (ReplayObligations.obligations_sound Σ 4); [constructor|vm_compute; reflexivity].
Qed.
End Obligations.
(** The ambient method is outside the block and the three local
    declarations. The last argument is the result of a recursive call. *)
Local Definition ambient := [vass G.g_name G.g_sort
  (tProd G.g_name G.g_sort G.g_sort G.natT G.natT)].
Local Definition apply_nat f a := tApp G.g_name G.g_sort G.g_sort G.natT G.natT f a.
Local Definition via_method := G.fix1 0 (tLambda G.g_name G.g_sort G.g_sort G.natT G.natT
  (X.target_case 1 (X.target_case 2
    (apply_nat (tRel 4) (apply_nat (tRel 3) (tRel 0)))))).

Example method_on_result :
  replay_guardb (from_erasure 3) Σ ambient via_method = true /\
  replay_guardb (from_erasure 3) Σ [] via_method = false /\
  #|replay_obligations (from_erasure 3) Σ via_method| = 3.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** In the successor branch Lean applies its recursor rule to the field.
    The nested match appears only after beta reduction. *)
Local Definition lam_nat A t := tLambda G.g_name G.g_sort G.g_sort A G.natT t.
Local Definition rule_body j :=
  X.target_case 2 (apply_nat (tRel 4) (tRel j)).
Local Definition via_rule A j := G.fix1 0 (lam_nat G.natT
  (X.target_case 1 (apply_nat (lam_nat A (rule_body j)) (tRel 0)))).

Example rule_view :
  LeanGuard.block (map template_erased_definition (via_rule G.natT 0)) =
    LeanGuard.block (map template_erased_definition X.mf).
Proof. vm_compute. reflexivity. Qed.

Example rule_replay :
  replay_guardb (from_erasure 3) Σ [] (via_rule G.natT 0) = true /\
  replay_obligations (from_erasure 3) Σ (via_rule G.natT 0) =
    replay_obligations (from_erasure 2) Σ X.mf /\
  replay_guardb (from_erasure 3) Σ [] (via_rule G.natT 3) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The Template view discards the binder domain. The model requires
    evidence that the actual argument belongs to the original domain. *)
Example wrong_domain :
  LeanGuard.block (map template_erased_definition (via_rule G.accT 0)) =
    LeanGuard.block (map template_erased_definition X.mf) /\
  replay_guardb (from_erasure 3) Σ [] (via_rule G.accT 0) = false.
Proof. vm_compute. split; reflexivity. Qed.
(** Two arguments to one recursor rule. The first step must preserve the
    trailing application while reducing the head. *)
Local Definition via_two := G.fix1 0 (lam_nat G.natT (X.target_case 1
  (apply_nat
    (tApp G.g_name G.g_sort G.g_sort G.natT
      (tProd G.g_name G.g_sort G.g_sort G.natT G.natT)
      (tLambda G.g_name G.g_sort G.g_sort G.natT
        (tProd G.g_name G.g_sort G.g_sort G.natT G.natT)
        (lam_nat G.natT (X.target_case 3 (apply_nat (tRel 5) (tRel 0)))))
      (tRel 1))
    (tRel 0)))).

Example two_arguments :
  replay_guardb (from_erasure 4) Σ [] via_two = true /\
  replay_guardb (from_erasure 3) Σ [] via_two = false.
Proof. vm_compute. split; reflexivity. Qed.

Section Automatic.
Context {cf : checker_flags}.
Local Instance guard_auto : GuardChecker := replay_guard (from_erasure 3).

Example rule_obligations :
  All (on_obligation (typing Σ) []) (guard_obligations Σ (via_rule G.natT 0)).
Proof.
  apply (ReplayObligations.obligations_sound Σ 4); [constructor|vm_compute; reflexivity].
Qed.

Example method_obligations :
  wf_local Σ ambient ->
  All (on_obligation (typing Σ) ambient) (guard_obligations Σ via_method).
Proof.
  intro wfΓ. apply (ReplayObligations.obligations_sound Σ 6); [exact wfΓ|vm_compute; reflexivity].
Qed.

Example wrong_method_type :
  replay_guardb (from_erasure 3) Σ [x] via_method = true /\
  ReplayObligations.obligations Σ 6 [x] (guard_obligations Σ via_method) = false.
Proof. vm_compute. split; reflexivity. Qed.

Example invalid_constructor :
  ReplayObligations.obligations Σ 4 []
    [mk_fix_obligation [x] (G.succ G.zero) G.natT G.g_sort] = true /\
  ReplayObligations.obligations Σ 4 []
    [mk_fix_obligation [x] (G.succ G.natT) G.natT G.g_sort] = false.
Proof. vm_compute. split; reflexivity. Qed.
End Automatic.

(** Derive a complete typing judgment for the original, unreduced rule. *)
Section TypedRule.
Local Existing Instance sprop_checker_flags.
Section RuleBody.
Context {gc : GuardChecker}.
Local Definition nat_body :=
  G.body_with "nat" [G.ctor "O" []; G.ctor "S" [x]].
Local Definition fn := tProd G.g_name G.g_sort G.g_sort G.natT G.natT.
Local Definition result a :=
  let U := tSort G.g_sort in
  let s := Sort.super G.g_sort in
  tApp G.g_name G.g_sort s G.natT U
    (tLambda G.g_name G.g_sort s G.natT U G.natT) a.

Local Lemma push Γ : wf_local Σ Γ -> wf_local Σ (x :: Γ).
Proof.
  intro w. constructor; [exact w|].
  apply ReplayObligations.checked_binder; [reflexivity|].
  apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
Qed.

Local Lemma motive_beta Γ a :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ a : G.natT ->
  convSpec0 typing Σ Γ (result a) G.natT (tSort G.g_sort).
Proof.
  intros w arg. pose proof (push Γ w) as ext.
  unfold result. eapply (conv_beta _ _ _ G.g_name G.natT G.natT a (tSort G.g_sort)
    G.g_sort (Sort.super G.g_sort)
    G.g_name G.natT (tSort G.g_sort) G.g_sort (Sort.super G.g_sort)).
  - apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
  - exact arg.
  - apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
  - exact arg.
  - apply (ReplayObligations.check_sound Σ 3); [exact w|vm_compute; reflexivity].
Qed.

Local Lemma typed_case_arms h i Γ z b :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ tRel i : G.natT ->
  Σ ⨾ Γ ⊢ z : G.natT -> Σ ⨾ (x :: Γ) ⊢ b : G.natT -> Σ ⨾ Γ ⊢ tCase X.ci X.pred1 (tRel i) [mk_branch [] z;X.right h b 1] : G.natT.
Proof.
  intros w arg base step.
  have ext := push Γ w.
  have ctx : case_predicate_context X.ci G.nat_block nat_body X.pred1 = [x].
  { apply eqb_eq. vm_compute. reflexivity. }
  have ret : case_type [x] X.pred1 [] (tRel i) = result (tRel i).
  { reflexivity. }
  apply (type_Conv _ _ _ (result (tRel i)) _ G.g_sort); [|apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity]
                     |exact (motive_beta _ _ w arg)].
  rw -ret -ctx.
  apply (type_Case Σ Γ X.ci X.pred1 (tRel i) [mk_branch [] z;X.right h b 1] []
    G.g_sort G.nat_block nat_body).
  - split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
  - rw ctx. apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
  - exact arg.
  - constructor; try reflexivity.
    + split; [reflexivity|constructor; [reflexivity|constructor]].
    + rw ctx. exact (wf_local_c_of_wf_local ext).
    + vm_compute. repeat constructor.
    + constructor.
  - constructor.
    + repeat constructor.
    + constructor.
      * split; [constructor|].
        cbn zeta. match goal with |- context [case_branch_type ?i ?m ?d ?p ?br ?mot ?k ?cd] =>
          have E : case_branch_type i m d p br mot k cd = ([],result G.zero)
            by (apply eqb_eq; vm_compute; reflexivity) end. rw E.
        split; [exact (wf_local_c_of_wf_local w)|].
        split.
        -- eapply (type_Conv _ _ _ G.natT _ G.g_sort).
           ++ exact base.
           ++ apply (ReplayObligations.check_sound Σ 5); [exact w|vm_compute; reflexivity].
           ++ apply conv_Sym. apply (motive_beta Γ G.zero w).
              apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ 5); [exact w|vm_compute; reflexivity].
      * constructor; [|constructor]. split; [vm_compute; repeat constructor|].
        cbn zeta. match goal with |- context [case_branch_type ?i ?m ?d ?p ?br ?mot ?k ?cd] =>
          have E : case_branch_type i m d p br mot k cd = ([x],result (G.succ (tRel 0)))
            by (apply eqb_eq; vm_compute; reflexivity) end. rw E.
        split; [exact (wf_local_c_of_wf_local ext)|]. split.
        -- eapply (type_Conv _ _ _ G.natT _ G.g_sort).
           ++ exact step.
           ++ apply (ReplayObligations.check_sound Σ 5); [exact ext|vm_compute; reflexivity].
           ++ apply conv_Sym. apply (motive_beta _ (G.succ (tRel 0)) ext).
              apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ 5); [exact ext|vm_compute; reflexivity].
  - rw ctx ret. apply (type_App _ _ _ G.g_name G.natT (tSort G.g_sort)
      G.g_sort (Sort.super G.g_sort) _).
    + apply ReplayObligations.checked_binder; [reflexivity|].
      apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 3); [exact w|vm_compute; reflexivity].
    + exact arg.
Qed.
Local Lemma typed_case_at h i Γ b :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ tRel i : G.natT ->
  Σ ⨾ (x :: Γ) ⊢ b : G.natT -> Σ ⨾ Γ ⊢ tCase X.ci X.pred1 (tRel i) [X.right h b 0;X.right h b 1] : G.natT.
Proof.
  intros w arg step. apply (typed_case_arms h); [exact w|exact arg| |exact step].
  apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
Qed.
Local Definition typed_case h := typed_case_at h 0.

Local Definition rule := via_rule G.natT 0.
Local Definition rd := {| dname := G.g_name; dtype := fn;
   dbody := lam_nat G.natT (X.target_case 1
     (apply_nat (lam_nat G.natT (rule_body 0)) (tRel 0)));
   rarg := 0; dsort := G.g_sort |}.

Local Lemma fn_ctx : wf_local Σ (fix_context rule).
Proof.
  constructor; [constructor|].
  apply ReplayObligations.checked_binder; [reflexivity|].
  apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity].
Qed.

Local Lemma typed_body :
  Σ ⨾ (fix_context rule) ⊢ rd.(dbody) : fn.
Proof.
  have w := fn_ctx.
  have w1 := push _ w. have w2 := push _ w1.
  have w3 := push _ w2. have w4 := push _ w3.
  apply type_Lambda.
  - apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
  - apply (typed_case 1); [exact w1| |].
    + apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
    + apply (type_App _ _ _ G.g_name G.natT G.natT G.g_sort G.g_sort _).
      * apply ReplayObligations.checked_binder; [reflexivity|].
        apply (ReplayObligations.check_sound Σ 2); [exact w2|vm_compute; reflexivity].
      * apply (ReplayObligations.check_sound Σ 2); [exact w3|vm_compute; reflexivity].
      * apply type_Lambda.
        -- apply ReplayObligations.checked_binder; [reflexivity|].
           apply (ReplayObligations.check_sound Σ 2); [exact w2|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ 2); [exact w3|vm_compute; reflexivity].
        -- apply (typed_case 2); [exact w3| |].
           ++ apply (ReplayObligations.check_sound Σ 2); [exact w3|vm_compute; reflexivity].
           ++ apply (ReplayObligations.check_sound Σ 4); [exact w4|vm_compute; reflexivity].
      * apply (ReplayObligations.check_sound Σ 2); [exact w2|vm_compute; reflexivity].
Qed.

End RuleBody.

Section ClosedTyping.
Local Instance closed_guard : GuardChecker := Select.closed_replay.

(** A full PCUIC typing derivation, including the generated obligations,
    with the closed guard and no assumption of GuardCheckerCorrect. *)
Example closed_rule_typed : Σ ⨾ [] ⊢ tFix rule 0 : fn.
Proof.
  eapply (ReplayObligations.checked_fix Σ 6 [] rule 0 rd).
  - constructor.
  - vm_compute. reflexivity.
  - reflexivity.
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity].
  - econstructor 2 with (s:=G.g_sort); [repeat constructor|exact typed_body| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [exact fn_ctx|vm_compute; reflexivity].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - apply (CandidateTyping.CandidateTyping.domains_check_sound Σ [] rule); [exact fn_ctx|vm_compute; reflexivity].
Qed.
End ClosedTyping.

Local Instance typed_guard : GuardChecker := replay_guard (bounded_stages completed_stage).

Example applied_rule_typed : Σ ⨾ [] ⊢ tFix rule 0 : fn.
Proof.
  eapply (staged_replay_fix completed_stage Σ X.ds [] rule 0 rd).
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - constructor.
  - reflexivity.
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity].
  - econstructor 2 with (s:=G.g_sort); [repeat constructor|exact typed_body| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [exact fn_ctx|vm_compute; reflexivity].
  - apply CandidateTyping.CandidateTyping.domains_check_sound;
      [first [exact w|exact fn_ctx|assumption|exact (@fn_ctx typed_guard)]
      |first [vm_compute; reflexivity|destruct index as [->| ->]; vm_compute; reflexivity]].
Qed.

(** Use the same rule while a fresh inductive signature is pending.
    This checks the actual stage, including the pending declaration. *)
Local Definition fresh : kername := (MPfile ["Replay"],"pending").
Local Definition pending := staged_push fresh
  (template_pending (signature_no_variance (trans_mutual_signature G.acc_block))) X.ds.
Local Definition pending_env := empty_ext (add_global_decl G.g_env
  (fresh,InductiveDecl (arities_decl G.acc_block))).
Local Definition pending_stage (_ : global_env_ext) := Some pending.

Example pending_translation :
  staged_declarations_translation pending_env.1.(declarations) pending.
Proof.
  apply staged_translation_arities. apply staged_translation_completed. reflexivity.
Qed.

Example synchronized_pending :
  @fix_guard pcuic_lean_guard pending_env [] X.mf /\
  ~ @fix_guard pcuic_lean_guard pending_env [] bad_mf /\
  @guard_obligations pcuic_lean_guard pending_env X.mf =
    @guard_obligations pcuic_lean_guard Σ X.mf.
Proof. vm_compute. repeat split; discriminate. Qed.

(** A fresh pending arity preserves every completed lookup. However,
    [completed_stage] cannot export the pending declaration. The checker
    falls back to structural recursion and loses an accepted nested match. *)
Local Lemma pending_agree : positivity_lookup_agree Σ.1 pending_env.1.
Proof.
  split; [apply incl_cs_refl | | | apply Retroknowledge.extends_refl].
  - intros c d old.
    change ((if c == fresh then Some (InductiveDecl (arities_decl G.acc_block))
             else lookup_env Σ.1 c) = Some d).
    destruct (eqb_spec c fresh) as [->|].
    + vm_compute in old. discriminate.
    + exact old.
  - intros x hx. right. exact hx.
Qed.

Local Lemma loses_nested_match (cf : checker_flags) (gc : GuardChecker) :
  @fix_guard gc Σ [] X.mf ->
  ~ @fix_guard gc pending_env [] X.mf ->
  @GuardCheckerCorrect cf gc -> False.
Proof.
  intros accepted rejected correct.
  exact (rejected (@guard_extends cf gc correct Fix Σ pending_env [] X.mf pending_agree accepted)).
Qed.

Example erased_replay_not_correct (cf : checker_flags) :
  @GuardCheckerCorrect cf (replay_guard (from_erasure 2)) -> False.
Proof. apply loses_nested_match; [exact erased_cases | vm_compute; discriminate]. Qed.

Example bounded_completed_not_correct (cf : checker_flags) :
  @GuardCheckerCorrect cf (replay_guard (bounded_stages completed_stage)) -> False.
Proof. apply loses_nested_match; vm_compute; [reflexivity | discriminate]. Qed.

Example selected_completed_not_correct (cf : checker_flags) :
  @GuardCheckerCorrect cf
    (Select.M.replay_guard (Select.selected Select.M.completed_stage)) -> False.
Proof. apply loses_nested_match; vm_compute; [reflexivity | discriminate]. Qed.

(** Closed replay still accepts the nested match, including while an
    unrelated arity is pending. The open-method example is outside its
    domain even in the original environment. *)
Example closed_lookup_pending :
  Select.closed_replayb Σ X.mf = true /\
  Select.closed_replayb pending_env X.mf = true /\
  Select.closed_replayb Σ via_method = false /\
  Select.closed_replayb Σ bad_mf = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example closed_lookup_raise :
  Select.closed_replayb Σ (map (up_def (Sort.super G.g_sort)) X.mf) = true /\
  @guard_obligations Select.closed_replay Σ (map (up_def (Sort.super G.g_sort)) X.mf) =
  @guard_obligations Select.closed_replay Σ X.mf.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** A fresh universe introduced by raising a signature disappears with
    its outer lift. A free universe in the underlying block does not. *)
Local Definition free_sort := sType (Universe.of_level (Level.lvar 0)).
Local Definition fresh_raise := map (up_def free_sort) X.mf.

Example closed_lookup_fresh_raise :
  Select.closed_replayb Σ fresh_raise = true /\
  @guard_obligations Select.closed_replay Σ fresh_raise =
    @guard_obligations Select.closed_replay Σ X.mf.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example closed_lookup_universes (u : Instance.t) univs :
  Select.closed_replayb (Σ.1, univs) (subst_instance_mfix fresh_raise u) = true /\
  @guard_obligations Select.closed_replay (Σ.1, univs) (subst_instance_mfix fresh_raise u) =
    map (si_ob u) (@guard_obligations Select.closed_replay Σ fresh_raise).
Proof. apply Select.closed_universes. exact (proj1 closed_lookup_fresh_raise). Qed.

Example closed_free_sort_rejected :
  Select.closed_replayb Σ (map (fun d =>
    {| dname := d.(dname); dtype := d.(dtype); dsort := free_sort;
       dbody := d.(dbody); rarg := d.(rarg) |}) X.mf) = false.
Proof. vm_compute. reflexivity. Qed.

Example closed_guard_correct (cf : checker_flags) :
  @GuardCheckerCorrect cf Select.closed_replay.
Proof. exact (Select.closed_correct cf). Qed.

(** The successor branch refers to the first ambient variable. The
    structural route keeps the original obligations, including open terms. *)
Local Definition open_branch := G.fix1 0 (G.lam (G.case_nat (tRel 0) (tRel 3))).

Example fallback_open :
  Select.closed_replayb Σ open_branch = false /\
  GuardDef.structural_guard Fix Σ.1 open_branch = true /\
  Select.fallbackb Σ open_branch = true /\
  Select.fallback_obs Σ open_branch = FixShape.fix_obligation_list Σ.1 open_branch.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example fallback_nested :
  GuardDef.structural_guard Fix Σ.1 X.mf = false /\
  Select.fallbackb Σ X.mf = true /\
  Select.fallbackb pending_env X.mf = true /\
  Select.fallback_obs pending_env X.mf = @guard_obligations Select.closed_replay Σ X.mf /\
  Select.fallbackb Σ bad_mf = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example fallback_correct (cf : checker_flags) : @GuardCheckerCorrect cf Select.fallback.
Proof. exact (Select.fallback_correct cf). Qed.

(** Lookup replay accepts the same nested match on both sides of the
    extension where the whole-environment policies above fail. *)
Example lookup_pending :
  Select.lookup_replayb ReplayDepth.bound Σ [] X.mf = true /\
  Select.lookup_replayb ReplayDepth.bound pending_env [] X.mf = true /\
  @guard_obligations (Select.lookup_replay ReplayDepth.bound) pending_env X.mf =
  @guard_obligations (Select.lookup_replay ReplayDepth.bound) Σ X.mf.
Proof.
  have ok : Select.lookup_replayb ReplayDepth.bound Σ [] X.mf = true by vm_compute; reflexivity.
  split; [exact ok|].
  destruct pending_agree as [_ keep _ _].
  exact (Select.lookup_replay_kept _ Σ pending_env [] X.mf (fun k md => keep k _) ok).
Qed.

Example lookup_rejects_bad :
  Select.lookup_replayb ReplayDepth.bound pending_env [] bad_mf = false.
Proof. vm_compute. reflexivity. Qed.

Example pending_rule :
  @fix_guard (replay_guard (bounded_stages pending_stage)) pending_env [] rule /\
  wf_fixpoint pending_env rule /\
  ∥ All (on_obligation (@typing sprop_checker_flags
    (replay_guard (bounded_stages pending_stage)) pending_env) [])
    (replay_obligations (bounded_stages pending_stage) pending_env rule) ∥.
Proof.
  apply (staged_replay_sound pending_stage pending_env pending [] rule).
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - constructor.
Qed.

(** On this input the viewed rule is structural, but the original PCUIC
    application hides the decreasing field from the structural checker.
    Replay checks the scan separately and retains the original body. *)
Local Definition single_branch :=
  apply_nat (lam_nat G.natT (apply_nat (tRel 3) (tRel 0))) (tRel 0).
Local Definition single := G.fix1 0 (lam_nat G.natT (X.target_case 1 single_branch)).
Local Definition single_def := {| dname := G.g_name; dtype := fn;
   dbody := lam_nat G.natT (X.target_case 1 single_branch);
   rarg := 0; dsort := G.g_sort |}.

Example structural_view :
  template_structural_fix_guard X.ds
    (LeanGuard.block (map template_erased_definition single)) = true /\
  GuardDef.structural_guard Fix Σ.1 single = false /\
  supplemental completed_stage Σ [] single = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example structural_view_typed : Σ ⨾ [] ⊢ tFix single 0 : fn.
Proof.
  have w := @fn_ctx typed_guard. have w1 := push _ w. have w2 := push _ w1.
  eapply (staged_replay_fix completed_stage Σ X.ds [] single 0 single_def).
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - constructor.
  - reflexivity.
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity].
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| | |constructor].
    + change (Σ ⨾ fix_context rule ⊢ single_def.(dbody) : fn).
      apply type_Lambda.
      * apply ReplayObligations.checked_binder; [reflexivity|].
        apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
      * apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
      * apply (typed_case 1); [exact w1| |].
        -- apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ 6); [exact w2|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 4); [exact w|vm_compute; reflexivity].
  - apply CandidateTyping.CandidateTyping.domains_check_sound;
      [first [exact w|exact fn_ctx|assumption|exact (@fn_ctx typed_guard)]
      |first [vm_compute; reflexivity|destruct index as [->| ->]; vm_compute; reflexivity]].
Qed.

Example automatic_bounds :
  supplemental completed_stage Σ [] via_two = true /\
  supplemental completed_stage Σ ambient via_method = true /\
  supplemental completed_stage Σ [x] via_method = false /\
  supplemental completed_stage Σ [] (via_rule G.accT 0) = false /\
  supplemental completed_stage Σ [] bad_mf = false.
Proof. vm_compute. repeat split; reflexivity. Qed.
Local Definition plain := G.fix1 0 (lam_nat G.natT (X.target_case 1
  (apply_nat (tRel 2) (tRel 0)))).

Example structural_motive :
  GuardDef.structural_guard Fix Σ.1 plain = true /\
  supplemental completed_stage Σ [] plain = true /\
  ReplayObligations.beta_target Σ [] G.zero (result G.natT) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Definition binary := tProd G.g_name G.g_sort G.g_sort G.natT fn.
Local Definition binary_ctx := [vass G.g_name G.g_sort binary].
Local Definition rec_call i := apply_nat (tRel 3) (tRel i).
(** The inner base case inspects an unmarked parameter. The sibling
    branch calls the function on the predecessor of the predecessor. *)
Local Definition unrelated i :=
  tCase X.ci X.pred1 (tRel i) [X.right 3 G.zero 0; X.right 3 G.zero 1].
Local Definition mixed_call i := apply_nat
  (tApp G.g_name G.g_sort G.g_sort G.natT fn (tRel 4) (tRel 3)) (tRel i).
Local Definition mixed_body i := tLambda G.g_name G.g_sort G.g_sort G.natT fn
  (lam_nat G.natT (X.target_case 2
    (tCase X.ci X.pred1 (tRel 0)
      [mk_branch [] (unrelated 2); X.right 3 (mixed_call i) 1]))).
Local Definition mixed_def i := {| dname := G.g_name; dtype := binary;
   dbody := mixed_body i; rarg := 1; dsort := G.g_sort |}.
Local Definition mixed i := [mixed_def i].

(** The first member is independent and the second calls itself.
    Only the second residual body needs the replay visitor. *)
Local Definition independent_nat :=
  {| dname := G.g_name; dtype := fn; dsort := G.g_sort; rarg := 0;
     dbody := lam_nat G.natT (X.target_case 1 G.zero) |}.
Local Definition mixed_pair := [independent_nat; mixed_def 0].

Example mixed_pair_alignment :
  alignment_at completed_stage Σ [] mixed_pair (ReplayDepth.bound mixed_pair) = true.
Proof.
  apply (proj2 (alignment_visible_iff completed_stage Σ X.ds [] mixed_pair
    G.nat_kn G.nat_block G.g_inst eq_refl eq_refl eq_refl
    (Nat.lt_0_succ _) eq_refl (or_introl eq_refl) eq_refl
    ltac:(intros [|[|[|k]]] d nth; try discriminate; injection nth as <-;
      (split; [eexists; exists []; reflexivity|split; [reflexivity|eexists; reflexivity]])))).
  right. intros [|[|[|k]]] d nth; try discriminate; injection nth as <-.
  - discriminate.
  - intros _ Δ A t prod body.
    vm_compute in prod, body. injection prod as <- <-. injection body as <-.
    vm_compute. reflexivity.
Qed.

Example mixed_replay :
  avoids_binders #|mixed 0| 3 (unrelated 2) = true /\
  avoids_binders #|mixed 0| 4 (mixed_call 0) = false /\
  GuardDef.structural_guard Fix Σ.1 (mixed 0) = false /\
  fix_guard Σ [] (mixed 0) /\
  guard_obligations Σ (mixed 0) =
    [zero_ob [x;x]; mk_fix_obligation [vass G.g_name (subst_instance G.g_inst G.g_sort) G.natT;x;x]
      (unrelated 2) G.natT G.g_sort] /\
  ReplayCases.remaining Σ [] (mixed 0) (guard_obligations Σ (mixed 0)) = [].
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Descent alone cannot discharge the independent branch. Removing
    its ordinary typing entry must prevent successful replay. *)
Example mixed_requires_typing :
  let mf := mixed 0 in
  let h := erased_hint X.ds (ReplayDepth.bound mf) mf in
  @replay_check (with_obs (fun _ _ => [zero_ob [x;x]])) Σ [] mf h
    G.nat_kn G.nat_block G.g_inst = false.
Proof. vm_compute. reflexivity. Qed.

Example mixed_non_decreasing : ~ fix_guard Σ [] (mixed 2).
Proof. vm_compute. discriminate. Qed.

Example mixed_typed : Σ ⨾ [] ⊢ tFix (mixed 0) 0 : binary.
Proof.
  have empty : wf_local Σ [] by constructor.
  have w : wf_local Σ (fix_context (mixed 0)).
  { constructor; [exact empty|]. apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 4); [exact empty|vm_compute; reflexivity]. }
  have w1 := push _ w. have w2 := push _ w1.
  have w3 := push _ w2. have w4 := push _ w3.
  apply (staged_replay_fix_cases completed_stage Σ X.ds [] (mixed 0) 0 (mixed_def 0)).
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exact (proj2 (proj2 (proj2 (proj2 (proj2 mixed_replay))))).
  - exact empty.
  - reflexivity.
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [exact empty|vm_compute; reflexivity].
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| | |constructor].
    + change (Σ ⨾ fix_context (mixed 0) ⊢ mixed_body 0 : binary).
      apply type_Lambda.
      * apply ReplayObligations.checked_binder; [reflexivity|].
        apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
      * apply (ReplayObligations.check_sound Σ 4); [exact w1|vm_compute; reflexivity].
      * apply type_Lambda.
        -- apply ReplayObligations.checked_binder; [reflexivity|].
           apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ 2); [exact w2|vm_compute; reflexivity].
        -- apply (typed_case 2); [exact w2| |].
           ++ apply (ReplayObligations.check_sound Σ 2); [exact w2|vm_compute; reflexivity].
           ++ apply (typed_case_arms 3); [exact w3| | |].
              ** apply (ReplayObligations.check_sound Σ 2); [exact w3|vm_compute; reflexivity].
              ** apply (typed_case_at 3 2); [exact w3| |].
                 --- apply (ReplayObligations.check_sound Σ 2); [exact w3|vm_compute; reflexivity].
                 --- apply (ReplayObligations.check_sound Σ 2); [exact w4|vm_compute; reflexivity].
              ** apply (ReplayObligations.check_sound Σ 6); [exact w4|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 4); [exact w|vm_compute; reflexivity].
  - apply CandidateTyping.CandidateTyping.domains_check_sound;
      [first [exact w|exact fn_ctx|assumption|exact (@fn_ctx typed_guard)]
      |first [vm_compute; reflexivity|destruct index as [->| ->]; vm_compute; reflexivity]].
Qed.

Local Definition wrapped_call i j := apply_nat
  (tApp G.g_name G.g_sort G.g_sort G.natT fn (tRel 4) (rec_call i)) (rec_call j).
Local Definition binary_body i j := lam_nat G.natT
  (X.target_case 1 (X.target_case 2 (wrapped_call i j))).
Local Definition wrapped i j := G.fix1 0 (binary_body i j).
Local Definition binary_def := {| dname := G.g_name; dtype := fn;
   dbody := binary_body 1 0; rarg := 0; dsort := G.g_sort |}.

(** The two arguments call the same member on different descendants.
    Replacing either with the original input must fail independently. *)
Example two_results :
  supplemental completed_stage Σ binary_ctx (wrapped 1 0) = true /\
  supplemental completed_stage Σ binary_ctx (wrapped 2 0) = false /\
  supplemental completed_stage Σ binary_ctx (wrapped 1 2) = false /\
  supplemental completed_stage Σ ambient (wrapped 1 0) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example two_results_typed : Σ ⨾ binary_ctx ⊢ tFix (wrapped 1 0) 0 : fn.
Proof.
  have outer : wf_local Σ binary_ctx.
  { constructor; [constructor|]. apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity]. }
  have w : wf_local Σ (fix_context (wrapped 1 0) ++ binary_ctx).
  { constructor; [exact outer|]. apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 4); [exact outer|vm_compute; reflexivity]. }
  have w1 := push _ w. have w2 := push _ w1. have w3 := push _ w2.
  eapply (staged_replay_fix completed_stage Σ X.ds binary_ctx (wrapped 1 0) 0 binary_def).
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exact outer.
  - reflexivity.
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [exact outer|vm_compute; reflexivity].
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| | |constructor].
    + change (Σ ⨾ (fix_context (wrapped 1 0) ++ binary_ctx) ⊢ binary_def.(dbody) : fn).
      apply type_Lambda.
      * apply ReplayObligations.checked_binder; [reflexivity|].
        apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
      * apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
      * apply (typed_case 1); [exact w1| |].
        -- apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
        -- apply (typed_case 2); [exact w2| |].
           ++ apply (ReplayObligations.check_sound Σ 2); [exact w2|vm_compute; reflexivity].
           ++ apply (ReplayObligations.check_sound Σ 6); [exact w3|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 4); [exact w|vm_compute; reflexivity].
  - apply CandidateTyping.CandidateTyping.domains_check_sound;
      [first [exact w|exact fn_ctx|assumption|exact (@fn_ctx typed_guard)]
      |first [vm_compute; reflexivity|destruct index as [->| ->]; vm_compute; reflexivity]].
Qed.

(** This block needs no recursive call. The inner case is an ordinary
    typed expression inside the structural branch obligation. *)
Local Definition inside t := G.fix1 0
  (lam_nat G.natT (X.target_case 1 (X.target_case 2 t))).
Local Definition no_call := inside G.zero.
Local Definition with_call := inside (rec_call 1).
Example nested_constant_accepted :
  @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    X.ds false [] (map template_erased_definition no_call) = true /\
  GuardDef.structural_guard Fix Σ.1 no_call = true /\
  wf_fixpoint_gen (lookup_env Σ.1) no_call = true /\
  supplemental completed_stage Σ [] no_call = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Lemma inside_types t : All_def_type_c (typing Σ) [] (inside t).
Proof.
  econstructor 2 with (s:=G.g_sort); [repeat constructor| |constructor].
  apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity].
Qed.

Local Lemma inside_bodies t :
  ReplayObligations.exactb Σ (x :: x :: x :: fix_context rule) t G.natT = true ->
  All_def_body_c (typing Σ) (fix_context (inside t)) [] (inside t).
Proof.
  intro leaf. have w := @fn_ctx typed_guard.
  have w1 := push _ w. have w2 := push _ w1. have w3 := push _ w2.
  econstructor 2 with (s:=G.g_sort); [repeat constructor| | |constructor].
  - change (Σ ⨾ (fix_context rule) ⊢ lam_nat G.natT (X.target_case 1 (X.target_case 2 t)) : fn).
    apply type_Lambda.
    + apply ReplayObligations.checked_binder; [reflexivity|].
      apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
    + apply (typed_case 1); [exact w1| |].
      * apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
      * apply (typed_case 2); [exact w2| |].
        -- apply (ReplayObligations.check_sound Σ 2); [exact w2|vm_compute; reflexivity].
        -- exact (ReplayObligations.exactb_sound Σ _ _ _ w3 leaf).
  - apply (ReplayObligations.check_sound Σ 4); [exact w|vm_compute; reflexivity].
Qed.

Local Lemma no_call_bodies :
  All_def_body_c (typing Σ) (fix_context no_call) [] no_call.
Proof. apply inside_bodies. vm_compute. reflexivity. Qed.

(** Even typed definitions do not imply completeness of the exact
    obligation decision. This concerns the sufficient check only. *)
Example no_universal_coverage : ~ covers_stage completed_stage Σ X.ds.
Proof.
  intro all.
  have pass := all [] no_call localenv_nil (All_def_type_of_c (inside_types G.zero))
    (All_def_body_of_c no_call_bodies) (proj1 nested_constant_accepted).
  exact (diff_true_false (eq_trans (eq_sym pass) (proj2 (proj2 (proj2 nested_constant_accepted))))).
Qed.

(** The original decision leaves the shifted inner case pending.
    Use the match in the ordinarily typed body, checking its scrutinee
    and arms again in the three-binder obligation context. *)
Example nested_constant_resolved :
  #|ReplayObligations.pending Σ [] (guard_obligations Σ no_call)| = 1 /\
  ReplayCases.remaining Σ [] no_call (guard_obligations Σ no_call) = [].
Proof. vm_compute. split; reflexivity. Qed.

Example nested_constant_typed : Σ ⨾ [] ⊢ tFix no_call 0 : fn.
Proof.
  apply (staged_replay_fix_cases completed_stage Σ X.ds [] no_call 0 (nth 0 no_call rd)).
  - reflexivity.
  - exact (proj1 nested_constant_accepted).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exact (proj2 nested_constant_resolved).
  - constructor.
  - reflexivity.
  - apply inside_types.
  - exact no_call_bodies.
  - apply CandidateTyping.CandidateTyping.domains_check_sound;
      [first [exact w|exact fn_ctx|assumption|exact (@fn_ctx typed_guard)]
      |first [vm_compute; reflexivity|destruct index as [->| ->]; vm_compute; reflexivity]].
Qed.
(** The recursive call on the outer predecessor becomes a local
    induction hypothesis beneath the inner successor binder. *)
Example nested_recursive_resolved :
  GuardDef.structural_guard Fix Σ.1 with_call = true /\
  #|ReplayObligations.pending Σ [] (guard_obligations Σ with_call)| = 1 /\
  ReplayCases.remaining Σ [] with_call (guard_obligations Σ with_call) = [].
Proof. vm_compute. repeat split; reflexivity. Qed.

Example nested_recursive_typed : Σ ⨾ [] ⊢ tFix with_call 0 : fn.
Proof.
  apply (staged_replay_fix_cases completed_stage Σ X.ds [] with_call 0 (nth 0 with_call rd)).
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exact (proj2 (proj2 nested_recursive_resolved)).
  - constructor.
  - reflexivity.
  - apply inside_types.
  - apply inside_bodies. vm_compute. reflexivity.
  - apply CandidateTyping.CandidateTyping.domains_check_sound;
      [first [exact w|exact fn_ctx|assumption|exact (@fn_ctx typed_guard)]
      |first [vm_compute; reflexivity|destruct index as [->| ->]; vm_compute; reflexivity]].
Qed.

Local Definition revisit mf i t :=
  ReplayCases.replay Σ mf 4 [x;x;x]
    (tCase X.ci X.pred1 (tRel i) [X.right 2 t 0; X.right 2 t 1]) G.natT.

Example recheck_changed_parts :
  revisit with_call 1 (tRel 1) = true /\
  revisit with_call 3 (tRel 1) = false /\
  revisit with_call 1 (tRel 4) = false /\
  revisit with_call 1 G.natT = false /\
  revisit [] 1 (tRel 1) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Definition consumer := tProd G.g_name G.g_sort G.g_sort fn G.natT.
Local Definition consume_ctx := [vass G.g_name G.g_sort consumer].
Local Definition named_arg : aname :=
  {| binder_name := nNamed "arg"; binder_relevance := Relevant |}.
(** A closed block may take its method as an explicit argument.
    Only the predecessor captured outside the callback is smaller. *)
Local Definition closed_callback na :=
  let recursive := tApp G.g_name G.g_sort G.g_sort consumer fn (tRel 5) (tRel 4) in
  let cb := tLambda na G.g_sort G.g_sort G.natT G.natT (apply_nat recursive (tRel 1)) in
  let use := tApp G.g_name G.g_sort G.g_sort fn G.natT (tRel 3) cb in
  let body := lam_nat G.natT (X.target_case 1 (X.target_case 2 use)) in
  [{| dname := G.g_name; rarg := 1; dsort := G.g_sort;
      dtype := tProd G.g_name G.g_sort G.g_sort consumer fn;
      dbody := tLambda G.g_name G.g_sort G.g_sort consumer fn body |}].
Lemma closed_callback_names :
  upto_names (tFix (closed_callback G.g_name) 0) (tFix (closed_callback named_arg) 0).
Proof.
  unfold upto_names, closed_callback.
  repeat first [reflexivity | constructor].
Qed.

Example closed_callback_replay :
  Select.closed_replayb Σ (closed_callback G.g_name) = true /\
  Select.closed_replayb Σ (closed_callback named_arg) = true /\
  Select.closed_replayb Σ (closed_callback
    {| binder_name := nNamed "arg"; binder_relevance := Irrelevant |}) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Rename a binder inside the function type of a callback argument. *)
Local Definition deep_callback na :=
  let ty := tProd G.g_name G.g_sort G.g_sort fn G.natT in
  let consumer := tProd G.g_name G.g_sort G.g_sort ty G.natT in
  let dom := tProd na G.g_sort G.g_sort G.natT G.natT in
  let recursive := tApp G.g_name G.g_sort G.g_sort consumer fn (tRel 5) (tRel 4) in
  let cb := tLambda G.g_name G.g_sort G.g_sort dom G.natT (apply_nat recursive (tRel 1)) in
  let use := tApp G.g_name G.g_sort G.g_sort ty G.natT (tRel 3) cb in
  let body := lam_nat G.natT (X.target_case 1 (X.target_case 2 use)) in
  [{| dname := G.g_name; rarg := 1; dsort := G.g_sort;
      dtype := tProd G.g_name G.g_sort G.g_sort consumer fn;
      dbody := tLambda G.g_name G.g_sort G.g_sort consumer fn body |}].

Example deep_callback_replay :
  upto_names (tFix (deep_callback G.g_name) 0) (tFix (deep_callback named_arg) 0) ×
  (Select.closed_replayb Σ (deep_callback G.g_name) = true /\
   Select.closed_replayb Σ (deep_callback named_arg) = true).
Proof.
  split.
  - unfold upto_names, deep_callback. repeat first [reflexivity | constructor].
  - vm_compute. split; reflexivity.
Qed.

(** The major argument and the two case predicates may spell the
    binder in a uniform parameter differently. *)
Local Definition param_block na :=
  let ind := mkInd G.ulst_kn 0 in
  let T := tInd ind G.g_inst [fn] in
  let step := fun na t =>
    let p : predicate term :=
      {| puinst := G.g_inst; pparams := [tProd na G.g_sort G.g_sort G.natT G.natT];
         pindices := []; psort := G.g_sort;
         pcontext := [vass G.g_name G.g_sort T]; preturn := G.natT |} in
    tCase (mk_case_info ind 1 Relevant) p (tRel 0)
      [mk_branch [] G.zero; mk_branch [vass G.g_name G.g_sort T] t] in
  [{| dname := G.g_name; rarg := 0; dsort := G.g_sort;
      dtype := tProd G.g_name G.g_sort G.g_sort T G.natT;
      dbody := lam_nat T (step G.g_name (step na
        (tApp G.g_name G.g_sort G.g_sort T G.natT (tRel 3) (tRel 0)))) |}].

Example param_replay :
  upto_names (tFix (param_block G.g_name) 0) (tFix (param_block named_arg) 0) ×
  (Select.closed_replayb Σ (param_block G.g_name) = true /\
   Select.closed_replayb Σ (param_block named_arg) = true).
Proof.
  split.
  - unfold upto_names, param_block. repeat first [reflexivity | constructor].
  - vm_compute. split; reflexivity.
Qed.

Local Definition callback_body i :=
  lam_nat G.natT (X.target_case 1 (X.target_case 2
    (tApp G.g_name G.g_sort G.g_sort fn G.natT (tRel 4)
      (lam_nat G.natT (apply_nat (tRel 4) (tRel i)))))).
Local Definition callback_block i := G.fix1 0 (callback_body i).

Local Definition callback_def i := {| dname := G.g_name; dtype := fn;
   dbody := callback_body i; rarg := 0; dsort := G.g_sort |}.

(** The callback argument (0) has no descent evidence. The two
    predecessors (1 and 2) keep theirs. The original input (3) is
    accessible but is not strictly smaller. *)
Example callback_descent :
  map (fun i => @template_recursive_guard lean_template_guard
    Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) X.ds false (trans_local consume_ctx)
    (map template_erased_definition (callback_block i))) [0;1;2;3] = [false;true;true;false] /\
  map (fun i => alignment_at completed_stage Σ consume_ctx (callback_block i)
    (ReplayDepth.bound (callback_block i))) [0;1;2;3] = [false;true;true;false] /\
  GuardDef.structural_guard Fix Σ.1 (callback_block 1) = false /\
  supplemental completed_stage Σ consume_ctx (callback_block 1) = true /\
  supplemental completed_stage Σ ambient (callback_block 1) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Two base cases and the ambient method do not suffice. The callback
    also needs its codomain to be sorted under the new binder. *)
Example callback_requires_codomain :
  let mf := callback_block 1 in
  let obs := guard_obligations Σ mf in
  let h := erased_hint X.ds (ReplayDepth.bound mf) mf in
  #|obs| = 4 /\
  @replay_check (with_obs (fun _ _ => obs)) Σ consume_ctx mf h
    G.nat_kn G.nat_block G.g_inst = true /\
  @replay_check (with_obs (fun _ _ => firstn 3 obs)) Σ consume_ctx mf h
    G.nat_kn G.nat_block G.g_inst = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The immediate predecessor takes the structural route. Its
    shifted callback is reconstructed by the case replay pass. *)
Example callback_structural :
  GuardDef.structural_guard Fix Σ.1 (callback_block 2) = true /\
  #|ReplayObligations.pending Σ consume_ctx (guard_obligations Σ (callback_block 2))| = 1 /\
  ReplayCases.remaining Σ consume_ctx (callback_block 2)
    (guard_obligations Σ (callback_block 2)) = [].
Proof. vm_compute. repeat split; reflexivity. Qed.

Example captured_callback_typed i :
  (i = 1 \/ i = 2) -> Σ ⨾ consume_ctx ⊢ tFix (callback_block i) 0 : fn.
Proof.
  intro index.
  have outer : wf_local Σ consume_ctx.
  { constructor; [constructor|]. apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity]. }
  have w : wf_local Σ (fix_context (callback_block i) ++ consume_ctx).
  { constructor; [exact outer|]. apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 4); [exact outer|vm_compute; reflexivity]. }
  have w1 := push _ w. have w2 := push _ w1. have w3 := push _ w2.
  eapply (staged_replay_fix_cases completed_stage Σ X.ds consume_ctx (callback_block i) 0 (callback_def i)).
  - reflexivity.
  - destruct index as [->| ->]; vm_compute; reflexivity.
  - destruct index as [->| ->]; vm_compute; reflexivity.
  - destruct index as [->| ->]; vm_compute; reflexivity.
  - destruct index as [->| ->]; vm_compute; reflexivity.
  - exact outer.
  - reflexivity.
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [exact outer|vm_compute; reflexivity].
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| | |constructor].
    + change (Σ ⨾ (fix_context (callback_block i) ++ consume_ctx) ⊢ (callback_def i).(dbody) : fn).
      apply type_Lambda.
      * apply ReplayObligations.checked_binder; [reflexivity|].
        apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
      * apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
      * apply (typed_case 1); [exact w1| |].
        -- apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
        -- apply (typed_case 2); [exact w2| |].
           ++ apply (ReplayObligations.check_sound Σ 2); [exact w2|vm_compute; reflexivity].
           ++ apply (ReplayObligations.check_sound Σ 7); [exact w3|destruct index as [->| ->]; vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 4); [exact w|vm_compute; reflexivity].
  - apply CandidateTyping.CandidateTyping.domains_check_sound;
      [first [exact w|exact fn_ctx|assumption|exact (@fn_ctx typed_guard)]
      |first [vm_compute; reflexivity|destruct index as [->| ->]; vm_compute; reflexivity]].
Qed.
End TypedRule.

Section ClosedCallbackTyping.
Local Existing Instance sprop_checker_flags.
Local Instance callback_guard : GuardChecker := Select.closed_replay.

Local Definition callback_ty := tProd G.g_name G.g_sort G.g_sort consumer fn.
Local Definition cb_block := closed_callback G.g_name.

Example closed_callback_typed : Σ ⨾ [] ⊢ tFix cb_block 0 : callback_ty.
Proof.
  have w : wf_local Σ (fix_context cb_block).
  { constructor; [constructor|]. apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 6); [constructor|vm_compute; reflexivity]. }
  have m : wf_local Σ (vass G.g_name G.g_sort consumer :: fix_context cb_block).
  { constructor; [exact w|]. apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 5); [exact w|vm_compute; reflexivity]. }
  have w1 := push _ m. have w2 := push _ w1. have w3 := push _ w2.
  eapply (ReplayObligations.checked_fix Σ 8 [] cb_block 0 (nth 0 cb_block rd)).
  - constructor.
  - vm_compute. reflexivity.
  - reflexivity.
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| |constructor].
    apply (ReplayObligations.check_sound Σ 6); [constructor|vm_compute; reflexivity].
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| | |constructor].
    + change (Σ ⨾ fix_context cb_block ⊢ (nth 0 cb_block rd).(dbody) : callback_ty).
      apply type_Lambda.
      * apply ReplayObligations.checked_binder; [reflexivity|].
        apply (ReplayObligations.check_sound Σ 5); [exact w|vm_compute; reflexivity].
      * apply (ReplayObligations.check_sound Σ 4); [exact m|vm_compute; reflexivity].
      * apply type_Lambda.
        -- apply ReplayObligations.checked_binder; [reflexivity|].
           apply (ReplayObligations.check_sound Σ 2); [exact m|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
        -- apply (typed_case 1); [exact w1| |].
           ++ apply (ReplayObligations.check_sound Σ 2); [exact w1|vm_compute; reflexivity].
           ++ apply (typed_case 2); [exact w2| |].
              ** apply (ReplayObligations.check_sound Σ 2); [exact w2|vm_compute; reflexivity].
              ** apply (ReplayObligations.check_sound Σ 10); [exact w3|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 6); [exact w|vm_compute; reflexivity].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - apply CandidateTyping.CandidateTyping.domains_check_sound;
      [first [exact w|exact fn_ctx|assumption|exact (@fn_ctx typed_guard)]
      |first [vm_compute; reflexivity|destruct index as [->| ->]; vm_compute; reflexivity]].
Qed.
End ClosedCallbackTyping.

(** A typed substitution changes the head of the method application.
    Use a real natural-number declaration with typed constructors. *)
Module MethodSubstitution.
Import G.
Local Existing Instance sprop_checker_flags.
Section TypedMethod.
Context {gc : GuardChecker}.
Definition number := vass g_name g_sort natT.
Definition mk_ctor (name : ident) (args : context) indices result : constructor_body :=
  {| cstr_name := name; cstr_args := args; cstr_indices := indices;
     cstr_type := it_mkProd_or_LetIn args g_sort result;
     cstr_arity := context_assumptions args |}.
Definition numbers : one_inductive_body :=
  {| ind_name := "nat"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
     ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny;
     ind_ctors := [mk_ctor "O" [] [] natT; mk_ctor "S" [number] [] natT];
     ind_projs := []; ind_relevance := Relevant |}.
Definition nums := block_with numbers.
Definition prefix := add_global_decl empty_global_env (nat_kn, InductiveDecl nums).
Local Ltac verify w :=
  apply (ReplayObligations.check_sound _ 8); [apply w|vm_compute; reflexivity].
Local Ltac sorted s :=
  split; [exact tt|]; exists s; split;
    [verify (@localenv_nil)|constructor; split; [exact I|reflexivity]].
Local Ltac binder w :=
  apply ReplayObligations.checked_binder; [reflexivity|verify w].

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
        -- sorted g_sort.
        -- split; [exact tt|]. split; [binder (@localenv_nil)|constructor; reflexivity].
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
    + apply cpa_recursive with (body:=numbers); [reflexivity|constructor|split; reflexivity].
    + apply cpc_outer_conclusion. constructor.
  - repeat constructor.
Qed.

Local Definition local_env := empty_ext prefix.
Lemma prefix_wf : wf local_env.
Proof.
  have empty : wf_ext (empty_ext empty_global_env).
  { apply on_global_env_ext_empty_ext. split; [exact LeanGuardBoundary.LeanGuardBoundary.environment_wf.1|constructor]. }
  split; [exact empty.1.1|].
  constructor; [constructor|]. constructor;
    [constructor|exact (unbox empty.2)|exact numbers_ok].
Qed.

Local Definition identity_method := tLambda g_name g_sort g_sort natT natT (tRel 0).
Local Definition replace_method : nat -> term := fun _ => identity_method.

Lemma typed_method : local_env ⨾ [] ⊢s replace_method : ambient.
Proof.
  split.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    change (local_env ⨾ [] ⊢ identity_method : tProd g_name g_sort g_sort natT natT).
    verify (@localenv_nil).
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    intros b hb. discriminate.
Qed.

(** The higher-order identity returns the first-order identity while
    the decreasing recursive result is still pending. *)
Local Definition returned_method :=
  tApp g_name g_sort g_sort fn fn
    (tLambda g_name g_sort g_sort fn fn (tRel 0)) identity_method.
Local Definition replace_returned : nat -> term := fun _ => returned_method.

Lemma typed_returned : local_env ⨾ [] ⊢s replace_returned : ambient.
Proof.
  split.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    change (local_env ⨾ [] ⊢ returned_method : tProd g_name g_sort g_sort natT natT).
    verify (@localenv_nil).
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    intros b hb. discriminate.
Qed.

(** The checked head binds and returns the identity. Neither the binding
    nor its body can refer to the enclosing recursive function. *)
Local Definition let_method := tLetIn g_name g_sort identity_method fn (tRel 0) fn.
Local Definition replace_let : nat -> term := fun _ => let_method.

Lemma typed_let : local_env ⨾ [] ⊢s replace_let : ambient.
Proof.
  split.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    change (local_env ⨾ [] ⊢ let_method : fn).
    verify (@localenv_nil).
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    intros b hb. discriminate.
Qed.

(** The substitution law also quantifies over open substitutions. *)
Local Definition capture_method := tLambda g_name g_sort g_sort natT natT (tRel 1).
Local Definition replace_capture : nat -> term := fun _ => capture_method.

Lemma typed_capture : local_env ⨾ [number] ⊢s replace_capture : ambient.
Proof.
  have w : wf_local local_env [number] by
    (constructor 2; [constructor|binder (@localenv_nil)]).
  split.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    change (local_env ⨾ [number] ⊢ capture_method : fn).
    verify w.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    intros b hb. discriminate.
Qed.

End TypedMethod.

(** Instantiation in [GuardCheckerCorrect] assumes a typed substitution,
    but no typing derivation for the guarded block. A constructor in
    function position is thus a relevant test of erasure. *)
Local Definition replace_zero : nat -> term := fun _ => zero.
Lemma typed_zero {gc : GuardChecker} : local_env ⨾ [] ⊢s replace_zero : [number].
Proof.
  split.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    change (local_env ⨾ [] ⊢ zero : natT).
    apply (ReplayObligations.check_sound _ 8); [constructor|vm_compute; reflexivity].
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    intros b hb. discriminate.
Qed.

(** Unlike an application to an ordinary constructor, [via_method] passes a
    recursive result. The application still needs the descent scan. *)
Section Lookup.
Local Instance gc : GuardChecker := Select.lookup_replay ReplayDepth.bound.
Example lookup_identity :
  fix_guard local_env ambient via_method /\
  fix_guard local_env [] (inst_mfix via_method replace_method).
Proof. vm_compute. split; reflexivity. Qed.

(** The unrestricted law would also have to handle an untyped source
    using a number as a function. *)
Example method_inst_fails (flags : checker_flags) :
  @GuardCheckerCorrect flags gc -> False.
Proof.
  intros correct.
  have accepted : fix_guard local_env [number] via_method by vm_compute; reflexivity.
  have rejected : ~ fix_guard local_env [] (inst_mfix via_method replace_zero)
    by vm_compute; discriminate.
  apply rejected.
  exact (@guard_inst flags gc correct sprop_checker_flags _ Fix local_env
    prefix_wf [] [number] via_method replace_zero typed_zero accepted).
Qed.
End Lookup.

Section Synchronized.
Local Instance synchronized : GuardChecker := M.pcuic_lean_guard.
Example synchronized_identity :
  fix_guard local_env ambient via_method /\
  fix_guard local_env [] (inst_mfix via_method replace_method).
Proof. vm_compute. split; reflexivity. Qed.

Example synchronized_returned :
  fix_guard local_env [] (inst_mfix via_method replace_returned).
Proof. vm_compute. reflexivity. Qed.

Example synchronized_let :
  fix_guard local_env [] (inst_mfix via_method replace_let).
Proof. vm_compute. reflexivity. Qed.

Example synchronized_capture :
  fix_guard local_env [number] (inst_mfix via_method replace_capture).
Proof. vm_compute. reflexivity. Qed.
End Synchronized.

Section StructuralExtension.
Local Instance extended : GuardChecker := NestedStructural.checker.

(** The direct recursive field can be passed through an ambient method.
    Its identity substitution follows from the same law as any substitution. *)
Local Definition direct_method := G.fix1 0 (tLambda G.g_name G.g_sort G.g_sort G.natT G.natT
  (X.target_case 1 (apply_nat (tRel 3) (apply_nat (tRel 2) (tRel 0))))).

Example direct_method_preserved :
  fix_guard local_env ambient direct_method /\
  fix_guard local_env [] (inst_mfix direct_method replace_method).
Proof.
  have ok : fix_guard local_env ambient direct_method by vm_compute; reflexivity.
  split; [exact ok|].
  exact (@guard_inst sprop_checker_flags extended (nested_structural_correct _) sprop_checker_flags
    _ Fix local_env prefix_wf [] ambient direct_method replace_method typed_method ok).
Qed.

(** The two successive matches in [via_method] need another descent rule.
    This example records the coverage boundary on both sides of substitution. *)
Example deeper_method_outside_fragment :
  NestedStructural.accepts prefix via_method = false /\
  NestedStructural.accepts prefix (inst_mfix via_method replace_method) = false.
Proof. vm_compute. split; reflexivity. Qed.
End StructuralExtension.

Section NestedMethod.
Local Instance open_guard : GuardChecker := OpenStructural.checker.

Example deeper_method_preserved :
  fix_guard local_env ambient via_method /\
  fix_guard local_env [] (inst_mfix via_method replace_method).
Proof.
  have ok : fix_guard local_env ambient via_method by vm_compute; reflexivity.
  split; [exact ok|].
  exact (@guard_inst sprop_checker_flags open_guard (OpenStructural.open_structural_correct _) sprop_checker_flags
    _ Fix local_env prefix_wf [] ambient via_method replace_method typed_method ok).
Qed.

Example method_steps :
  guard_obligations local_env via_method =
    [NestedMatches.entry G.zero G.natT; NestedMatches.entry (tRel 0) (NestedMatches.step_type (mkInd G.nat_kn 0))] /\
  guard_obligations local_env (inst_mfix via_method replace_method) =
    [NestedMatches.entry G.zero G.natT; NestedMatches.entry identity_method (NestedMatches.step_type (mkInd G.nat_kn 0))].
Proof. vm_compute. split; reflexivity. Qed.
Local Definition three_matches method arg :=
  G.fix1 0 (tLambda G.g_name G.g_sort G.g_sort G.natT G.natT
    (X.target_case 1 (X.target_case 2 (X.target_case 3
      (apply_nat method (apply_nat (tRel 4) (tRel arg))))))).

Local Definition decisions mf :=
  (OpenStructural.accepts prefix mf,
   @template_guard OpenStructural.template prefix.(universes) local_env.2 prefix.(retroknowledge)
      X.ds false [] (map template_erased_definition mf)).

Example nested_method_both :
  decisions via_method = (true,true) /\
  decisions (inst_mfix via_method replace_method) = (true,true) /\
  decisions (three_matches (tRel 5) 0) = (true,true).
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Under three successor binders the original major is at 3 and the
    recursive function at 4. Neither is a free method. *)
Example reject_original_or_captured :
  decisions (three_matches (tRel 5) 3) = (false,false) /\
  decisions (three_matches (tRel 4) 0) = (false,false).
Proof. vm_compute. split; reflexivity. Qed.
End NestedMethod.

(** The raw law quantifies over untyped blocks as well. Constructor
    applications now check their arguments for descent. Use an inductive
    type in method position instead. The substitution itself is typed,
    while the resulting application is outside the typed fragment. *)
Local Definition type_slot := vass g_name (Sort.super g_sort) (tSort g_sort).
Local Definition replace_type : nat -> term := fun _ => natT.

Lemma typed_type {gc : GuardChecker} : local_env ⨾ [] ⊢s replace_type : [type_slot].
Proof.
  split.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    change (local_env ⨾ [] ⊢ natT : tSort g_sort).
    apply (ReplayObligations.check_sound _ 8); [constructor|vm_compute; reflexivity].
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    intros b hb. discriminate.
Qed.

Section RawSynchronized.
Local Instance raw_synchronized : GuardChecker := M.pcuic_lean_guard.
Example synchronized_inst_fails (flags : checker_flags) :
  @GuardCheckerCorrect flags raw_synchronized -> False.
Proof.
  intros correct.
  have accepted : fix_guard local_env [type_slot] via_method by vm_compute; reflexivity.
  have rejected : ~ fix_guard local_env [] (inst_mfix via_method replace_type)
    by vm_compute; discriminate.
  apply rejected.
  exact (@guard_inst flags raw_synchronized correct sprop_checker_flags _ Fix local_env
    prefix_wf [] [type_slot] via_method replace_type typed_type accepted).
Qed.
End RawSynchronized.

Local Definition staged_numbers :=
  stage_completed (match trans_global_decls prefix.(declarations) with
    | Some ds => ds | None => [] end).
Local Lemma numbers_translation :
  staged_declarations_translation prefix.(declarations) staged_numbers.
Proof.
  unfold staged_numbers. generalize (staged_translation_completed prefix.(declarations)).
  destruct (trans_global_decls _) eqn:h; [intro step; exact (step _ eq_refl)|].
  vm_compute in h. discriminate.
Qed.

(** Even a different PCUIC implementation cannot agree on *all* erasures
    and satisfy the guard laws. The typed correspondence has a stronger
    premise on the guard and is not ruled out by this argument. *)
Theorem callback_coincidence_impossible {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    (same : @TemplateFixGuardCoincide sprop_checker_flags gc pc pst StructuralCallbacks.template)
    (flags : checker_flags) : @GuardCheckerCorrect flags gc -> False.
Proof.
  intros correct. destruct same as [iff].
  have accepted : fix_guard local_env [type_slot] via_method.
  { apply (proj1 (iff local_env staged_numbers [type_slot] via_method numbers_translation)).
    vm_compute. reflexivity. }
  have rejected : ~ fix_guard local_env [] (inst_mfix via_method replace_type).
  { intro yes. apply (proj2 (iff local_env staged_numbers [] _ numbers_translation)) in yes.
    vm_compute in yes. discriminate. }
  apply rejected.
  exact (@guard_inst flags gc correct sprop_checker_flags _ Fix local_env
    prefix_wf [] [type_slot] via_method replace_type typed_type accepted).
Qed.

Example erased_callback_inst_fails obs (flags : checker_flags) :
  @GuardCheckerCorrect flags (StructuralCallbacks.checker obs) -> False.
Proof.
  apply callback_coincidence_impossible.
  exact (@template_fix_guard_coincide sprop_checker_flags _ _ _ _
    (StructuralCallbacks.coincidence obs)).
Qed.

(** On the same witness the certified checker uses the annotated method
    rule. No callback registration is needed, even after substitution. *)
Example callback_inst_preserved evidence :
  let gc := CertifiedCallbacks.CertifiedCallbacks.checker evidence in
  @fix_guard gc local_env [type_slot] via_method /\
  @fix_guard gc local_env [] (inst_mfix via_method replace_type).
Proof.
  cbn zeta. split; left; vm_compute; reflexivity.
Qed.
End MethodSubstitution.
End ReplayTests.
