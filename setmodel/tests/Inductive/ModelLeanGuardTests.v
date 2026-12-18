(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICReflect PCUICCumulativitySpec PCUICCases.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICUnivSubst PCUICGuard.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateConversionFoundations TemplateStaged.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard TemplateLeanGuard.
From MetaRocq.SafeChecker.GuardChecker Require PCUICStructuralGuardTests.
From MetaRocq.SetModel Require Import SetTheory ModelLeanGuard ModelNestedGuardTests ReplayObligations.

Module ReplayTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module X := AlignmentTest Z C.
Module G := PCUICStructuralGuardTests.
Module M := ModelLeanGuard.ModelLeanGuard Z C.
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
Local Instance typed_guard : GuardChecker := replay_guard (from_erasure 3).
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
    G.g_sort (Sort.super G.g_sort)).
  - apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
  - exact arg.
  - apply (ReplayObligations.check_sound Σ 3); [exact w|vm_compute; reflexivity].
Qed.

Local Lemma typed_case h Γ b :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ tRel 0 : G.natT ->
  Σ ⨾ (x :: Γ) ⊢ b : G.natT -> Σ ⨾ Γ ⊢ X.target_case h b : G.natT.
Proof.
  intros w arg step.
  have ext := push Γ w.
  have ctx : case_predicate_context X.ci G.nat_block nat_body X.pred1 = [x].
  { apply eqb_eq. vm_compute. reflexivity. }
  have ret : case_type [x] X.pred1 [] (tRel 0) = result (tRel 0).
  { apply eqb_eq. vm_compute. reflexivity. }
  apply (type_Conv _ _ _ (result (tRel 0)) _ G.g_sort); [|apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity]
                     |exact (motive_beta _ _ w arg)].
  rw -ret -ctx.
  apply (type_Case Σ Γ X.ci X.pred1 (tRel 0) [X.right h b 0;X.right h b 1] []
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
           ++ apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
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

Example applied_rule_typed : Σ ⨾ [] ⊢ tFix rule 0 : fn.
Proof.
  eapply (erased_replay_fix 3 4 Σ [] rule _ G.nat_kn G.nat_block G.g_inst 0 rd).
  - reflexivity.
  - vm_compute. reflexivity.
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - constructor.
  - reflexivity.
  - econstructor 2 with (s:=G.g_sort); [repeat constructor| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity].
  - econstructor 2 with (s:=G.g_sort); [repeat constructor|exact typed_body| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [exact fn_ctx|vm_compute; reflexivity].
  - vm_compute. reflexivity.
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

Example pending_rule :
  @fix_guard (replay_guard (from_stages 3 pending_stage)) pending_env [] rule /\
  wf_fixpoint pending_env rule /\
  ∥ All (on_obligation (@typing sprop_checker_flags
    (replay_guard (from_stages 3 pending_stage)) pending_env) [])
    (replay_obligations (from_stages 3 pending_stage) pending_env rule) ∥.
Proof.
  apply (staged_replay_sound 3 pending_stage pending_env pending [] rule 4).
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - constructor.
Qed.
End TypedRule.
End ReplayTests.
