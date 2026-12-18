(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICReflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICUnivSubst PCUICGuard.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard TemplateLeanGuard.
From MetaRocq.SafeChecker.GuardChecker Require PCUICStructuralGuardTests.
From MetaRocq.SetModel Require Import SetTheory ModelLeanGuard ModelNestedGuardTests.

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
Local Definition nat_body := G.body_with "nat" [G.ctor "O" []; G.ctor "S" [x]].
Local Lemma nat_declared : declared_inductive Σ.1 (mkInd G.nat_kn 0) G.nat_block nat_body.
Proof.
  split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
Qed.
Local Lemma nat_sort Γ : wf_local Σ Γ -> Σ ⨾ Γ ⊢ G.natT : tSort G.g_sort.
Proof.
  intro wfΓ.
  have e : subst_instance G.g_inst G.g_sort = G.g_sort by apply eqb_eq; reflexivity.
  rw -e. eapply type_Ind with (mdecl:=G.nat_block) (idecl:=nat_body).
  - exact (wf_local_c_of_wf_local wfΓ).
  - exact nat_declared.
  - reflexivity.
  - constructor.
Qed.
Local Lemma nat_assumption Γ : wf_local Σ Γ ->
  lift_typing typing Σ Γ (j_vass_s G.g_name G.natT G.g_sort).
Proof.
  intro wfΓ. split; [exact tt|]. exists G.g_sort. split; [exact (nat_sort _ wfΓ)|].
  constructor. split; reflexivity.
Qed.
Local Lemma nat_zero Γ : wf_local Σ Γ -> Σ ⨾ Γ ⊢ G.zero : G.natT.
Proof.
  intro wfΓ.
  exact (type_Construct Σ Γ (mkInd G.nat_kn 0) 0 G.g_inst [] G.nat_block nat_body (G.ctor "O" [])
    (wf_local_c_of_wf_local wfΓ) (conj nat_declared eq_refl) eq_refl
    (ctx_inst_nil _ _)).
Qed.

Example typed_obligations :
  All (on_obligation (typing Σ) []) (guard_obligations Σ X.mf).
Proof.
  have e : guard_obligations Σ X.mf =
      [zero_ob [x]; zero_ob [vass G.g_name (subst_instance G.g_inst G.g_sort) G.natT;x]]
    by vm_compute; reflexivity.
  have es : subst_instance G.g_inst G.g_sort = G.g_sort by apply eqb_eq; reflexivity.
  rw e es.
  have h0 : wf_local Σ [] by constructor.
  have h1 : wf_local Σ [x] by constructor; [exact h0|exact (nat_assumption _ h0)].
  have h2 : wf_local Σ [x;x] by constructor; [exact h1|exact (nat_assumption _ h1)].
  constructor.
  - split.
    + exact (type_Lambda _ _ _ _ _ _ _ _ (nat_assumption _ h0) (nat_sort _ h1) (nat_zero _ h1)).
    + exact (type_Prod _ _ _ _ _ _ _ (nat_assumption _ h0) (nat_sort _ h1)).
  - constructor; [|constructor].
    have inner := type_Prod _ _ _ _ _ _ _ (nat_assumption _ h1) (nat_sort _ h2).
    split.
    + exact (type_Lambda _ _ _ _ _ _ _ _ (nat_assumption _ h0) inner
        (type_Lambda _ _ _ _ _ _ _ _ (nat_assumption _ h1) (nat_sort _ h2) (nat_zero _ h2))).
    + exact (type_Prod _ _ _ _ _ _ _ (nat_assumption _ h0) inner).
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
End ReplayTests.
