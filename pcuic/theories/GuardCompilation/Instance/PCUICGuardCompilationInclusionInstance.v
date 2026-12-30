(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulSize.
From MetaRocq.PCUIC.GuardCompilation Require Import PCUICGuardCompilationSpecification PCUICGuardCompilationPreservation.
From MetaRocq.PCUIC.GuardCompilation.Instance Require Import PCUICGuardCompilationIdentityInstance.
Import PCUICEnvironment.
Local Open Scope type_scope.

(** A guard is included in another if every block it accepts is also
    accepted by the other guard, in the same context and environment. *)
Definition GuardInclusion (gc_source gc_target : GuardChecker) : Prop :=
  forall kind Σ Γ defs,
    @guard gc_source kind Σ Γ defs -> @guard gc_target kind Σ Γ defs.

Section Inclusion.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}
  (inc : GuardInclusion gc_source gc_target)
  (target_empty : forall Σ defs, @guard_obligations gc_target Σ defs = []).
Context (Σ : global_env_ext).
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation Ty := (@typing cf gc_target Σ).
Local Abbreviation Conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ).
Local Abbreviation TPack := (fun Γ t T => (Src Γ t T × Ty Γ t T)%type).
Local Abbreviation CPack := (fun Γ t u T =>
  (@convSpec0 cf gc_source (@typing cf gc_source) Σ Γ t u T × Conv Γ t u T)%type).

Local Lemma include_lift_typing Γ j :
  lift_typing1 TPack Γ j -> lift_typing1 Ty Γ j.
Proof. intros h. eapply (lt_conj_impl (gc := gc_source)); [exact h|]. intros; assumption. Qed.

Local Lemma include_context Γ :
  All_local_env (lift_typing1 TPack) Γ -> All_local_env (lift_typing1 Ty) Γ.
Proof. intros h. eapply (wfl_conj_impl (gc := gc_source)); [exact h|]. intros; assumption. Qed.

Local Lemma include_def_types Γ defs :
  All (on_def_type (lift_typing1 TPack) Γ) defs ->
  All (on_def_type (lift_typing1 Ty) Γ) defs.
Proof. intros h. eapply (all_on_def_type_conj_impl (gc := gc_source)); [exact h|]. intros; assumption. Qed.

Local Lemma include_def_bodies Γ Δ defs :
  All (on_def_body (lift_typing1 TPack) Δ Γ) defs ->
  All (on_def_body (lift_typing1 Ty) Δ Γ) defs.
Proof. intros h. eapply (all_on_def_body_conj_impl (gc := gc_source)); [exact h|]. intros; assumption. Qed.

Local Lemma include_conv_prims Γ p p' :
  conv_prims CPack (eq_universe Σ) Γ p p' ->
  conv_prims Conv (eq_universe Σ) Γ p p'.
Proof.
  intros [i|x|str|a a' hU [_ hty] [_ hdef] hvals]; try constructor; try assumption.
  eapply All2_impl; [exact hvals|]. intros ? ? [_ h]. exact h.
Qed.

Local Ltac include_case_conditions :=
  eapply (csc_conj_impl (gc := gc_source));
    [eassumption | intros; assumption |
     first [apply include_context | intros; apply wf_local_c_of_wf_local, include_context; assumption] |
     intros; assumption].

Local Ltac include_case_branches :=
  eapply (cbt_conj_impl (gc := gc_source));
    [eassumption |
     first [apply include_context | intros; apply wf_local_c_of_wf_local, include_context; assumption] |
     intros; assumption].

Theorem guard_inclusion_preservation :
  (forall Γ t T, Src Γ t T -> Ty Γ t T) ×
  (forall Γ t u T, @convSpec0 cf gc_source (@typing cf gc_source) Σ Γ t u T ->
    Conv Γ t u T).
Proof.
  apply (typing_convSpec0_ind Σ Ty Conv).
  - intros. eapply type_Rel; try eassumption.
    apply wf_local_c_of_wf_local, include_context; assumption.
  - intros. eapply type_Sort; try eassumption.
    apply wf_local_c_of_wf_local, include_context; assumption.
  - intros. eapply type_Prod; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply type_Lambda; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply type_LetIn; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply type_App; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply type_Const; try eassumption.
    apply wf_local_c_of_wf_local, include_context; assumption.
  - intros. eapply type_Ind; try eassumption.
    + apply wf_local_c_of_wf_local, include_context; assumption.
    + eapply (ctx_inst_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply type_Construct; try eassumption.
    + apply wf_local_c_of_wf_local, include_context; assumption.
    + eapply (ctx_inst_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply type_Case; try eassumption.
    + include_case_conditions.
    + include_case_branches.
  - intros. eapply type_Proj; try eassumption.
    eapply (ctx_inst_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply type_Fix; try eassumption.
    + apply wf_local_c_of_wf_local, include_context; assumption.
    + eapply (inc Fix); eassumption.
    + apply All_def_type_c_of, include_def_types; assumption.
    + apply All_def_body_c_of, include_def_bodies; assumption.
    + rewrite target_empty. constructor.
  - intros. eapply type_CoFix; try eassumption.
    + apply wf_local_c_of_wf_local, include_context; assumption.
    + eapply (inc CoFix); eassumption.
    + apply All_def_type_c_of, include_def_types; assumption.
    + apply All_def_body_c_of, include_def_bodies; assumption.
  - intros. eapply type_Prim; try eassumption.
    + apply wf_local_c_of_wf_local, include_context; assumption.
    + eapply (prim_hyps_conj_impl (gc := gc_source)); [eassumption | intros; assumption | intros; assumption].
  - intros. eapply type_Conv; eassumption.
  - intros. eapply type_Up; eassumption.
  - intros. eapply type_Raise; eassumption.
  - intros. eapply type_Lower; eassumption.
  - intros. eapply type_UpA; eassumption.
  - intros. eapply type_Nat with (view := view); try eassumption.
    apply wf_local_c_of_wf_local, include_context; assumption.
  - intros. eapply type_Str; eassumption.
  - intros. eapply conv_Trans; eassumption.
  - intros. eapply conv_Sym; eassumption.
  - intros. eapply conv_Refl; eassumption.
  - intros. eapply conv_Conv; eassumption.
  - intros. eapply conv_Ind; try eassumption.
    + apply include_context; assumption.
    + eapply (conv_ctx_inst_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_Construct; try eassumption.
    + apply include_context; assumption.
    + eapply (conv_ctx_inst_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_Sort; try eassumption.
    apply include_context; assumption.
  - intros. eapply conv_Const; try eassumption.
    apply include_context; assumption.
  - intros. eapply conv_App; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply conv_Lambda; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply conv_Prod; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply conv_LetIn; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply conv_Case; try eassumption.
    + include_case_conditions.
    + include_case_branches.
    + include_case_conditions.
    + include_case_branches.
    + eapply (conv_predicate_conj_impl (gc := gc_source)); [eassumption | intros; assumption | intros; assumption].
    + eapply (conv_branches_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_Proj; try eassumption.
    eapply (conv_ctx_inst_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_Fix; try eassumption.
    + apply include_context; assumption.
    + eapply (inc Fix); eassumption.
    + eapply (inc Fix); eassumption.
    + apply include_def_types; assumption.
    + apply include_def_bodies; assumption.
    + apply include_def_types; assumption.
    + apply include_def_bodies; assumption.
    + eapply (conv_mfixpoint_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
    + rewrite target_empty. constructor.
    + rewrite target_empty. constructor.
  - intros. eapply conv_CoFix; try eassumption.
    + apply include_context; assumption.
    + eapply (inc CoFix); eassumption.
    + eapply (inc CoFix); eassumption.
    + apply include_def_types; assumption.
    + apply include_def_bodies; assumption.
    + apply include_def_types; assumption.
    + apply include_def_bodies; assumption.
    + eapply (conv_mfixpoint_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_Prim; try eassumption.
    + apply include_context; assumption.
    + eapply (prim_hyps_conj_impl (gc := gc_source)); [eassumption | intros; assumption | intros; assumption].
    + eapply (prim_hyps_conj_impl (gc := gc_source)); [eassumption | intros; assumption | intros; assumption].
    + apply include_conv_prims; assumption.
  - intros. eapply conv_beta; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply conv_zeta; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply conv_rel; try eassumption.
    apply include_context; assumption.
  - intros. eapply conv_iota_rel; try eassumption.
    + eapply (is_relevant_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
    + eapply (ctx_inst_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
    + include_case_conditions.
    + include_case_branches.
  - intros. eapply conv_iota_irrel; try eassumption.
    + eapply (is_irrelevant_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
    + include_case_conditions.
    + include_case_branches.
  - intros. eapply conv_fix; try eassumption.
    eapply (is_relevant_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_cofix_proj; eassumption.
  - intros. eapply conv_delta; eassumption.
  - intros. eapply conv_proj; try eassumption.
    eapply (ctx_inst_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_quot_lift; try eassumption.
    eapply (is_relevant_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_quot_ind; try eassumption.
    eapply (is_relevant_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_PI; try eassumption.
    eapply (is_irrelevant_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_η_fun; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply conv_η_record; eassumption.
  - intros. eapply conv_Raise; eassumption.
  - intros. eapply conv_Lower; eassumption.
  - intros. eapply conv_Up; eassumption.
  - intros. eapply conv_up_refl; eassumption.
  - intros. eapply conv_up_up; eassumption.
  - intros. eapply conv_up_Prod; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply conv_up_dom; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply conv_case_up; eassumption.
  - intros. eapply conv_fix_up; try eassumption.
    eapply (conv_mfixpoint_up_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_cofix_up; try eassumption.
    eapply (conv_mfixpoint_up_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_UpA; eassumption.
  - intros. eapply conv_upA_beta; try eassumption.
    apply include_lift_typing; assumption.
  - intros. eapply conv_up_Ind; try eassumption.
    + apply include_context; assumption.
    + eapply (ctx_inst_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
    + eapply (ctx_inst_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_Construct_irr; try eassumption.
    + apply include_context; assumption.
    + eapply (conv_ctx_inst_conj_impl (gc := gc_source)); [eassumption | intros; assumption].
  - intros. eapply conv_nat_view; eassumption.
  - intros. eapply conv_str_view; eassumption.
Qed.
End Inclusion.

Lemma guard_inclusion_wf_ext pc cf gc_source gc_target
    (inc : GuardInclusion gc_source gc_target)
  (target_empty : forall Σ defs, @guard_obligations gc_target Σ defs = []) Σ :
  @wf_ext pc cf gc_source Σ -> @wf_ext pc cf gc_target Σ.
Proof.
  intros [hwf hu]. split; [|exact hu].
  eapply on_global_env_impl; [|exact hwf].
  intros Δ Γ j _ _ hj.
  eapply lift_typing_impl; [exact hj|].
  intros t T ht. exact ((@guard_inclusion_preservation cf gc_source gc_target inc target_empty Δ).1 Γ t T ht).
Qed.

Theorem guard_inclusion_compilation pc cf gc_source gc_target
    (inc : GuardInclusion gc_source gc_target)
  (target_empty : forall Σ defs, @guard_obligations gc_target Σ defs = []) :
  GuardCompilationSpecification cf pc gc_source gc_target (translate_term identity_tFix).
Proof.
  apply fixpoint_compilation_specification.
  - intros Σ wfΣ. exists Σ. split; [apply translate_environment_identity|].
    exact (guard_inclusion_wf_ext _ _ _ _ inc target_empty Σ wfΣ).
  - intros Σ Σ' Γ t T _ hΣ ht.
    rewrite translate_environment_identity in hΣ. injection hΣ as <-.
    exists Γ, t, T. cbv zeta.
    rewrite !identity_fixpoint_translation.
    repeat split.
    + apply translate_context_identity, identity_fixpoint_translation.
    + exact ((@guard_inclusion_preservation cf gc_source gc_target inc target_empty Σ).1 Γ t T ht).
Qed.

Theorem guard_inclusion_relative_consistency pc cf gc_source gc_target
    (inc : GuardInclusion gc_source gc_target)
  (target_empty : forall Σ defs, @guard_obligations gc_target Σ defs = []) Σ :
  @wf_ext pc cf gc_source Σ -> consistency cf gc_target Σ -> consistency cf gc_source Σ.
Proof.
  intros wfΣ h.
  apply (relative_consistency (guard_inclusion_compilation pc cf gc_source gc_target inc target_empty) Σ wfΣ).
  intros Σ' e _. rewrite translate_environment_identity in e. now injection e as <-.
Qed.

Section LocalInclusion.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}
  (inc : GuardInclusion gc_source gc_target)
  (target_empty : forall Σ defs, @guard_obligations gc_target Σ defs = []) (Σ : global_env_ext).
Local Abbreviation inct := ((@guard_inclusion_preservation cf gc_source gc_target inc target_empty Σ).1).
Local Abbreviation identity := (identity_fixpoint_specification cf gc_target Σ target_empty).

Local Lemma include_judgment Γ j :
  lift_typing1 (@typing cf gc_source Σ) Γ j -> lift_typing1 (@typing cf gc_target Σ) Γ j.
Proof. intros h. eapply lift_typing_impl; [exact h|exact (inct Γ)]. Qed.

Local Lemma include_typed_fixpoint_block Γ defs :
  @typed_fixpoint_block cf gc_source Σ Γ defs -> @typed_fixpoint_block cf gc_target Σ Γ defs.
Proof.
  intros [wfg hguard ht hb hwf]. constructor; [| | | |exact hwf].
  - eapply All_local_env_impl; [exact wfg|].
    intros; now apply include_judgment.
  - exact (inc Fix _ _ _ hguard).
  - apply All_def_type_c_of. eapply All_impl; [exact (All_def_type_of_c ht)|].
    intros; now apply include_judgment.
  - apply All_def_body_c_of. eapply All_impl; [exact (All_def_body_of_c hb)|].
    intros; now apply include_judgment.
Qed.

Theorem guard_inclusion_fixpoint_specification :
  FixpointCompilationSpecification cf gc_source gc_target identity_tFix Σ Σ.
Proof.
  constructor.
  - intros Γ source_defs translated_defs index compiled amount depth _ _.
    apply identity_tFix_lift.
  - intros Γ source_defs translated_defs index compiled values values' depth _ _.
    apply identity_tFix_subst.
  - exact (compilation_fixpoint_instance _ _ _ identity).
  - intros Γ Γ' defs defs' hΓ hdefs hs block.
      exact (compilation_fixpoint_typing _ _ _ identity Γ Γ' defs defs'
        hΓ hdefs (include_typed_fixpoint_block _ _ hs) block).
  - intros Γ Γ' defs defs' block other i d out out' hΓ hl hr hs hs'.
      exact (compilation_fixpoint_congruence _ _ _ identity Γ Γ' defs defs' block other i d
        out out' hΓ hl hr (include_typed_fixpoint_block _ _ hs)
        (include_typed_fixpoint_block _ _ hs')).
  - exact (compilation_fixpoint_raising _ _ _ identity).
  - intros Γ Γ' defs defs' i args args' narg fn arg Targ T T' out d' values
        hΓ hdefs source block members hargs hi hout hvalues ht hunfold hcon harg htarg hrel hlen ht'.
      eapply (compilation_fixpoint_unfolding _ _ _ identity); try eassumption.
    + exact (include_typed_fixpoint_block _ _ source).
    + exact (inct _ _ _ ht).
    + exact (inct _ _ _ htarg).
    + destruct hrel as [s [hs hrel]]. exists s. exact (inct _ _ _ hs, hrel).
Qed.


End LocalInclusion.
