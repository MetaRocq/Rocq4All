(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICContextInsertion PCUICLiftSubst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICFixObligation PCUICPositivityDefault PCUICReflect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard
  PCUICStructuralGuardTests PCUICFixShape PCUICGuardCorrectProofs
  TemplateStructuralGuard TemplateLeanGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateConversionFoundations TemplateDirectCheckEliminations.
From MetaRocq.SetModel Require Import ReplayWitness ReplayObligations ReplayCases ReplaySelection LeanReplayDirect ModelLeanGuard SetTheory.
Import TemplateConversionContexts TemplateStaged.
Set Default Goal Selector "!".
Local Existing Instance sprop_checker_flags.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectCheckApplication
  TemplateBidirectional TemplateDirectReconstruction TemplateDirectConversionModel
  TemplateConversion TemplateConversionTwoContexts TemplateConversionEnvironmentModel.
From MetaRocq.SetModel Require Import LeanGuardBoundary.
From Partial Require Import Util Partial.
Import LeanGuardBoundary.
From MetaRocq.SetModel Require Import LeanGuardReconstruction.

(** Two definitions with different numbers of fixed arguments. The second
    matches its major argument, then inspects an earlier argument. *)
Module NonrecursiveBranches.
Definition matchU n t :=
  tCase info pred (tRel n) [mk_branch [] t; mk_branch [] u].
Definition leaf := matchU 1 u.
Definition result_ty := result (tRel 0).
Definition arrow A := tProd g_name g_sort g_sort U A.
Definition lam A t := tLambda g_name g_sort g_sort U A t.
Definition short : def sort term :=
  {| dname := g_name; dtype := arrow result_ty; dsort := g_sort; rarg := 0;
     dbody := lam result_ty (matchU 0 u) |}.
Definition long : def sort term :=
  {| dname := g_name; dtype := arrow (arrow result_ty); dsort := g_sort; rarg := 1;
     dbody := lam (arrow result_ty) (lam result_ty (matchU 0 leaf)) |}.
Definition pair := [short;long].
Definition raw := map template_erased_definition pair.
Example decisions :
  accepts pair = true /\ R.cast_free_block raw /\
  GuardDef.structural_guard Fix env pair = false /\ wf_fixpoint_gen (lookup_env env) pair = true.
Proof. vm_compute. repeat split. Qed.

Section Typed.
Context {gc : GuardChecker}.
Local Abbreviation base := (fix_context pair).
Local Abbreviation one := (base ,, arg).
Local Abbreviation two := (one ,, arg).
Local Ltac checked w := apply (ReplayObligations.check_sound Σ 8); [exact w|vm_compute; reflexivity].
Local Ltac bindU w := apply ReplayObligations.checked_binder; [reflexivity|checked w].

Lemma typed_case Γ n t (w : wf_local Σ Γ)
    (scrut : Σ ⨾ Γ ⊢ tRel n : U)
    (sorted : Σ ⨾ Γ ⊢ result (tRel n) : tSort g_sort)
    (arm : Σ ⨾ Γ ⊢ t : U) :
  Σ ⨾ Γ ⊢ matchU n t : result (tRel n).
Proof.
  have ext : wf_local Σ (Γ ,, arg).
  { constructor; [exact w|]. apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity]. }
  have ctx : case_predicate_context ind md unit_body pred = [arg]
    by (apply eqb_eq; vm_compute; reflexivity).
  have eq : case_type (case_predicate_context ind md unit_body pred) pred [] (tRel n) = result (tRel n).
  { rw ctx. reflexivity. }
  rw -eq.
  - apply (type_Case Σ Γ info pred (tRel n) [mk_branch [] (t); mk_branch [] u] [] g_sort md unit_body).
    + split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
    + rw ctx. apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
    + exact scrut.
    + constructor; try reflexivity.
      * split; [reflexivity|constructor; [reflexivity|constructor]].
      * rw ctx. exact (wf_local_c_of_wf_local ext).
      * vm_compute. repeat constructor.
      * constructor.
    + constructor; [repeat constructor|].
      constructor; [|constructor; [|constructor]].
      * split; [constructor|]. cbn zeta.
        match goal with |- context [case_branch_type ?i ?m ?d ?p ?b ?mot ?k ?cd] =>
          have e : case_branch_type i m d p b mot k cd = ([],result u)
            by (apply eqb_eq;vm_compute; reflexivity) end.
        rw e. split; [exact (wf_local_c_of_wf_local w)|]. split.
        -- apply (type_Conv _ _ _ U _ g_sort); [exact arm| |].
           ++ apply (ReplayObligations.check_sound Σ 6); [exact w|vm_compute; reflexivity].
           ++ apply conv_Sym. refine (ReplayObligations.beta_result_sound Σ _ (result u) U g_sort w _).2.
              vm_compute. reflexivity.
        -- apply (ReplayObligations.check_sound Σ 6); [exact w|vm_compute; reflexivity].
      * split; [constructor|]. cbn zeta.
        match goal with |- context [case_branch_type ?i ?m ?d ?p ?b ?mot ?k ?cd] =>
          have e : case_branch_type i m d p b mot k cd = ([],result (tConstruct ind 1 g_inst []))
            by (apply eqb_eq;vm_compute; reflexivity) end.
        rw e. split; [exact (wf_local_c_of_wf_local w)|]. split.
        -- apply ReplayObligations.beta_target_sound; [exact w|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ 6); [exact w|vm_compute; reflexivity].
    + rw eq. exact sorted.
Qed.

Lemma types_pair : All (on_def_type (lift_typing1 (typing Σ)) []) pair.
Proof.
  have empty : wf_local Σ [] by constructor.
  apply All_def_type_of_c.
  econstructor 2 with (s:=g_sort); [repeat constructor|checked empty|].
  econstructor 2 with (s:=g_sort); [repeat constructor|checked empty|constructor].
Qed.

Lemma base_wf : wf_local Σ base.
Proof.
  have empty : wf_local Σ [] by constructor.
  have w : wf_local Σ [vass g_name g_sort short.(dtype)].
  { constructor; [constructor|bindU empty]. }
  change (wf_local Σ [vass g_name g_sort long.(dtype);vass g_name g_sort short.(dtype)]).
  constructor; [exact w|bindU w].
Qed.

Lemma leaf_U : Σ ⨾ two ⊢ leaf : U.
Proof.
  have w := extend _ (extend _ base_wf).
  apply (type_Conv _ _ _ (result (tRel 1)) _ g_sort).
  - apply typed_case; [exact w|checked w|checked w|checked w].
  - checked w.
  - refine (ReplayObligations.beta_result_sound Σ _ (result (tRel 1)) U g_sort w _).2.
    vm_compute. reflexivity.
Qed.

Lemma typed_short : Σ ⨾ base ⊢ short.(dbody) : short.(dtype).
Proof.
  have w := extend _ base_wf.
  apply type_Lambda; [bindU base_wf|checked w|].
  apply typed_case; [exact w|checked w|checked w|checked w].
Qed.

Lemma typed_long : Σ ⨾ base ⊢ long.(dbody) : long.(dtype).
Proof.
  have w := extend _ base_wf.
  have v := extend _ w.
  apply type_Lambda; [bindU base_wf|checked w|].
  apply type_Lambda; [bindU w|checked v|].
  apply typed_case; [exact v|checked v|checked v|exact leaf_U].
Qed.

Lemma bodies_pair : All (on_def_body (lift_typing1 (typing Σ)) base []) pair.
Proof.
  apply All_def_body_of_c.
  econstructor 2 with (s:=g_sort); [repeat constructor|exact typed_short|checked base_wf|].
  econstructor 2 with (s:=g_sort); [repeat constructor|exact typed_long|checked base_wf|constructor].
Qed.
Section Trace.
Context {backend : template_split_backend decls (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (valid : valid_instance md.(ind_universes) g_inst = true).
Local Abbreviation derives := (R.annotation_derivation (Σ := Σ) (declarations := decls)
  valid_sort valid_instance guard).
Local Ltac sort_bit w := apply sort_U; [exact valid|exact w].

Lemma trace_var Γ n (w : wf_local Σ Γ)
    (ty : Σ ⨾ Γ ⊢ tRel n : U)
    (run : template_direct_infer_terms decls (template_universes Σ) valid_sort valid_instance
      guard (Ast.tRel n) (trans_local Γ) ↦ Some (trans U)) :
  derives (ej_check Γ (Ast.tRel n) (tRel n) U).
Proof.
  eapply (R.checking _ _ _ _ _ _ U); [|left; reflexivity|exact ty].
  apply R.atom; try reflexivity; assumption.
Qed.

Lemma trace_result Γ (w : wf_local Σ Γ) :
  derives (ej_sort (Γ ,, arg) (trans result_ty) result_ty g_sort).
Proof.
  have v := extend _ w.
  eapply R.sorting; [|checked v].
  eapply (R.application _ _ _ _ (Ast.tLambda g_name (trans U) (trans U)) (Ast.tRel 0)).
  - apply R.abstraction; [sort_bit v|]. apply infer_U; [exact valid|exact (extend _ v)].
  - apply trace_var; [exact v|checked v|apply hasdef_ret].
  - apply hasdef_ret.
Qed.

Lemma trace_arrow Γ (w : wf_local Σ Γ) :
  derives (ej_sort Γ (trans (arrow result_ty)) (arrow result_ty) g_sort).
Proof.
  eapply R.sorting; [apply R.product; [sort_bit w|exact (trace_result _ w)]|checked w].
Qed.

Lemma trace_u Γ (w : wf_local Σ Γ) :
  derives (ej_check Γ (trans u) u (result u)).
Proof.
  eapply R.checking; [apply infer_u; [exact valid|exact w]|left; reflexivity|].
  apply ReplayObligations.beta_target_sound; [exact w|vm_compute; reflexivity].
Qed.

Lemma trace_case Γ n t (w : wf_local Σ Γ)
    (scrut : derives (ej_check Γ (Ast.tRel n) (tRel n) U))
    (arm : derives (ej_check Γ (trans t) t (result u))) :
  derives (ej_infer Γ (trans (matchU n t)) (matchU n t) (result (tRel n))).
Proof.
  have eq : case_predicate_context info.(ci_ind) md unit_body pred = [arg]
      by (apply eqb_eq; vm_compute; reflexivity).
  have e : case_type (case_predicate_context info.(ci_ind) md unit_body pred) pred [] (tRel n) =
    result (tRel n) by (rw eq; reflexivity).
  rw -e.
  eapply (R.elimination _ _ _ Γ info (template_erased_predicate pred) (Ast.tRel n) _ pred (tRel n) [mk_branch [] t; mk_branch [] u] md unit_body).
  - split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
  - rw eq. apply sort_U; [exact valid|exact (extend _ w)].
  - exact scrut.
  - apply R.branches_cons; [reflexivity| |].
    + cbn zeta.
      match goal with |- context [case_branch_type ?i ?m ?d ?p ?b ?mot ?k ?cd] =>
        have ty : case_branch_type i m d p b mot k cd = ([],result u)
          by (apply eqb_eq; vm_compute; reflexivity) end.
      rw ty. exact arm.
    + apply R.branches_cons; [reflexivity| |apply R.branches_nil].
      cbn zeta.
      match goal with |- context [case_branch_type ?i ?m ?d ?p ?b ?mot ?k ?cd] =>
        have ty : case_branch_type i m d p b mot k cd = ([],result (tConstruct ind 1 g_inst []))
          by (apply eqb_eq; vm_compute; reflexivity) end.
      rw ty. eapply R.checking; [apply infer_u; [exact valid|exact w]|left; reflexivity|].
      apply ReplayObligations.beta_target_sound; [exact w|vm_compute; reflexivity].
Qed.

Lemma trace_leaf : derives (ej_check two (trans leaf) leaf (result u)).
Proof.
  have w := extend _ (extend _ base_wf).
  eapply R.checking; [|left; reflexivity|].
  - apply trace_case; [exact w| |exact (trace_u _ w)].
    apply trace_var; [exact w|checked w|apply hasdef_ret].
  - apply (type_Conv _ _ _ U _ g_sort); [exact leaf_U|checked w|].
    apply conv_Sym. refine (ReplayObligations.beta_result_sound Σ _ (result u) U g_sort w _).2.
    vm_compute. reflexivity.
Qed.

Lemma trace_pair : derives (ej_mfix [] base raw pair).
Proof.
  have empty : wf_local Σ [] by constructor.
  have w := extend _ base_wf.
  have v := extend _ w.
  apply R.block_cons; [reflexivity|reflexivity|exact (trace_arrow _ empty)| |].
  - eapply R.checking; [|left; reflexivity|exact typed_short].
    apply R.abstraction; [sort_bit base_wf|].
    apply trace_case; [exact w| |exact (trace_u _ w)].
    apply trace_var; [exact w|checked w|apply hasdef_ret].
  - apply R.block_cons; [reflexivity|reflexivity| | |apply R.block_nil].
    + eapply R.sorting; [apply R.product; [sort_bit empty|exact (trace_arrow _ (extend _ empty))]|checked empty].
    + eapply R.checking; [|left; reflexivity|exact typed_long].
      apply R.abstraction; [sort_bit base_wf|].
      apply R.abstraction; [sort_bit w|].
      apply trace_case; [exact v| |exact trace_leaf].
      apply trace_var; [exact v|checked v|apply hasdef_ret].
Qed.
End Trace.
End Typed.
Module Replay (Z : IZFU) (C : ChoiceOp Z).
Module Direct := LeanReplayDirect.LeanReplayDirect Z C.
Module Select := Direct.Select.
Module M := Direct.R.
Local Instance gc : GuardChecker := M.replay_guard (M.bounded_stages M.completed_stage).
(** Both bodies are independent. In particular the inner match on
    parameter 1 has no mark, and does not need one. *)
Example nonrecursive_pair :
  avoids_binders #|pair| 1 (matchU 0 u) = true /\
  avoids_binders #|pair| 2 (matchU 0 leaf) = true /\
  avoids_binders #|pair| 2 leaf = true /\
  avoids_binders #|pair| 2 (hidden 1) = false /\
  fix_guard Σ [] pair.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The erased branches agree. Only one annotated branch can be moved
    out of the fix context. A reference to an outer variable also moves
    past both removed definitions. *)
Example binder_removal_scope :
  trans (branch_at U) = trans (branch_at (hidden 1)) /\
  avoids_binders #|bad| 1 (branch_at U) = true /\
  avoids_binders #|bad| 1 (branch_at (hidden 1)) = false /\
  avoids_binders #|pair| 2 (matchU 4 u) = true /\
  remove_binders #|pair| 2 (matchU 4 u) = matchU 2 u.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example whole_obligations :
  map ob_lambda (guard_obligations Σ pair) = map dbody pair /\
  map ob_pi (guard_obligations Σ pair) = map dtype pair.
Proof. split; apply eqb_eq; vm_compute; reflexivity. Qed.

Example resolved : ReplayCases.remaining Σ [] pair (guard_obligations Σ pair) = [].
Proof. vm_compute. reflexivity. Qed.

(** The ordinary bounded replay proves the guard and all obligations,
    with no choice of depth. *)
Theorem pair_guard :
  fix_guard Σ [] pair /\ wf_fixpoint Σ pair /\
  ∥ All (on_obligation (typing Σ) []) (guard_obligations Σ pair) ∥.
Proof.
  split; [exact (proj2 (proj2 (proj2 (proj2 nonrecursive_pair))))|].
  split; [exact (proj2 (proj2 (proj2 decisions)))|].
  apply sq. apply (ReplayCases.complete Σ [] pair _ localenv_nil bodies_pair).
  rw resolved. constructor.
Qed.

Theorem bounded_pair i d (sel : nth_error pair i = Some d) :
  Σ ⨾ [] ⊢ tFix pair i : d.(dtype).
Proof.
  apply (M.staged_replay_fix_cases M.completed_stage Σ ds [] pair i d).
  - reflexivity.
  - exact (proj1 decisions).
  - vm_compute. reflexivity.
  - exact (proj1 (proj2 pair_guard)).
  - exact resolved.
  - constructor.
  - exact sel.
  - exact (All_def_type_c_of types_pair).
  - exact (All_def_body_c_of bodies_pair).
Qed.

Example bounded_both :
  (Σ ⨾ [] ⊢ tFix pair 0 : short.(dtype)) × (Σ ⨾ [] ⊢ tFix pair 1 : long.(dtype)).
Proof. exact (bounded_pair 0 short eq_refl, bounded_pair 1 long eq_refl). Qed.

(** Keep the same guard throughout the proof, with a choice of depth
    computed from the annotated block. Depth zero is a witness that the
    search can finish, not a required depth for the selected replay. *)
Local Instance chosen : GuardChecker := M.replay_guard (Select.selected M.completed_stage).

Theorem typed_pair i d (sel : nth_error pair i = Some d) :
  Σ ⨾ [] ⊢ tFix pair i : d.(dtype).
Proof.
  apply (Select.selected_fix M.completed_stage Σ pair i d 0).
  - reflexivity.
  - apply Nat.le_0_l.
  - vm_compute. reflexivity.
  - exact (proj2 (proj2 (proj2 decisions))).
  - exact sel.
  - exact (All_def_type_c_of types_pair).
  - exact (All_def_body_c_of bodies_pair).
Qed.

Example typed_both :
  (Σ ⨾ [] ⊢ tFix pair 0 : short.(dtype)) × (Σ ⨾ [] ⊢ tFix pair 1 : long.(dtype)).
Proof. exact (typed_pair 0 short eq_refl, typed_pair 1 long eq_refl). Qed.
End Replay.
End NonrecursiveBranches.
