(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICGuardSpecification PCUICSize PCUICCumulativitySpec PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICSigmaCalculus PCUICInduction PCUICNamelessDef PCUICFixObligation PCUICUnivSubst PCUICContextSubst.
From MetaRocq.PCUIC Require Import PCUICReflect PCUICContextInsertion PCUICAnnotationSkeleton.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateGuardReadback TemplateStaged TemplateGuardSpecification TemplateConversionFoundations TemplateDirectCheckEliminations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICLeanGuard TemplateStructuralGuard TemplateNestedStructuralGuard TemplateLeanGuard TemplateDirectListGuard PCUICStructuralGuard PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelGlobal ModelNestedGlobal ModelNestedAlignment.
From MetaRocq.SetModel Require Import ModelDependentAlignment ReplayObligations ReplayDepth ReplayCases.
Import ReplayDepth.

From MetaRocq.SetModel Require ModelReplayGuard.

Module ModelLeanGuardF (Import Z : IZFU) (Import C : ChoiceOp Z) (Import M : GlobalT Z C).
Include ModelReplayGuard.ModelReplayGuardF Z C M.
Import L.
Set Default Goal Selector "!".

(** The synchronized decision delegates to the Lean descent test. The
    choice of typing obligations is independent of the local context.
    Use ordinary structural obligations when structural checking succeeds,
    and also when there is no replay certificate for the annotations.
    The latter case still requires a genuine structural solution. *)
Definition lean_stage (Σ : global_env_ext) := GuardStage.stage Σ.1.(declarations).
Definition lean_evidence (Σ : global_env_ext) mf kn md u :=
  let ds := lean_stage Σ in
  let depth := ReplayDepth.bound mf in
  TemplateRecursiveWellformed.direct_wf_fixpoint ds (map template_erased_definition mf) &&
  @alignmentb (with_obs (fun _ _ => emitted mf md depth)) Σ [] mf
    (erased_hint ds depth mf) kn md u.

Definition lean_obligations (Σ : global_env_ext) mf :=
  let ordinary := FixShape.fix_obligation_list Σ.1 mf in
  if GuardDef.structural_guard Fix Σ.1 mf then ordinary else
  match replay_data Σ mf with
  | Some (kn,md,u) =>
    if lean_evidence Σ mf kn md u then emitted mf md (ReplayDepth.bound mf)
    else ordinary
  | None => ordinary
  end.

Definition pcuic_lean_guard := GuardStage.checker lean_template_guard lean_obligations.

Theorem pcuic_lean_correspondence {cf : checker_flags}
    {pc : PositivityCriterion} {pst : PositivityStable} :
  @TemplateGuardCorrespondence cf pcuic_lean_guard pc pst lean_template_guard.
Proof. exact (lean_guard_correspondence lean_obligations). Qed.

(** On the descent route the first disjunct of alignment is true at any
    context length. On the structural route the source guard is independent
    of that length, so the empty-context scan suffices. *)
Local Lemma lean_evidence_checked (Σ : global_env_ext) Γ mf kn md u :
  @fix_guard pcuic_lean_guard Σ Γ mf ->
  lean_evidence Σ mf kn md u = true ->
  exists source_ctx,
    @replay_check (with_obs (fun _ _ => emitted mf md (ReplayDepth.bound mf))) Σ
      source_ctx mf (erased_hint (lean_stage Σ) (ReplayDepth.bound mf) mf) kn md u = true.
Proof.
  intros accepted ev. unfold lean_evidence in ev. cbn zeta in ev.
  apply andb_prop in ev as [shape align].
  change (@template_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    (lean_stage Σ) false (trans_local Γ) (map template_erased_definition mf) = true) in accepted.
  unfold replay_check, template_recursive_guard.
  cbn [erased_hint hint_decls hint_defs]. rw shape.
  destruct (template_structural_fix_guard (lean_stage Σ)
    (LeanGuard.block (map template_erased_definition mf))) eqn:route.
  - exists []. apply andb_true_iff. split; [|exact align]. rw andb_true_r.
    cbn [template_guard lean_template_guard list_template_guard] in accepted |- *.
    unfold list_guard_route in accepted |- *. rw route in accepted. now rw route.
  - exists Γ. apply andb_true_iff. split; [now rw accepted|]. unfold alignmentb in align |- *.
    cbn [erased_hint hint_defs hint_decls] in align |- *.
    rw route in align. rw route. exact align.
Qed.

Definition lean_semantic_guard_sound_with_induction {cf : checker_flags} {pc : PositivityCriterion} (spines : bool) :
    semantic_guard_sound_with_induction cf pcuic_lean_guard pc spines.
Proof.
  constructor.
  - intros Σ g _ env _ Γ mf hp.
    have ordinary : lean_obligations Σ mf = FixShape.fix_obligation_list Σ.1 mf ->
        structural_prems (gc:=pcuic_lean_guard) Σ g Γ mf.
    { intros eq. destruct hp as (ctx & gd & ty & bd & wff & obs).
      refine (ctx, (gd, (ty, (bd, (wff, _))))).
      cbn [guard_obligations pcuic_lean_guard GuardStage.checker] in obs.
      rw eq in obs. exact obs. }
    have solve : structural_prems (gc:=pcuic_lean_guard) Σ g Γ mf ->
        Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
          exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
    { intros prem. apply (structural_solution_of_environment (gc:=pcuic_lean_guard) Σ g env Γ mf (fun d => le_n _) prem).
      intros obs bf. destruct (fix_prems_obligations_real _ _ _ _ prem) as [obs' ho].
      exact (kernel_fix_checks_ok Σ.1 mf obs' _ _ _ ho (bf_map _ _ _ bf)
        (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf)). }
    destruct (GuardDef.structural_guard Fix Σ.1 mf) eqn:direct.
    + apply solve, ordinary. unfold lean_obligations. now rw direct.
    + destruct (replay_data Σ mf) as [[[kn md] u]|] eqn:hd.
      2: { apply solve, ordinary. unfold lean_obligations. now rw direct hd. }
      destruct (lean_evidence Σ mf kn md u) eqn:ev.
      2: { apply solve, ordinary. unfold lean_obligations. now rw direct hd ev. }
      destruct (lean_evidence_checked Σ Γ mf kn md u hp.2.1 ev) as [ctx checked].
      have same : emitted mf md (ReplayDepth.bound mf) = lean_obligations Σ mf.
      { unfold lean_obligations. now rw direct hd ev. }
      refine (nested_fix_ok _ _ _ _ (fun d => (le_n _ : PCUICGuardDepth.def_depth d <= @guard_depth pcuic_lean_guard Σ d)) hp _).
      exact (@checked_replay_nested cf _ (with_obs (fun _ _ => emitted mf md (ReplayDepth.bound mf)))
        Σ g env Γ mf (pcuic_lean_guard; (mf; (hp,same))) ctx _ kn md u hd checked
        (replay_finite _ _ _ _ _ hp.2.2.2.2.1 hd)).
  - intros Σ g _ Γ mf [_ [impossible _]]. discriminate.
Defined.

Definition lean_semantic_guard_sound {cf : checker_flags} {pc : PositivityCriterion} :
    semantic_guard_sound cf pcuic_lean_guard pc :=
  lean_semantic_guard_sound_with_induction true.

End ModelLeanGuardF.

Module ModelLeanGuard (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGlobal.ModelGlobal Z C.
Include ModelLeanGuardF Z C.
End ModelLeanGuard.
