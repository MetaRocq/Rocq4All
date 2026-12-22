(* Distributed under the terms of the MIT license. *)
(** Closed recursors in the original Template syntax. A list eliminator
    and its callback may both have parameters and dependent motives.
    The original guard has priority, including on open blocks. *)
From Stdlib Require Import ssreflect List Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICTyping.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateConversionFoundations TemplateRecursiveWellformed.
From MetaRocq.SafeChecker.GuardChecker Require Import
  TemplateStructuralGuard TemplateNestedStructuralGuard TemplateDirectListGuard
  TemplateDirectListGuardSoundness TemplateThunkSoundness PCUICLeanGuard
  PCUICNestedStructural PCUICNestedStructuralCorrect PCUICNestedMatches PCUICNestedMatchesCorrect
  PCUICListMethod PCUICListMethodCorrect.
Import TemplateConversionContexts ListNotations.
Set Default Goal Selector "!".

Module StructuralCallbacks.
Module Base := MethodStructural.
Module T := Ast.
Module S := DirectListSoundness.
Import GuardStage.

(** The scan starts with no ambient variables. Preserve the actual rule
    applications, including the argument paths and the fixed telescope. *)
Definition extra ds (defs : TemplateBasicAst.mfixpoint T.term) :=
  T.closedn 0 (T.tFix defs 0) && template_fix_relevance_uniform defs &&
  DirectList.guard 0 ds defs.

Definition template : TemplateGuardChecker :=
  {| template_guard := fun u decl retro ds co Γ defs =>
      if co then false else
      @template_guard Base.template u decl retro ds false Γ defs || extra ds defs |}.

Lemma lookup_kept ds ds' : agree ds ds' ->
  forall kn m, template_guard_lookup ds kn = Some m ->
    NestedStructural.usable m = true -> template_guard_lookup ds' kn = Some m.
Proof.
  intros same k m found ok. apply usable_spec in ok as [b [member _]].
  specialize (same k). unfold template_guard_lookup in *.
  destruct (staged_completed_lookup ds k) as [[|a]|]; try discriminate.
  injection found as <-. cbn [template_guard_inductive ind_bodies] in member.
  unfold observable in same. destruct (T.Env.ind_bodies a); [inversion member|].
  destruct (staged_completed_lookup ds' k) as [[|a']|]; try discriminate.
  destruct (T.Env.ind_bodies a'); [discriminate|]. now injection same as ->.
Qed.

Lemma base_kept u decl retro ds ds' Γ defs : agree ds ds' ->
  @template_guard Base.template u decl retro ds false Γ defs = true ->
  @template_guard Base.template u decl retro ds' false Γ defs = true.
Proof.
  intros same. have keep := lookup_kept _ _ same.
  cbn [Base.template OpenStructural.template NestedStructural.template template_guard].
  intros ok. apply orb_true_iff in ok as [old|new]; apply orb_true_iff.
  2: { right. eapply ListMethod.keep_test; eassumption. }
  left. apply orb_true_iff in old as [prev|chain]; apply orb_true_iff.
  - left. destruct (template_structural_fix_guard ds defs) eqn:structural.
    + now rw (LeanStage.structural_kept _ _ _ same structural).
    + destruct (template_structural_fix_guard ds' defs); [reflexivity|].
      eapply nested_transfer; eassumption.
  - right. destruct (NestedMatches.check _ _) eqn:checked; [|discriminate].
    now rw (OpenStructural.keep_check _ _ _ _ keep checked).
Qed.

Lemma stage_stable : respects_stage template.
Proof.
  intros u decl retro ds ds' co Γ defs same. destruct co; [reflexivity|].
  cbn [template template_guard]. unfold extra. rw (LeanStage.descent _ _ same).
  f_equal. apply eq_true_iff_eq. split; apply base_kept; [exact same|intro k; symmetry; apply same].
Qed.

(** The decision translates independently of the function generating
    annotated typing obligations. No empty obligation list is assumed. *)
Definition checker obs := GuardStage.checker template obs.

Lemma coincidence {cf : checker_flags} obs {pc : PositivityCriterion} {pst : PositivityStable} :
  @TemplateGuardCoincide cf (checker obs) pc pst template.
Proof. exact (GuardStage.coincidence _ obs stage_stable). Qed.

Lemma correspondence {cf : checker_flags} obs {pc : PositivityCriterion} {pst : PositivityStable} :
  @TemplateGuardCorrespondence cf (checker obs) pc pst template.
Proof. exact (@template_guard_correspondence_of_coincidence cf _ pc pst _ (coincidence obs)). Qed.

(** Descent refers to the original block, including all applications of
    the recursor rules. It does not depend on a beta-contracted view. *)
Record descent ds defs : Prop := {
  closed : T.closedn 0 (T.tFix defs 0) = true;
  uniform : template_fix_relevance_uniform defs = true;
  scanned : DirectList.guard 0 ds defs = true;
  paths : forall result, S.certified result 0 ds defs;
  decreasing : forall result child major,
    S.block_call result defs child major -> S.smaller result child major;
  terminates : well_founded (S.block_call ThunkSoundness.force defs)
}.

Theorem extra_spec ds defs : extra ds defs = true <-> descent ds defs.
Proof.
  unfold extra. split.
  - intros [[cl u]%andb_true_iff h]%andb_true_iff.
    constructor; try assumption.
    + intro result. exact (S.guard_sound _ _ _ _ h).
    + intro result. exact (S.guard_decreases _ _ _ _ h).
    + exact (ThunkSoundness.guard_force_wf _ _ _ h).
  - intros [cl u h _ _ _]. now rw cl u h.
Qed.

Theorem recursive_spec u decl retro ds co Γ defs :
  @template_recursive_guard template u decl retro ds co Γ defs = true <->
  co = false /\ direct_wf_fixpoint ds defs = true /\
  (@template_guard Base.template u decl retro ds false Γ defs = true \/ descent ds defs).
Proof.
  destruct co; cbn [template_recursive_guard template_guard template].
  - split; [discriminate|intros [bad _]; discriminate].
  - rw andb_true_iff orb_true_iff extra_spec. tauto.
Qed.

Theorem fix_spec obs Σ Γ mf :
  @fix_guard (checker obs) Σ Γ mf <->
  let ds := stage Σ.1.(declarations) in
  let defs := map template_erased_definition mf in
  @template_guard Base.template Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false
    (trans_local Γ) defs = true \/ descent ds defs.
Proof.
  unfold fix_guard, checker, GuardStage.checker, decision. cbn [guard template template_guard].
  now rw orb_true_iff extra_spec.
Qed.
End StructuralCallbacks.
