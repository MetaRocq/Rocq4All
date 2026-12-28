(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICContextInsertion PCUICGuard PCUICGuardObligations PCUICBodyWeakeningEnv PCUICTyping PCUICAstUtils PCUICFixObligation.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker.ElimGuard Require TemplateFixElimGuardCorrect.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory ModelNestedGlobal ModelLeanGuard ReplayDepth ReplayCases.
From MetaRocq.SetModel Require SetLogic ModelSets.
From MetaRocq.PCUIC Require Import PCUICNamelessDef PCUICUnivSubst PCUICCumulativitySpec PCUICRecursionSyntax.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuardCorrect.
From MetaRocq.PCUIC Require Import PCUICInstDef PCUICSigmaCalculus PCUICClosed PCUICInstConv PCUICRenameConv PCUICGuardSpecification PCUICEquality PCUICContextSubst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard
  PCUICGuardCorrectProofs PCUICFixShapeSkeleton PCUICFixShapeInst PCUICFixShapeAlpha
  PCUICFixShapeUnivSubst PCUICStructuralGuardCorrect.
From MetaRocq.PCUIC Require Import PCUICAnnotationSkeleton PCUICGuardCorrectSpec.

From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedStructural.
Import ClosedBlock.

Set Default Goal Selector "!".

From MetaRocq.SetModel Require LookupReplay.

Module RepresentativeReplayF (Z : IZFU) (C : ChoiceOp Z) (G : GlobalT Z C).
Include LookupReplay.LookupReplayF Z C G.
Import M.

(** A separate policy for closed recursive blocks. Use an empty source
    context, independently of the ambient typing context. Check closure of
    the emitted telescope as well as of each obligation under that telescope. *)
(** Check a representative before imposing universe closure. The canonical
    closed guard also normalizes the block and checks every stored sort. *)
Module Representative.
Definition closed_replayb Σ mf :=
  closedn 0 (tFix mf 0) &&
  lookup_replayb ReplayDepth.bound Σ [] mf &&
  forallb closed_obligation (replay_obligations (major_hint ReplayDepth.bound) Σ mf).

Definition closed_replay : GuardChecker :=
  {| guard := fun b Σ _ mf =>
       match b with Fix => closed_replayb Σ mf = true | CoFix => False end;
     guard_obligations := replay_obligations (major_hint ReplayDepth.bound);
     guard_depth := fun _ d => MetaRocq.PCUIC.PCUICGuardDepth.def_depth d |}.

Lemma closed_lookup (Σ Σ' : global_env_ext) mf :
  inductive_lookup_agree Σ.1 Σ'.1 ->
  closed_replayb Σ mf = true ->
  closed_replayb Σ' mf = true /\
  @guard_obligations closed_replay Σ' mf = @guard_obligations closed_replay Σ mf.
Proof.
  unfold closed_replayb. intros keep ok.
  apply andb_prop in ok as [ok obs]. apply andb_prop in ok as [cl accepted].
  destruct (lookup_replay_kept _ Σ Σ' _ _ keep accepted) as [gd same].
  split; [now rw cl gd same obs|exact same].
Qed.

Lemma closed_inst (Σ : global_env_ext) mf σ :
  closed_replayb Σ mf = true ->
  inst_mfix mf σ = mf /\
  @guard_obligations closed_replay Σ (inst_mfix mf σ) =
    map (inst_ob σ) (@guard_obligations closed_replay Σ mf).
Proof.
  unfold closed_replayb. intros ok.
  apply andb_prop in ok as [ok obs]. apply andb_prop in ok as [cl accepted].
  have e := inst_closed0 σ _ cl.
  change (tFix (inst_mfix mf σ) 0 = tFix mf 0) in e. injection e as e.
  split; [exact e|]. rw e. symmetry. cbn [guard_obligations closed_replay].
  induction (replay_obligations _ _ _) as [|o l ih]; [reflexivity|].
  cbn in obs. apply andb_prop in obs as [ho hl].
  cbn. now rw (closed_obligation_inst _ _ ho) (ih hl).
Qed.

Lemma closed_complete Σ kn md mf :
  closed_replayb (arities_env Σ kn md) mf = true ->
  closed_replayb Σ mf = true /\
  @guard_obligations closed_replay Σ mf =
  @guard_obligations closed_replay (arities_env Σ kn md) mf.
Proof.
  unfold closed_replayb. intros ok.
  apply andb_prop in ok as [ok obs]. apply andb_prop in ok as [cl accepted].
  destruct (lookup_arities_transfer _ _ _ _ _ _ accepted) as [gd same].
  split; [now rw cl gd same obs|exact same].
Qed.

End Representative.

End RepresentativeReplayF.
