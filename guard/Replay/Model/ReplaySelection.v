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

From MetaRocq.SetModel Require ReplayFallback.

(** Splitting a case loses information when its scrutinee is a parameter
    other than the major argument. A shorter replay can instead type the
    whole case as a leaf. Select a depth for each closed block. The same
    hint function is used for every typing judgment, including nested
    definitions, and the executable Template guard is unchanged. *)
Module ReplaySelectionF (Z : IZFU) (C : ChoiceOp Z) (G : GlobalT Z C).
Include ReplayFallback.ReplayFallbackF Z C G.
Import M.

Lemma hints_local (a b : hints) Σ Γ mf (same : a Σ mf = b Σ mf) :
  replay_guardb a Σ Γ mf = replay_guardb b Σ Γ mf /\
  replay_obligations a Σ mf = replay_obligations b Σ mf.
Proof.
  have obs : replay_obligations a Σ mf = replay_obligations b Σ mf.
  { unfold replay_obligations. now rw same. }
  split; [|exact obs]. unfold replay_guardb. rw same.
  destruct (b Σ mf); [|reflexivity].
  destruct (replay_data Σ mf) as [[[kn md] u]|]; [|reflexivity].
  unfold replay_check, alignmentb. cbn zeta. f_equal. f_equal.
  apply block_congruent; first [exact obs | intros; reflexivity].
Qed.

(** Try the usual bound first. Smaller depths stop before one or more
    case splits. Always check the obligations generated at that depth. *)
Fixpoint search (test : nat -> bool) (n : nat) : option nat :=
  if test n then Some n else
  match n with 0 => None | S k => search test k end.

Lemma search_spec test n :
  match search test n with
  | Some k => k <= n /\ test k = true
  | None => forall k, k <= n -> test k = false
  end.
Proof.
  induction n as [|n ih]; cbn [search].
  - destruct (test 0) eqn:t; [now split|]. intros k le. replace k with 0 by lia. exact t.
  - destruct (test (S n)) eqn:t; [now split|].
    destruct (search test n) as [k|].
    + split; [lia|exact (proj2 ih)].
    + intros k le. destruct (Nat.eq_dec k (S n)) as [->|ne]; [exact t|apply ih; lia].
Qed.

Section Selection.
Context {cf : checker_flags}
  (stage : global_env_ext -> option template_staged_declarations).

Definition resolved (find : hints) Σ mf :=
  replay_guardb find Σ [] mf &&
  match ReplayCases.remaining Σ [] mf (replay_obligations find Σ mf) with
  | [] => true | _ => false end.

Definition candidate Σ mf n := resolved (from_stages n stage) Σ mf.

Definition depth Σ mf :=
  let bound := ReplayDepth.bound mf in
  if closedn 0 (tFix mf 0) then
    match search (candidate Σ mf) bound with
    | Some n => n | None => bound end
  else bound.

Definition selected : hints :=
  fun Σ mf => from_stages (depth Σ mf) stage Σ mf.

Lemma depth_bound Σ mf : depth Σ mf <= ReplayDepth.bound mf.
Proof.
  unfold depth. cbn zeta. destruct (closedn _ _); [|apply Nat.le_refl].
  have h := search_spec (candidate Σ mf) (ReplayDepth.bound mf).
  destruct (search _ _); [exact (proj1 h)|apply Nat.le_refl].
Qed.

Theorem resolved_iff Σ mf (closed : closedn 0 (tFix mf 0) = true) :
  resolved selected Σ mf = true <->
  exists n, n <= ReplayDepth.bound mf /\ candidate Σ mf n = true.
Proof.
  have [guard obs] := hints_local selected (from_stages (depth Σ mf) stage) Σ [] mf eq_refl.
  unfold resolved at 1. rw guard obs.
  change (candidate Σ mf (depth Σ mf) = true <-> exists n, n <= ReplayDepth.bound mf /\ candidate Σ mf n = true).
  split; [intro h; exists (depth Σ mf); exact (conj (depth_bound _ _) h)|].
  intros [n [le ok]]. unfold depth. rw closed.
  have h := search_spec (candidate Σ mf) (ReplayDepth.bound mf).
  destruct (search _ _); [exact (proj2 h)|].
  specialize (h n le). congruence.
Qed.

Local Instance selected_guard : GuardChecker := replay_guard selected.

(** One guard for the entire environment. No typing premise below needs
    to change its guard to the one used for the successful test. *)
Theorem selected_fix Σ mf i d n :
  closedn 0 (tFix mf 0) = true ->
  n <= ReplayDepth.bound mf -> candidate Σ mf n = true ->
  wf_fixpoint Σ mf -> nth_error mf i = Some d ->
  All_def_type_c (typing Σ) [] mf ->
  All_def_body_c (typing Σ) (fix_context mf) [] mf ->
  All (fun ob => Σ ⨾ [] ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf) ->
  Σ ⨾ [] ⊢ tFix mf i : d.(dtype).
Proof.
  intros closed le done shape sel ty bd dom.
  have h := proj2 (resolved_iff Σ mf closed) (ex_intro _ n (conj le done)).
  unfold resolved in h. apply andb_true_iff in h as [guard obs].
  have gd : @fix_guard selected_guard Σ [] mf := guard.
  refine (type_Fix Σ [] mf i d localenv_nil gd sel ty bd shape _ dom).
  apply (ReplayCases.complete Σ [] mf _ localenv_nil (All_def_body_of_c bd)).
  change (All (on_obligation (typing Σ) []) (ReplayCases.remaining Σ [] mf (replay_obligations selected Σ mf))).
  destruct (ReplayCases.remaining _ _ _ _); [constructor|discriminate].
Qed.
End Selection.
End ReplaySelectionF.
