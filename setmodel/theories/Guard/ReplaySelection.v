(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICContextInsertion PCUICGuard PCUICTyping PCUICAstUtils PCUICFixObligation.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateStaged.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory ModelNestedGlobal ModelLeanGuard ReplayDepth ReplayCases.
Set Default Goal Selector "!".

(** Splitting a case loses information when its scrutinee is a parameter
    other than the major argument. A shorter replay can instead type the
    whole case as a leaf. Select a depth for each closed block. The same
    hint function is used for every typing judgment, including nested
    definitions, and the executable Template guard is unchanged. *)
Module ReplaySelectionF (Z : IZFU) (C : ChoiceOp Z) (G : GlobalT Z C).
Module M := ModelLeanGuardF Z C G.
Import M.

(** A candidate can be tested using a constant depth. Choosing a different
    depth elsewhere cannot change the guard at this block. *)
Section Locality.
Context (Σ : global_env_ext) (mf : mfixpoint)
  (g g' : GuardChecker)
  (same : @guard_obligations g Σ mf = @guard_obligations g' Σ mf).

Local Lemma spine_local Δ xs tel :
  @spineb g Σ mf Δ xs tel = @spineb g' Σ mf Δ xs tel.
Proof.
  induction xs as [|x xs ih] in tel |- *; destruct tel as [|d tel]; try reflexivity.
  cbn [spineb]. destruct d.(decl_body); [reflexivity|].
  unfold argumentb, entryb. now rw same ih.
Qed.

Context (ds : template_staged_declarations) (defs : B.mfixpoint Ast.term)
  (kn : kername) (md : mutual_inductive_body) (u : Instance.t)
  (m target : nat -> nat) (indices : nat -> list term) (data : bool).

Local Lemma atom_local r ctx Δ src t A :
  @atom g Σ mf defs m target indices data r ctx Δ src t A =
  @atom g' Σ mf defs m target indices data r ctx Δ src t A.
Proof.
  unfold atom, leafb, entryb. rw same. destruct src; try reflexivity.
  match goal with |- context [match ?f with Ast.tRel _ => _ | _ => _ end] =>
    destruct f; try reflexivity end.
  unfold verify_call. destruct (nth_error _ _); [|reflexivity].
  destruct (FixShape.strip_prods _ _) as [[? ?]|]; [now rw spine_local|reflexivity].
Qed.

Local Lemma basic_local (f f' : visitor)
    (ih : forall r ctx Δ src t A, f r ctx Δ src t A = f' r ctx Δ src t A)
    r ctx Δ src t A :
  @basic_step g Σ mf defs m target indices data f r ctx Δ src t A =
  @basic_step g' Σ mf defs m target indices data f' r ctx Δ src t A.
Proof.
  unfold basic_step. destruct (beta_step _ _ _ _); [apply ih|].
  rw atom_local. f_equal.
  - f_equal. unfold visit_method. destruct src; try reflexivity.
    match goal with |- context [match ?fn with Ast.tRel _ => _ | _ => _ end] =>
      destruct fn; try reflexivity end.
    destruct t; try reflexivity. destruct (nth_error _ _); [|reflexivity].
    unfold entryb. now rw same !ih.
  - unfold visit_callback. destruct src; try reflexivity. destruct t; try reflexivity.
    unfold entryb. now rw same ih.
Qed.

Local Lemma replay_local n r ctx Δ src t A :
  @replay g Σ mf ds defs kn md u m target indices data n r ctx Δ src t A =
  @replay g' Σ mf ds defs kn md u m target indices data n r ctx Δ src t A.
Proof.
  induction n as [|n ih] in r, ctx, Δ, src, t, A |- *; [apply atom_local|].
  cbn [replay]. destruct (avoids_binders #|mf| _ _); [unfold leafb, entryb; now rw same|].
  destruct src; try exact (basic_local _ _ ih _ _ _ _ _ _).
  destruct t; try exact (basic_local _ _ ih _ _ _ _ _ _).
  match goal with |- context [tCase _ _ ?c _] => destruct c end;
    try exact (basic_local _ _ ih _ _ _ _ _ _).
  apply (case_agree _ _ _ _ _ _ m target indices).
  intros. red. intros. apply ih.
Qed.

Lemma block_local n :
  @blockb g Σ mf ds defs kn md u m target indices data n =
  @blockb g' Σ mf ds defs kn md u m target indices data n.
Proof.
  unfold blockb, every. f_equal. apply forallb_ext. intro k.
  destruct (nth_error _ _); [|reflexivity]. unfold memberb.
  destruct (peel _ _); [|reflexivity].
  destruct (FixShape.strip_prods _ _) as [[? ?]|]; [|reflexivity].
  destruct (FixShape.strip_lambdas _ _); [now rw replay_local|reflexivity].
Qed.
End Locality.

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
  apply block_local. exact obs.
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
  Σ ⨾ [] ⊢ tFix mf i : d.(dtype).
Proof.
  intros closed le done shape sel ty bd.
  have h := proj2 (resolved_iff Σ mf closed) (ex_intro _ n (conj le done)).
  unfold resolved in h. apply andb_true_iff in h as [guard obs].
  have gd : @fix_guard selected_guard Σ [] mf := guard.
  apply (type_Fix Σ [] mf i d localenv_nil gd sel ty bd shape).
  apply (ReplayCases.complete Σ [] mf _ localenv_nil (All_def_body_of_c bd)).
  change (All (on_obligation (typing Σ) []) (ReplayCases.remaining Σ [] mf (replay_obligations selected Σ mf))).
  destruct (ReplayCases.remaining _ _ _ _); [constructor|discriminate].
Qed.
End Selection.
End ReplaySelectionF.
