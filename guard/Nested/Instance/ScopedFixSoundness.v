(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICTyping
  PCUICGuardSpecification PCUICRecursionSyntax.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets GuardPositivity
  NestedMatchesDirect ScopedDescent ScopedIndependence Nonrecursive.
From MetaRocq.SetModel Require ScopedReplay.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

(** Separate the fixpoint projection from the prohibition of cofixpoints.
    This still quantifies over all environments well formed under [gc],
    including their declarations and conversions. *)
Module FixSoundness (Z : IZFU) (C : ChoiceOp Z).
Module D := GuardPositivity.GuardPositivityF Z C.
Import D.

Definition fixes (cf : checker_flags) (gc : GuardChecker) (pc : PositivityCriterion)
    (spines : bool) : Type :=
  forall (Σ : global_env_ext) g, @wf pc cf gc Σ.1 -> guard_environment (cf:=cf) Σ g ->
    guard_spine_induction_when spines Σ.1 g -> @guard_solutions cf Σ g gc.

Lemma project_fix cf gc pc spines : @GuardSolves cf gc pc spines -> fixes cf gc pc spines.
Proof. exact (sgs_fix cf gc pc spines). Qed.
End FixSoundness.

Module Independent (Import Z : IZFU) (C : ChoiceOp Z).
Module N := NestedMatchesDirect.NestedMatchesDirect Z C.
Module D := N.D.
Import D D.L.

(** Interpret all bodies with the recursive slots left empty. None
    of these slots needs to contain a member of its signature. *)
Definition outer_members g v γ (mf : mfixpoint) : SProp :=
  forall d, In d mf ->
    interp g v (ctx_env #|mf| [] γ) d.(BasicAst.dbody) ∈ interp g v γ d.(dtype).

(** This characterization does not require typing premises. All
    assignments give the same answer at every independent body. *)
Lemma independent_outer_iff g v γ mf (free : Nonrecursive.free mf = true) :
  exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf))) ↔
  outer_members g v γ mf.
Proof.
  pose (value := fun d : def sort term => interp g v (ctx_env #|mf| [] γ) d.(BasicAst.dbody)).
  assert (entry : forall k d, nth_error mf k = Some d -> forall xs,
    value d ≡ nth k (fix_bods g v γ mf) (fun _ => ∅) xs).
  { intros k d sel xs. rw (nth_fix_bods g v γ mf k d xs sel).
    apply (N.independent_eq g v 0 #|mf|).
    - intros i outside. replace i with (#|mf| + (i - #|mf|)) by lia. now rw !ctx_env_after.
    - unfold Nonrecursive.free in free. move/forallb_forall: free => free.
      exact (free d (nth_error_In _ _ sel)). }
  split.
  - intros [l [[len eq] _]] d hd.
    destruct (In_nth_error _ _ hd) as [k sel].
    destruct (eq k (nth_error_Some_length sel)) as [mem value_eq].
    rw (nth_fix_tys g v γ mf k d sel) in mem.
    exact (transpS (fun x => x ∈ _) (trans value_eq (sym (entry k d sel _))) mem).
  - intro members.
    have get : forall k d, nth_error mf k = Some d -> nth k (map value mf) ∅ = value d.
    { intros k d sel. apply nth_error_nth. now rw nth_error_map sel. }
    exists (map value mf). split.
    + split; [now rw length_map|]. intros k bound.
      destruct (nth_error mf k) as [d|] eqn:sel; [|apply nth_error_None in sel; lia].
      rw (get k d sel) (nth_fix_tys g v γ mf k d sel). split.
      * exact (members d (nth_error_In _ _ sel)).
      * exact (entry k d sel _).
    + intros other [size eq]. apply (eqS_nat_elim _ _ _ size). intros len.
      apply list_eqS_nth; [now rw length_map len|]. intros k bound. rw length_map in bound.
      destruct (nth_error mf k) as [d|] eqn:sel; [|apply nth_error_None in sel; lia].
      rw (get k d sel). exact (trans (entry k d sel _) (sym (sndS (eq k bound)))).
Qed.

(** Independence need only be checked once on the certified source. *)
Theorem scoped_outer_iff g v γ (Σ : global_env) mf
    prefix original (family : ScopedDescent.family Fix prefix original Σ mf)
    (free : ScopedDescent.independent (ScopedDescent.view (map template_erased_definition original)) = true) :
  exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf))) ↔
  outer_members g v γ mf.
Proof.
  exact (independent_outer_iff g v γ mf
    (ScopedIndependence.family_free _ _ _ _ family free)).
Qed.

Module Replay := ScopedReplay.ScopedReplay Z C D.

(** The typed witnesses can differ from the actual bodies. First type
    the latter in the resulting recursive context, then use independence
    to erase that context from their interpretation. *)
Theorem replay_solution {cf : checker_flags} (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) Σ g) Γ mf
    (hp : @fix_prems cf ScopedDescent.policy Σ g Γ mf)
    (free : Nonrecursive.free mf = true)
    (terms : Replay.witnesses (cf:=cf) Σ Γ mf) :
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  constructor. intros v γ hv hγ.
  apply (sndS (independent_outer_iff g v γ mf free)).
  destruct (Replay.replay_vector Σ g env Γ mf terms v γ hv hγ) as [l [size mem]].
  apply (eqS_nat_elim _ _ _ size). intros len d hd.
  destruct (In_nth_error _ _ hd) as [k sel].
  have typed := typed_fix_bodies Σ g Γ mf hp.2.2.2.1 v γ hv hγ l len mem k
    (nth_error_Some_length sel).
  unfold fdbody, fdty in typed. rw sel in typed.
  refine (transpS (fun x => x ∈ _) _ typed).
  apply (N.independent_eq g v 0 #|mf|).
  - intros i outside. replace i with (#|mf| + (i - #|mf|)) by lia. now rw !ctx_env_after.
  - unfold Nonrecursive.free in free. move/forallb_forall: free => free. exact (free d hd).
Qed.
End Independent.
