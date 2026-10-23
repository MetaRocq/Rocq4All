(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Export PCUICFixShape.

(** * The guard condition

    This file is REVIEW SURFACE: it is the definition of the guard condition
    the typing rules [type_Fix] and [type_CoFix] use.  Its correctness
    properties are stated in [PCUICGuardCorrectSpec.v] and proved elsewhere.

    A block of fixpoints is guarded when its annotation skeleton has the
    shape of a recursor's minor premises, which [PCUICFixShape.v] defines
    ([skeleton_accepted]): every recursive call can be replaced by an
    induction hypothesis.  [fix_obligation_list] says which branches the
    typing rule must then check; it reads the annotations, and a block whose
    annotations do not fit its shape has the single obligation
    [annotation_mismatch], which no derivation satisfies.  A block whose
    annotations pass the check is guarded
    ([PCUICFixShapeSkeletonCheck.fix_obligations_skeleton]), so [type_Fix]
    accepts the blocks whose annotations pass the check and whose obligations
    are typed, as when the guard was the check on the annotations.
    Cofixpoints are rejected.

    The guard reads neither the local context nor any universe, sort or type
    annotation nor any binder name, so it accepts alpha-equivalent blocks
    alike ([PCUICFixShapeAlpha.skeleton_accepted_upto_names]), and it reads the global environment only to look up the
    skeleton of the inductive block a fixpoint recurses on.

    ** Selecting the guard

    The kernel reads the guard through the class [GuardChecker]
    ([PCUICCumulativitySpec.v]), whose instance [guard_checking] is the
    entry of the table [guard_impl_of] below selected by the flag
    [guard_mode] of [checker_flags]: [GuardStructural] is the guard of this
    file, [GuardNone] accepts every block and asks for no obligations.  An
    entry ([GuardImpl]) gives a predicate on blocks, the list of extra typing
    judgements [type_Fix] and [cumul_Fix] ask for a guarded block (each
    obligation [ob] asks for [Γ |- ob_lambda ob : ob_pi ob] and
    [Γ |- ob_pi ob : tSort (ob_pi_sort ob)]), a decision procedure, and the
    computable obligations the checker validates.  The recursor-shape guard
    needs obligations to justify its recursive calls; a purely syntactic
    guard can take none.

    The structural entry is seen through [GuardSig] only, and its two
    [*_spec] axioms say what [Guard] computes.  The metatheory reaches them,
    under [guard_mode = GuardStructural], through [guard_structural] and
    [guard_obligations_structural] ([PCUICCumulativitySpec.v]), and uses
    them in:
    - [PCUICGuardCorrectProofs.v]: the properties of [PCUICGuardCorrectSpec.v]
      (lookup agreement, arities environments, context cumulativity) and the
      transport of the obligations along lookup agreement and arities
      environments;
    - [PCUICFixShapeInst.v], [PCUICFixShapeUnivSubst.v]: the stability of the
      guard and of the obligations under instantiation, renaming and
      universe instantiation.
    Each of these is proved per entry ([StructuralLaws], [NoneLaws]) and
    combined by a case split on [guard_mode].  The safechecker validates
    [guard_obligations_impl] and decides the guard with [guard_dec]. *)

Inductive FixCoFix : Type := Fix | CoFix.

Module GuardDef.

Definition structural_guard (b : FixCoFix) (Σ : global_env) (mfix : mfixpoint) : bool :=
  match b with
  | Fix => FixShape.skeleton_accepted Σ mfix
  | CoFix => false
  end.

End GuardDef.

(** The kernel sees the guard through this signature only, so that no proof
    about typing can depend on how it is computed.  [obligations Σ mfix]
    are the obligations [type_Fix] asks for a guarded block [mfix]; they do
    not depend on the local context, which only the judgements read. *)
Module Type GuardSig.
  Parameter guard : FixCoFix -> global_env_ext -> context -> mfixpoint -> Prop.
  Parameter obligations : global_env_ext -> mfixpoint -> list fix_obligation.
  Axiom guard_spec : forall b Σ Γ mfix,
    guard b Σ Γ mfix <-> GuardDef.structural_guard b Σ.1 mfix = true.
  Axiom obligations_spec : forall (Σ : global_env_ext) mfix,
    obligations Σ mfix = FixShape.fix_obligation_list Σ mfix.
End GuardSig.

Module Guard : GuardSig.
  Definition guard b (Σ : global_env_ext) (Γ : context) mfix :=
    GuardDef.structural_guard b Σ.1 mfix = true.
  Definition obligations (Σ : global_env_ext) mfix :=
    FixShape.fix_obligation_list Σ mfix.
  Lemma guard_spec b Σ Γ mfix :
    guard b Σ Γ mfix <-> GuardDef.structural_guard b Σ.1 mfix = true.
  Proof. reflexivity. Qed.
  Lemma obligations_spec (Σ : global_env_ext) mfix :
    obligations Σ mfix = FixShape.fix_obligation_list Σ mfix.
  Proof. reflexivity. Qed.
End Guard.

Definition structural_guard_dec b Σ Γ mfix :
  {Guard.guard b Σ Γ mfix} + {~ Guard.guard b Σ Γ mfix} :=
  match GuardDef.structural_guard b Σ.1 mfix as g
    return GuardDef.structural_guard b Σ.1 mfix = g -> _ with
  | true => fun e => left (proj2 (Guard.guard_spec b Σ Γ mfix) e)
  | false => fun e => right (fun h =>
      diff_false_true (eq_trans (eq_sym e) (proj1 (Guard.guard_spec b Σ Γ mfix) h)))
  end eq_refl.

(** ** The table of guards

    What the kernel and the checker need of a guard; the laws mention typing
    and are proved after it. *)
Record GuardImpl := {
  gi_guard : FixCoFix -> global_env_ext -> context -> mfixpoint -> Prop ;
  gi_obligations : global_env_ext -> mfixpoint -> list fix_obligation ;
  gi_dec : forall b Σ Γ mfix, {gi_guard b Σ Γ mfix} + {~ gi_guard b Σ Γ mfix} ;
  (* the obligations, computably *)
  gi_obligations_impl : global_env_ext -> mfixpoint -> list fix_obligation ;
  gi_obligations_spec : forall Σ mfix, gi_obligations Σ mfix = gi_obligations_impl Σ mfix }.

Definition structural_impl : GuardImpl :=
  {| gi_guard := Guard.guard ;
     gi_obligations := Guard.obligations ;
     gi_dec := structural_guard_dec ;
     gi_obligations_impl := fun Σ mfix => FixShape.fix_obligation_list Σ mfix ;
     gi_obligations_spec := Guard.obligations_spec |}.

Definition none_impl : GuardImpl :=
  {| gi_guard := fun _ _ _ _ => True ;
     gi_obligations := fun _ _ => [] ;
     gi_dec := fun _ _ _ _ => left I ;
     gi_obligations_impl := fun _ _ => [] ;
     gi_obligations_spec := fun _ _ => eq_refl |}.

Definition guard_impl_of (m : guard_choice) : GuardImpl :=
  match m with
  | GuardStructural => structural_impl
  | GuardNone => none_impl
  end.
