(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Export PCUICFixShape.

(** * The guard condition

    This file is REVIEW SURFACE: it is the definition of the guard condition
    the typing rules [type_Fix] and [type_CoFix] use.  Its correctness
    properties are stated in [PCUICGuardCorrectSpec.v] and proved elsewhere.

    A block of fixpoints is guarded when it has the shape of a recursor's
    minor premises, which [PCUICFixShape.v] defines: every recursive call
    can be replaced by an induction hypothesis, and [fix_obligations] says
    which branches the typing rule must then check.  Cofixpoints are
    rejected.

    The guard reads neither the local context nor any universe or sort
    annotation, and it reads the global environment only to look up the
    inductive block a fixpoint recurses on. *)

Inductive FixCoFix : Type := Fix | CoFix.

Module GuardDef.

Definition structural_guard (b : FixCoFix) (Σ : global_env) (mfix : mfixpoint) : bool :=
  match b with
  | Fix => match FixShape.fix_obligations Σ mfix with Some _ => true | None => false end
  | CoFix => false
  end.

End GuardDef.

(** The kernel sees the guard through this signature only, so that no proof
    about typing can depend on how it is computed. *)
Module Type GuardSig.
  Parameter guard : FixCoFix -> global_env_ext -> context -> mfixpoint -> Prop.
  Axiom guard_spec : forall b Σ Γ mfix,
    guard b Σ Γ mfix <-> GuardDef.structural_guard b Σ.1 mfix = true.
End GuardSig.

Module Guard : GuardSig.
  Definition guard b (Σ : global_env_ext) (Γ : context) mfix :=
    GuardDef.structural_guard b Σ.1 mfix = true.
  Lemma guard_spec b Σ Γ mfix :
    guard b Σ Γ mfix <-> GuardDef.structural_guard b Σ.1 mfix = true.
  Proof. reflexivity. Qed.
End Guard.

Definition guard_dec b Σ Γ mfix :
  {Guard.guard b Σ Γ mfix} + {~ Guard.guard b Σ Γ mfix} :=
  match GuardDef.structural_guard b Σ.1 mfix as g
    return GuardDef.structural_guard b Σ.1 mfix = g -> _ with
  | true => fun e => left (proj2 (Guard.guard_spec b Σ Γ mfix) e)
  | false => fun e => right (fun h =>
      diff_false_true (eq_trans (eq_sym e) (proj1 (Guard.guard_spec b Σ Γ mfix) h)))
  end eq_refl.
