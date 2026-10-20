(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFNat.

(** * Feasibility probe: a recursor-shaped fixpoint in the model

    The shape of the planned [type_Fix] premise for a fixpoint on [nat]:
    the body is a match on the recursive argument, and the branch of [S]
    is typed with the recursive call abstracted to an induction hypothesis
    [ih : B m].  The premise is satisfiable at every stage, so the fixpoint
    denotes a function in its type, satisfies its unfolding equations, and
    is determined by its branches on well-typed inputs.

    [P] is the interpretation of the codomain [B] at a value of [nat],
    [pz] the one of the [O] branch, and [ps m ih] the one of the abstracted
    [S] branch, with the predecessor [m] and the hypothesis [ih].  These
    are exactly the facts the soundness induction hypotheses of the branch
    premises give. *)

Module ProbeRecFix (Import Z : IZFU).
Include ZFNat.ZFNat Z.

Section Probe.
  Context (n : nat) (P : ZFSet -> ZFSet) (pz : ZFSet) (ps : ZFSet -> ZFSet -> ZFSet).
  Hypothesis hP : ∀ m ∈ ω, P m ∈ 𝕍 n.
  (* The branch premises: the [O] branch in the type at [O], the [S] branch
     in the type at [S m] for EVERY [m] and every [ih] in the type at [m]. *)
  Hypothesis hz : pz ∈ P ∅.
  Hypothesis hs : ∀ m ∈ ω, ∀ ih ∈ P m, ps m ih ∈ P (ZFsuc m).

  Definition F := natrec2 n P pz ps.

  (** Membership: [F m ∈ ⟦B⟧ m] for all [m]. *)
  Lemma F_typing m : m ∈ ω -> F m ∈ P m.
  Proof. intros hm. exact (natrec2_typing hP hz hs hm). Qed.

  (** Unfolding: the body at [S m], with the recursive call [f m] read as
      [F m], is the abstracted branch at [ih := F m]. *)
  Lemma F_zero : F ∅ ≡ pz.
  Proof. exact (natrec2_β1 hP hz hs). Qed.

  Lemma F_suc m : m ∈ ω -> F (ZFsuc m) ≡ ps m (F m).
  Proof. intros hm. exact (natrec2_β2 hP hz hs hm). Qed.
End Probe.

(** Congruence: branches that agree on well-typed inputs give the same
    fixpoint, which is what [cumul_Fix] needs. *)
Lemma F_cong n P pz pz' ps ps' m :
  pz ≡ pz' -> (∀ k ∈ ω, ∀ ih ∈ P k, ps k ih ≡ ps' k ih) ->
  F n P pz ps m ≡ F n P pz' ps' m.
Proof.
  intros ez es. apply natrec2_cong; try assumption; [intros k _; reflexivity|reflexivity].
Qed.

End ProbeRecFix.
