(* Distributed under the terms of the MIT license. *)
From Stdlib.Logic Require Import Classical_Prop ClassicalEpsilon.
From MetaRocq.SetModel Require Import SetLogic SetTheory.
From MetaRocq.SetModel Require ZFTrees ZFTreeOps ZFTreeUniv ZFTreeW.

(** * Canonical Aczel trees model [IZFU], [IZFU_EM] and [IZFU_AC]

    [TreeModel] collects the operations of [ZFTreeOps.v] and the universes
    of [ZFTreeUniv.v] and [ZFTreeW.v]; its defined notions are those of
    [IZFU] up to conversion.  [TreeModelEM] adds [classic], [TreeModelAC]
    adds Hilbert's [epsilon] on top. *)

Module T := ZFTreeOps.

Module TreeModel <: IZFU.
  Definition ZFSet : Type := ZFTrees.ZFSet.
  Definition ZFin : ZFSet -> ZFSet -> Prop := ZFTrees.ZFin.
  Notation "A ∈ B" := (ZFin A B) (at level 45, no associativity).
  Notation "'∃' a '∈' A ',' P" := (exS ZFSet (fun x => x ∈ A ∧ (fun a => P) x)) (at level 100, a at level 44).
  Notation "'∃!' a '∈' A ',' P" := (exU ZFSet (fun x => x ∈ A ∧ (fun a => P) x)) (at level 100, a at level 44).
  Notation "'∀' a '∈' A ',' P" := (forall x : ZFSet, x ∈ A -> (fun a => P) x) (at level 100, a at level 44).
  Definition ZFsub : ZFSet -> ZFSet -> Prop := fun A B => forall (a : ZFSet), a ∈ A -> a ∈ B.
  Notation "A ⊂ B" := (ZFsub A B) (at level 45, no associativity).
  Definition ZFext := ZFTrees.ZFext.
  Definition ZFempty := T.ZFempty.
  Definition ZFinempty := T.ZFinempty.
  Definition ZFcomp := T.ZFcomp.
  Definition ZFincomp := T.ZFincomp.
  Definition ZFpairing := T.ZFpairing.
  Definition ZFinpairing := T.ZFinpairing.
  Definition setSingl := T.setSingl.
  Definition ZFunion := T.ZFunion.
  Definition ZFinunion := T.ZFinunion.
  Definition ZFreplacement := T.ZFreplacement.
  Definition ZFinreplacement := T.ZFinreplacement.
  Definition ZFinfinity := T.ZFinfinity.
  Definition ω := T.ω.
  Definition ZFsuc := T.ZFsuc.
  Definition ZFininfinity := T.ZFininfinity.
  Definition ZFpower := T.ZFpower.
  Definition 𝒫 := T.𝒫.
  Definition ZFinpower := T.ZFinpower.
  Definition ZFdescr := T.ZFdescr.
  Definition ι := T.ι.
  Definition ZFindescr := T.ZFindescr.
  Definition ZFuniv := ZFTreeUniv.ZFuniv.
  Definition 𝕍 := ZFuniv.
  Definition ZFuniv_uncountable := ZFTreeUniv.ZFuniv_uncountable.
  Definition ZFuniv_hierarchy := ZFTreeUniv.ZFuniv_hierarchy.
  Definition ZFuniv_trans := ZFTreeUniv.ZFuniv_trans.
  Definition ZFuniv_pair := ZFTreeUniv.ZFuniv_pair.
  Definition ZFuniv_power := ZFTreeUniv.ZFuniv_power.
  Definition ZFuniv_union := ZFTreeUniv.ZFuniv_union.
  Definition ZFuniv_descr := ZFTreeUniv.ZFuniv_descr.
  Definition ZFpair := T.ZFpair.
  Definition ZFgraph := T.ZFgraph.
  Definition ZFuniv_W := ZFTreeW.ZFuniv_W.
End TreeModel.

Module TreeModelEM <: IZFU_EM.
  Include TreeModel.
  Lemma ZFem (a A : ZFSet) : a ∈ A ∨ ¬ (a ∈ A).
  Proof. destruct (classic (a ∈ A)) as [h | h]; [left | right; intros h']; tauto. Qed.
End TreeModelEM.

Module TreeModelAC <: IZFU_AC.
  Include TreeModelEM.
  Definition ZFchoice (X : ZFSet) : ZFSet := epsilon (inhabits ZFempty) (fun y => y ∈ X).
  Lemma ZFchoice_spec (X : ZFSet) : exS ZFSet (fun y => y ∈ X) -> ZFchoice X ∈ X.
  Proof. intros [y h]. unfold ZFchoice. apply (epsilon_spec (inhabits ZFempty) (fun y => y ∈ X)). exists y; exact h. Qed.
End TreeModelAC.
