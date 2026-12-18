(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets NestedDirectConsistency
  NestedMvpElab NestedMvpInfer.
Require Import TypingTransparent.

#[local] Existing Instance NestedMvpInfer.mvp_orc_none.
#[local] Existing Instance NestedMvpInfer.mvp_up_none_sound.

Definition tyenv := mvp_elab_env_b raw.
Definition tyΣ := mk_global_env transparent_program.1.(NT.Env.universes) tyenv Retroknowledge.empty.

Module Direct (Z : IZFU) (C : ChoiceOp Z).
Include NestedDirectConsistency.NestedDirectConsistencyCore Z C.

(** Check the entire reannotated environment, including the newly
    reachable proof dependencies, without mutualizing the typing block. *)
Lemma transparent_direct : direct_okb tyΣ = true.
Proof. vm_compute. reflexivity. Qed.

End Direct.
