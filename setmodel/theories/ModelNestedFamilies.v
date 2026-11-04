(* Distributed under the terms of the MIT license. *)
(** The fixed-point representation used for mutual declarations in ModelRecursive
    agrees with the indexed predicate representation used by mutualization. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelRecursive NestedFixedPoint.
From MetaRocq.Utils Require Import utils.
Module ModelNestedFamilies (Import Z : IZFU).
Module Import M := ModelRecursive.ModelRecursive Z.
Import M.L.
Set Default Goal Selector "!".
Definition nested_family_index : Set := nat * list ZFSet * ZFSet.
Definition nested_pack_family (R : fam) : nested_pred nested_family_index :=
 fun i => match i with (j,args,x) => R j args x end.
Definition nested_unpack_family (P : nested_pred nested_family_index) : fam :=
 fun j args x => P (j,args,x).
Definition nested_family_operator (F : fam -> fam) P :=
 nested_pack_family (F (nested_unpack_family P)).

Theorem nested_existing_family_lfp (F : fam -> fam) j args x :
 lfp_fam F j args x ↔ nested_lfp (nested_family_operator F) (j,args,x).
Proof.
 split.
 - intros h P closed. apply (h (nested_unpack_family P)).
   intros k vs y hy. exact (closed (k,vs,y) hy).
 - intros h R closed. apply (h (nested_pack_family R)).
   intros [[k vs] y] hy. exact (closed k vs y hy).
Qed.
Lemma nested_existing_family_mono (F : fam -> fam)
 (mono : forall R R', fam_le R R' -> fam_le (F R) (F R')) :
 nested_mono (nested_family_operator F).
Proof.
 intros P Q incl [[j args] x]. apply mono.
 intros k vs y hy. exact (incl (k,vs,y) hy).
Qed.
Definition nested_family_index_code j (args : list ZFSet) :=
  ⟨tag j; ⟨tag #|args|; enc args⟩⟩.

Lemma nested_family_index_code_inj j k args args' :
 nested_family_index_code j args ≡ nested_family_index_code k args' ->
 j ≡ k ∧ args ≡ args'.
Proof.
 intro same. unfold nested_family_index_code in same.
 destruct (pair_inj _ _ _ _ same) as [heads tail].
 destruct (pair_inj _ _ _ _ tail) as [sizes data].
 split; [exact (tag_inj _ _ heads)|].
 refine (trans (sym (dec_enc args)) _).
 exact (trans (fequal2 dec (tag_inj _ _ sizes) data) (dec_enc args')).
Qed.

End ModelNestedFamilies.
