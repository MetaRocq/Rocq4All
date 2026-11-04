(* Distributed under the terms of the MIT license. *)
(** Local equations do not constrain unused target indices. The projected
    operator must exclude those indices even when the original target does not. *)
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint NestedFixedPointEncoding.

Definition encoding_test_code (_ : unit) : bool := false.
Definition encoding_test_source (_ : nested_pred unit) : nested_pred unit := fun _ => TrueS.
Definition encoding_test_target (_ : nested_pred bool) : nested_pred bool := fun _ => TrueS.
Lemma encoding_test_injective i j : encoding_test_code i ≡ encoding_test_code j -> i ≡ j.
Proof. destruct i, j. intro same. reflexivity. Qed.
Lemma encoding_test_target_mono : nested_mono encoding_test_target.
Proof. intros P Q included i member. exact ttS. Qed.
Lemma encoding_test_local P i : encoding_test_source P i ↔
 encoding_test_target (nested_push encoding_test_code P) (encoding_test_code i).
Proof. split; intro member; exact ttS. Qed.
Example encoding_test_used_index :
 nested_lfp (nested_selected_encoding encoding_test_code encoding_test_target) false.
Proof.
 apply (fstS (nested_local_encoding_lfp encoding_test_code encoding_test_injective
   encoding_test_target encoding_test_target_mono encoding_test_source encoding_test_local tt)).
 intros P closed. exact (closed tt ttS).
Qed.
Example encoding_test_original_has_extra_index : nested_lfp encoding_test_target true.
Proof. intros P closed. exact (closed true ttS). Qed.
Example encoding_test_projected_has_no_extra_index :
 nested_lfp (nested_selected_encoding encoding_test_code encoding_test_target) true -> FalseS.
Proof.
 intro member. destruct (nested_selected_encoding_range encoding_test_code encoding_test_injective
   encoding_test_target encoding_test_target_mono true member) as [i same].
 exact (transpS (fun b : bool => if b then TrueS else FalseS) same ttS).
Qed.
