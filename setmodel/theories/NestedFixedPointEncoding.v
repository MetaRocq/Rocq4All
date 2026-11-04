(* Distributed under the terms of the MIT license. *)
(** Transfer least fixed points through an injective administrative index
    encoding. Constructor values are included in the index and may remain
    unchanged. The operator equation is required on all target indices, so
    auxiliary indices outside the encoding cannot introduce extra inhabitants.
    This is a semantic transport theorem, not a construction of that equation
    from arbitrary source declarations. *)
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint.
Set Default Goal Selector "!".
Section Encoding.
Context {I J : Set} (encode : I -> J).
Definition nested_push (P : nested_pred I) : nested_pred J :=
 fun j => exS I (fun i => j ≡ encode i ∧ P i).
Definition nested_pull (Q : nested_pred J) : nested_pred I := fun i => Q (encode i).
Lemma nested_push_mono : nested_mono nested_push.
Proof. intros P Q included j [i [same hi]]. exists i. split; [exact same|exact (included i hi)]. Qed.
Lemma nested_push_pull Q : nested_le (nested_push (nested_pull Q)) Q.
Proof. intros j [i [same hi]]. exact (transpS Q (sym same) hi). Qed.
Lemma nested_pull_push P
 (injective : forall i i', encode i ≡ encode i' -> i ≡ i') i :
 nested_pull (nested_push P) i ↔ P i.
Proof.
 split.
 - intros [i' [same hi]]. exact (transpS P (sym (injective i i' same)) hi).
 - intro hi. exists i. split; [reflexivity|exact hi].
Qed.
Context (F : nested_pred I -> nested_pred I) (G : nested_pred J -> nested_pred J)
 (Fmono : nested_mono F) (Gmono : nested_mono G)
 (step : forall P j, G (nested_push P) j ↔ nested_push (F P) j).
Lemma nested_encoded_lfp_forward : nested_le (nested_lfp F) (nested_pull (nested_lfp G)).
Proof.
 apply nested_lfp_least. intros i hi.
 apply (nested_lfp_closed G Gmono (encode i)).
 apply (Gmono _ _ (nested_push_pull (nested_lfp G)) (encode i)).
 apply (sndS (step (nested_pull (nested_lfp G)) (encode i))).
 exists i. split; [reflexivity|exact hi].
Qed.
Lemma nested_encoded_lfp_backward : nested_le (nested_lfp G) (nested_push (nested_lfp F)).
Proof.
 apply nested_lfp_least. intros j hj.
 apply (nested_push_mono _ _ (nested_lfp_closed F Fmono) j).
 exact (fstS (step (nested_lfp F) j) hj).
Qed.
Theorem nested_push_lfp j : nested_push (nested_lfp F) j ↔ nested_lfp G j.
Proof.
 split; [|exact (nested_encoded_lfp_backward j)].
 intros [i [same hi]]. exact (transpS (nested_lfp G) (sym same) (nested_encoded_lfp_forward i hi)).
Qed.
Theorem nested_encoding_lfp
 (injective : forall i i', encode i ≡ encode i' -> i ≡ i') i :
 nested_lfp F i ↔ nested_lfp G (encode i).
Proof.
 split; [exact (nested_encoded_lfp_forward i)|].
 intro hi. apply (fstS (nested_pull_push (nested_lfp F) injective i)).
 exact (nested_encoded_lfp_backward (encode i) hi).
Qed.
Corollary nested_encoding_no_extra j :
 nested_lfp G j -> exS I (fun i => j ≡ encode i).
Proof. intro hi. destruct (nested_encoded_lfp_backward j hi) as [i [same _]]. now exists i. Qed.
End Encoding.

(** The canonical encoded operator is constructed directly. Injectivity and
    source monotonicity suffice; there is no additional correspondence premise. *)
Section Canonical.
Context {I J : Set} (encode : I -> J)
 (injective : forall i i', encode i ≡ encode i' -> i ≡ i')
 (F : nested_pred I -> nested_pred I) (mono : nested_mono F).
Definition nested_encoded_operator (Q : nested_pred J) : nested_pred J :=
 nested_push encode (F (nested_pull encode Q)).
Lemma nested_encoded_operator_mono : nested_mono nested_encoded_operator.
Proof.
 intros P Q included. apply nested_push_mono, mono.
 intros i hi. exact (included (encode i) hi).
Qed.
Lemma nested_encoded_operator_step P j :
 nested_encoded_operator (nested_push encode P) j ↔ nested_push encode (F P) j.
Proof.
 split; apply nested_push_mono, mono; intros i hi.
 - exact (fstS (nested_pull_push encode P injective i) hi).
 - exact (sndS (nested_pull_push encode P injective i) hi).
Qed.
Theorem nested_canonical_encoding_lfp i :
 nested_lfp F i ↔ nested_lfp nested_encoded_operator (encode i).
Proof.
 exact (nested_encoding_lfp encode F nested_encoded_operator mono
   nested_encoded_operator_mono nested_encoded_operator_step injective i).
Qed.
Theorem nested_canonical_encoding_range j :
 nested_lfp nested_encoded_operator j -> exS I (fun i => j ≡ encode i).
Proof.
 exact (nested_encoding_no_extra encode F nested_encoded_operator mono
   nested_encoded_operator_step j).
Qed.
End Canonical.
