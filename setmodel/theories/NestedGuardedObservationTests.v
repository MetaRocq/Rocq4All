(* Distributed under the terms of the MIT license. *)
(** Indexed sequences share an unindexed auxiliary fixed point. Dropping the
    length index is sound only when its value constraint remains attached. *)
From Stdlib Require Import List.
From MetaRocq.SetModel Require Import SetLogic NestedFixedPoint NestedGuardedObservation.
Import ListNotations.
Set Default Goal Selector "!".
Module IndexedObservation.
Definition source (P : nested_pred (nat * list nat)) (i : nat * list nat) : SProp :=
 match i with
 | (0,[]) => TrueS
 | (S n,a::xs) => P (n,xs)
 | _ => FalseS
 end.
Definition target (Q : nested_pred (list nat)) (xs : list nat) : SProp :=
 match xs with [] => TrueS | _::tail => Q tail end.
Definition observe := @snd nat (list nat).
Definition guard (i : nat * list nat) := length (snd i) ≡ fst i.
Lemma source_mono : nested_mono source.
Proof. intros P Q incl [n xs]. destruct n, xs; cbn; try exact (fun h => h). exact (incl _). Qed.
Lemma target_mono : nested_mono target.
Proof. intros P Q incl [|x xs]; cbn; [exact (fun h => h)|exact (incl _)]. Qed.
Lemma commute Q i : source (guarded_observation_pull observe guard Q) i ↔ guard i ∧ target Q (observe i).
Proof.
 destruct i as [n xs]. destruct n as [|n], xs as [|a xs]; cbn [source target observe guard guarded_observation_pull fst snd length].
 - split; [intro h; split; [reflexivity|exact h]|intros [_ h]; exact h].
 - split; [intro bad; destruct bad|]. intros [impossible _].
   exact (transpS (fun n => match n with 0 => TrueS | S _ => FalseS end) (sym impossible) ttS).
 - split; [intro bad; destruct bad|]. intros [impossible _].
   exact (transpS (fun n => match n with 0 => TrueS | S _ => FalseS end) impossible ttS).
 - split; intros [same h]; split; try exact h.
   + exact (fequal S same).
   + exact (fequal Nat.pred same).
Qed.
Lemma auxiliary_all xs : nested_lfp target xs.
Proof.
 induction xs as [|a xs ih]; apply (nested_lfp_closed target target_mono); [exact ttS|exact ih].
Qed.
Theorem source_exact n xs : nested_lfp source (n,xs) ↔ length xs ≡ n.
Proof.
 pose proof (guarded_observation_lfp observe guard source target source_mono target_mono commute (n,xs)) as exact.
 split; [intro h; exact (fstS (fstS exact h))|].
 intro count. apply (sndS exact). split; [exact count|apply auxiliary_all].
Qed.
Example matching_index : nested_lfp source (2,[7;9]).
Proof. apply (sndS (source_exact _ _)). reflexivity. Qed.
Example wrong_index_refused : nested_lfp source (2,[7]) -> FalseS.
Proof.
 intro h. pose proof (fequal Nat.pred (fstS (source_exact _ _) h)) as impossible.
 exact (transpS (fun n => match n with 0 => TrueS | S _ => FalseS end) impossible ttS).
Qed.
Example same_auxiliary_for_wrong_index : nested_lfp target (observe (2,[7])).
Proof. apply auxiliary_all. Qed.
End IndexedObservation.
