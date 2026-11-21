(* Distributed under the terms of the MIT license. *)
(** Finite reference-execution depth certificates.  These are proof indices,
    not executable checker fuel. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import Lia.
Set Implicit Arguments.
Section Bounds.
Context {A:Type} {B:A->Type} (f:forall a,orec A B (B a)).
Inductive bounded : forall C:Type,nat -> orec A B C -> C -> Prop :=
| bounded_ret C n (x:C) : bounded n (o_ret x) x
| bounded_guard C n (P:hProp) next (result:C) (h:P) :
  bounded n (next h) result -> bounded n (o_grd P next) result
| bounded_call C n a next (value:B a) (result:C) :
  bounded n (f a) value -> bounded n (next value) result ->
  bounded (S n) (o_rec a next) result.
Arguments bounded {C}.
Derive Signature for bounded.
Lemma bounded_mono C n (tree:orec A B C) result :
 bounded n tree result -> forall m,n<=m -> bounded m tree result.
Proof.
 intro execution;induction execution;intros m larger.
 - constructor.
 - econstructor. now apply IHexecution.
 - destruct m as[|m];[lia|]. econstructor;[apply IHexecution1|apply IHexecution2];lia.
Qed.
Lemma bounded_returns C n (tree:orec A B C) result :
 bounded n tree result -> orec_returns f tree result.
Proof.
 intro execution;induction execution.
 - constructor.
 - econstructor;eassumption.
 - econstructor;[now apply orec_returns_graph|eassumption].
Qed.
Lemma graph_bounded a (tree:orec A B (B a)) result :
 orec_graph f tree result -> exists n,bounded n tree result.
Proof.
 intro execution;induction execution.
 - exists 0;constructor.
 - destruct IHexecution as[n first]. exists n;econstructor;exact first.
 - destruct IHexecution1 as[n first],IHexecution2 as[m last].
   exists(S(Nat.max n m)). econstructor;
   eapply bounded_mono;[eassumption|lia|eassumption|lia].
Qed.
Lemma bounded_call_inv C n a (next:B a->orec A B C) result :
 bounded n (o_rec a next) result ->
 exists m value,n=S m /\ bounded m (f a) value /\ bounded m (next value) result.
Proof. intro execution;depelim execution. do 2 eexists;repeat split;eassumption. Qed.
Lemma known_bounded_call C n a (next:B a->orec A B C) value result :
 graph f a value -> bounded n (o_rec a next) result ->
 exists m,m<n /\ bounded m (next value) result.
Proof.
 intros known execution. apply bounded_call_inv in execution as[m[answer[same[first last]]]].
 pose proof(orec_returns_graph f a (f a) answer (bounded_returns first))as actual.
 pose proof(graph_functional _ _ _ _ actual known)as equal. subst answer.
 exists m;split;[lia|exact last].
Qed.
Lemma tail_bounded n a result :
 bounded n (o_rec a o_ret) result -> bounded n (f a) result.
Proof.
 intro execution. apply bounded_call_inv in execution as[m[value[same[first last]]]].
 apply bounded_returns in last. apply orec_returns_ret_inv in last. subst value.
 eapply bounded_mono;[exact first|lia].
Qed.
(** A bound for the root supplies strictly smaller bounds for recursive calls. *)
Lemma bounded_replay (g:forall a,orec A B(B a)) limit
 (calls:forall a value n,n<limit -> bounded n (f a) value -> graph g a value)
 C n (tree:orec A B C) result :
 bounded n tree result -> n<=limit -> orec_returns g tree result.
Proof.
 intro execution;induction execution;intro smaller.
 - constructor.
 - econstructor. now apply IHexecution.
 - econstructor.
   + eapply (calls a value n);[lia|exact execution1].
   + apply IHexecution2;lia.
Qed.
End Bounds.
