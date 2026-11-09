(* Distributed under the terms of the MIT license. *)
(** Completed operational traces. Unlike a prefix alone, a trace records the
    actual response of every call, including calls below recursive descent. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial PFix.
From MetaRocq.Export Require Import LeanAst LeanNorm LeanTranslate LeanTranslateRun
 LeanMutualTranslate LeanMutualDone.
Import ListNotations.

Inductive mutual_call_event : Type :=
 | MutualCallEvent (request : call) (response : cret request).

Section Trace.
Variable f : forall request : call, orec call cret (cret request).

Inductive mutual_execution_trace {a : call} :
 orec call cret (cret a) -> cret a -> list mutual_call_event -> Prop :=
 | MutualTraceReturn : forall value,
     mutual_execution_trace (o_ret value) value []
 | MutualTraceGuard : forall (guard : hProp) (next : guard -> orec call cret (cret a))
     (evidence : guard) result events,
     mutual_execution_trace (next evidence) result events ->
     mutual_execution_trace (o_grd guard next) result events
 | MutualTraceCall : forall request (next : cret request -> orec call cret (cret a))
     response result called remaining,
     @mutual_execution_trace request (f request) response called ->
     mutual_execution_trace (next response) result remaining ->
     mutual_execution_trace (o_rec request next) result
       (MutualCallEvent request response :: called ++ remaining).

Lemma mutual_execution_trace_graph a operation result events :
 @mutual_execution_trace a operation result events ->
 orec_graph f operation result.
Proof.
 intro traced. induction traced;[constructor|econstructor;eassumption|].
 econstructor;eassumption.
Qed.

Lemma mutual_graph_execution_trace a operation result :
 orec_graph f (a:=a) operation result ->
 exists events, @mutual_execution_trace a operation result events.
Proof.
 intro executed. induction executed.
 - exists [];constructor.
 - destruct IHexecuted as [events traced]. exists events. econstructor;exact traced.
 - destruct IHexecuted1 as [called traced],IHexecuted2 as [remaining continued].
   exists (MutualCallEvent x v :: called ++ remaining). econstructor;eassumption.
Qed.

End Trace.

Section Prefix.
Variables (ds : list xdecl) (groups : list (list xind)).
Let f := mutual_step (symbol_table ds) groups.

(** A prefix of a completed run always has an actual recorded response.
    This includes prefixes descending through an unfinished recursive call. *)
Lemma mutual_call_prefix_view target A (operation : orec call cret A) :
 mutual_call_prefix ds groups target A operation ->
 match operation with
 | o_ret _ => False
 | o_grd guard next => exists evidence, mutual_call_prefix ds groups target A (next evidence)
 | o_rec request next => request = target \/
     (exists response, graph f request response /\
       mutual_call_prefix ds groups target A (next response)) \/
     mutual_call_prefix ds groups target (cret request) (f request)
 end.
Proof. intro reached. destruct reached;cbn; eauto 8. Qed.

Theorem mutual_completed_prefix_event target root operation result events :
 @mutual_execution_trace f root operation result events ->
 mutual_call_prefix ds groups target (cret root) operation ->
 exists response, In (MutualCallEvent target response) events.
Proof.
 intro traced. induction traced;intro reached;
 apply mutual_call_prefix_view in reached;cbn in reached.
 - contradiction.
 - destruct reached as [other reached].
   assert (evidence = other) as same by apply isprop. subst other.
   now apply IHtraced.
 - destruct reached as [same|[[actual [executed reached]]|reached]].
   + subst request. eexists. now left.
   + assert (response = actual) as same.
     { eapply graph_functional;[eapply mutual_execution_trace_graph;exact traced1|exact executed]. }
     subst actual. destruct (IHtraced2 reached) as [value present].
     exists value. right. apply in_or_app. now right.
   + destruct (IHtraced1 reached) as [value present].
     exists value. right. apply in_or_app. now left.
Qed.
End Prefix.

Lemma mutual_execution_trace_event_graph f root operation result events :
 @mutual_execution_trace f root operation result events ->
 forall request response, In (MutualCallEvent request response) events -> graph f request response.
Proof.
 intros traced. induction traced;intros wanted wanted_response present.
 - contradiction.
 - now apply IHtraced.
 - destruct present as [same|present].
   + inversion same;subst. eapply mutual_execution_trace_graph;exact traced1.
   + apply in_app_iff in present as [present|present];
     [eapply IHtraced1|eapply IHtraced2];exact present.
Qed.
