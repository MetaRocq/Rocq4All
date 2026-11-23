(* Distributed under the terms of the MIT license. *)
(** Total request-tree execution with one global work counter. Guards decline;
    calls and continuations share the same counter, rather than resetting fuel. *)
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import MRNoConfusion.
Set Universe Polymorphism.
Module BoundedRequestMachine.
Section Machine.
Universes u v.
Constraint u < v.
Context {Q:Type@{u}}{R:Q->Type@{u}}(body:forall q,orec Q R(R q)).
Inductive stack(A:Type@{u}):Type@{u}->Type@{v}:=
 |halt:stack A A
 |next{X Y:Type@{u}}(k:X->orec Q R Y)(rest:stack A Y):stack A X.
Arguments halt{A}.
Arguments next{A X Y}_ _.
Inductive state(A:Type@{u}):Type@{v}:= | current (X:Type@{u})(tree:orec Q R X)(frames:stack A X).
Arguments current {A X} _ _.
Definition advance{A}(s:state A):option(A+state A).
Proof.
 destruct s as[X tree frames];destruct tree as[x|P k|q k].
 - destruct frames as[|X Y k rest].
   + exact(Some(inl x)).
   + exact(Some(inr(current(k x)rest))).
 - exact None.
 - exact(Some(inr(current(body q)(next k frames)))).
Defined.
Fixpoint run{A}work(s:state A):option A:=match work with
 |0=>None
 |S work=>match advance s with
   |Some(inl answer)=>Some answer
   |Some(inr following)=>run work following
   |None=>None end end.
(** The suspended state includes all pending call continuations. *)
Inductive progress(A:Type@{u}):Type@{v}:=
 |completed(answer:A)|pending(residual:state A)|guarded_stop(residual:state A).
Arguments completed{A}_ .
Arguments pending{A}_ .
Arguments guarded_stop{A}_ .
Fixpoint run_slice{A}work(s:state A):progress A:=match work with
 |0=>pending s
 |S work=>match advance s with
   |Some(inl answer)=>completed answer
   |Some(inr following)=>run_slice work following
   |None=>guarded_stop s end end.
Lemma slice_completed{A}work(s:state A)answer:
 run_slice work s=completed answer->run work s=Some answer.
Proof.
 induction work as[|work IH]in s|-*;[discriminate|].
 cbn[run_slice run];destruct(advance s)as[[value|following]|]eqn:moved;try discriminate.
 - intro found;injection found as <-;reflexivity.
 - apply IH.
Qed.
Fixpoint finishes{A X}(frames:stack A X)(value:X)(answer:A):Prop:=
 match frames in stack _ Y return Y->Prop with
 |halt=>fun value=>value=answer
 |next k rest=>fun value=>exists following,orec_returns body(k value)following/\finishes rest following answer
 end value.
Definition returns{A}(s:state A)(answer:A):Prop:=match s with
 |current tree frames=>exists value,orec_returns body tree value/\finishes frames value answer end.
Lemma advance_done{A}(s:state A)answer:advance s=Some(inl answer)->returns s answer.
Proof.
 destruct s as[X tree frames];destruct tree as[x|P k|q k];cbn[advance];try discriminate.
 destruct frames;cbn;try discriminate;intro same;injection same as <-.
 exists x;split;[constructor|reflexivity].
Qed.
Lemma advance_more{A}(s following:state A)answer:
 advance s=Some(inr following)->returns following answer->returns s answer.
Proof.
 destruct s as[X tree frames];destruct tree as[x|P k|q k];cbn[advance];try discriminate.
 - destruct frames as[|X Y k rest];cbn;try discriminate.
   intro same;injection same as <-;intros[value[called finished]].
   exists x;split;[constructor|exists value;split;assumption].
 - intro same;injection same as <-;intros[value[called finished]].
   destruct finished as[following[rest finished]].
   exists following;split;[econstructor;[apply orec_returns_graph;exact called|exact rest]|exact finished].
Qed.
Theorem run_sound{A}work(s:state A)answer:run work s=Some answer->returns s answer.
Proof.
 induction work as[|work IH]in s|-*;[discriminate|].
 cbn[run];destruct(advance s)as[[value|following]|]eqn:moved;try discriminate.
 - intro same;injection same as <-;now apply advance_done.
 - intro found;eapply advance_more;[exact moved|now apply IH].
Qed.
Definition execute work q:=run work(current(body q)halt).
Theorem execute_sound work q answer:execute work q=Some answer->graph body q answer.
Proof.
 intro found;apply run_sound in found;destruct found as[value[called finished]].
 cbn[finishes]in finished;subst;now apply orec_returns_graph.
Qed.
Section Models.
Context(P:forall q,R q->Prop).
Inductive models{X:Type@{u}}:orec Q R X->X->Prop:=
 |model_ret x:models(o_ret x)x
 |model_guard (H:hProp)(k:H->orec Q R X)h result:models(k h)result->models(o_grd H k)result
 |model_call q(k:R q->orec Q R X)value result:P q value->models(k value)result->models(o_rec q k)result.
Derive Signature for models.
Lemma models_ret{X:Type@{u}}(x result:X):models(o_ret x)result->x=result.
Proof. intro found;depelim found;reflexivity. Qed.
Lemma models_bind{X Y:Type@{u}}(tree:orec Q R X)(k:X->orec Q R Y)result:
 models(orec_bind tree k)result->exists value,models tree value/\models(k value)result.
Proof.
 induction tree as[value|H next IH|q next IH];cbn;intro found.
 - exists value;split;[constructor|exact found].
 - depelim found.
   destruct(IH _ found)as[item[first last]];exists item;split;[econstructor;exact first|exact last].
 - depelim found.
   destruct(IH _ found)as[item[first last]];exists item;split;[econstructor;eassumption|exact last].
Qed.
Context(step_sound:forall q result,models(body q)result->P q result).
Lemma graph_models q tree result:orec_graph(a:=q)body tree result->models tree result.
Proof.
 intro execution;induction execution.
 - constructor.
 - econstructor;exact IHexecution.
 - econstructor;[apply step_sound;exact IHexecution1|exact IHexecution2].
Qed.
Lemma returns_models{X:Type@{u}}(tree:orec Q R X)answer:
 orec_returns body tree answer->models tree answer.
Proof.
 intro execution;induction execution.
 - constructor.
 - econstructor;exact IHexecution.
 - econstructor;[apply step_sound;eapply graph_models;exact H|exact IHexecution].
Qed.
Theorem run_model{X:Type@{u}}work(tree:orec Q R X)answer:
 run work(current tree halt)=Some answer->models tree answer.
Proof.
 intro found;apply run_sound in found;destruct found as[value[called finished]].
 cbn[finishes]in finished;subst;now apply returns_models.
Qed.
Theorem execute_model work q answer:execute work q=Some answer->P q answer.
Proof. intro found;apply step_sound;eapply graph_models;now apply execute_sound in found. Qed.
End Models.
End Machine.
Arguments current {Q R A X} _ _.
Arguments halt {Q R A}.
Arguments next {Q R A X Y} _ _.
Arguments completed {Q R A} _.
Arguments pending {Q R A} _.
Arguments guarded_stop {Q R A} _.
End BoundedRequestMachine.
