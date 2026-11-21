(* Distributed under the terms of the MIT license. *)
(** Separate machine syntax for pending eliminations.  Traversing a spine moves
    closures onto frames; it does not evaluate arguments, instantiate bodies,
    or materialize a source term.  Raw applications and [mkApps] frames stay
    distinct even on malformed/empty spines.  Cases/fixpoints remain at the
    existing reference boundary in this stage. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateClosureSyntax
 TemplateClosureMachine TemplateConversionPartial TemplateConversionTwoContexts.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import List ssreflect.
Import ListNotations.

Module TemplateClosureStack.
Import TemplateClosure.

Inductive frame :=
| arguments (flatten : bool) (values : list closure)
| projection (field : Kernames.projection).
Definition stack := list frame.
Record state := State { focus : closure; pending : stack }.

Definition frame_readback t f :=
 match f with
 | arguments flatten args =>
   if flatten then Ast.mkApps t (map readback args) else tApp t (map readback args)
 | projection p => tProj p t
 end.
Fixpoint stack_readback t frames :=
 match frames with
 | [] => t
 | frame::rest => stack_readback (frame_readback t frame) rest
 end.
Definition state_readback s := stack_readback (readback s.(focus)) s.(pending).

Definition frame_closure c f :=
 match f with
 | arguments flatten args => if flatten then applied c args else raw_applied c args
 | projection p => projected p c
 end.
Fixpoint plug c frames :=
 match frames with
 | [] => c
 | frame::rest => plug (frame_closure c frame) rest
 end.
Lemma frame_exact c f : readback (frame_closure c f) = frame_readback (readback c) f.
Proof. destruct f; cbn; [destruct flatten|]; reflexivity. Qed.
Theorem plug_exact c frames : readback (plug c frames) = stack_readback (readback c) frames.
Proof.
 induction frames as [|frame rest IH] in c |- *; cbn; [reflexivity|].
 rewrite IH frame_exact. reflexivity.
Qed.
Lemma stack_append t first rest :
 stack_readback t (first++rest) = stack_readback (stack_readback t first) rest.
Proof. induction first in t |- *; cbn; [reflexivity|apply IHfirst]. Qed.

(** Pure administrative movement; [expose] is structural in its suspension.
    A later evaluator must respect the distinction between raw and flattening
    argument frames before reducing a focused application. *)
Definition unload s : option state :=
 match expose s.(focus) with
 | redirect next => Some (State next s.(pending))
 | happ flatten fn args => Some (State fn (arguments flatten args::s.(pending)))
 | hproj p value => Some (State value (projection p::s.(pending)))
 | _ => None
 end.
Theorem unload_exact s next : unload s = Some next -> state_readback next = state_readback s.
Proof.
 destruct s as [c frames]. unfold unload; cbn.
 pose proof (expose_exact c) as same.
 destruct (expose c); try discriminate; intro moved; injection moved as <-;
   unfold state_readback; cbn [focus pending stack_readback frame_readback];
   rewrite <- same; reflexivity.
Qed.

Definition response (_ : state) := state.
Definition spine_step s : orec state response (response s) :=
 match unload s with
 | Some next => o_rec next o_ret
 | None => o_ret s
 end.
Definition spine_run s := computational_pfix spine_step s.

(** A finite spine traversal preserves the complete source term, not merely
    its weak-head normal form.  There is no execution fuel. *)
Definition call_continuation (tree : orec state response state) : state -> orec state response state :=
 match tree with o_rec _ next => next | _ => o_ret end.

Lemma spine_graph_exact s final :
 graph spine_step s final -> state_readback final = state_readback s.
Proof.
 assert (replay : forall root (tree : orec state response (response root)) value,
   orec_graph spine_step tree value ->
   forall initial, tree = spine_step initial -> state_readback value = state_readback initial).
 { intros root tree value traced. induction traced; intros initial same.
   - unfold spine_step in same. destruct (unload initial) as [next|] eqn:moved; [discriminate|].
     injection same as <-. reflexivity.
   - unfold spine_step in same. destruct (unload initial); discriminate.
   - unfold spine_step in same. destruct (unload initial) as [next|] eqn:moved; [|discriminate].
     pose proof (f_equal call_continuation same) as continued.
     cbn [call_continuation] in continued.
     injection same as named _. subst x k.
     apply orec_graph_returns in traced2. apply orec_returns_ret_inv in traced2. subst w.
     etransitivity; [apply IHtraced1; reflexivity|]. now apply unload_exact in moved. }
 intro execution. exact (replay s _ _ execution s eq_refl).
Qed.
Theorem spine_run_exact s final :
 spine_run s ↦ final -> state_readback final = state_readback s.
Proof.
 unfold spine_run. intro execution.
 apply (proj2 (computational_pfix_graph_iff _ _ _)) in execution.
 now apply spine_graph_exact in execution.
Qed.

Lemma spine_stop s : unload s = None -> spine_run s ↦ s.
Proof.
 intro stopped. apply (proj1 (computational_pfix_graph_iff _ _ _)).
 change (orec_graph spine_step (spine_step s) s).
 unfold spine_step at 2. rewrite stopped. exact (@ret_graph state response spine_step s s).
Qed.
Lemma spine_move s next final :
 unload s = Some next -> spine_run next ↦ final -> spine_run s ↦ final.
Proof.
 intros moved computed. apply (proj1 (computational_pfix_graph_iff _ _ _)).
 change (orec_graph spine_step (spine_step s) final).
 unfold spine_step at 2. rewrite moved.
 refine (@rec_graph state response spine_step s next (fun answer=>o_ret answer) final final _ _).
 - apply (proj2 (computational_pfix_graph_iff _ _ _)). exact computed.
 - exact (@ret_graph state response spine_step s final).
Qed.

(** Certified bridge to the preceding head machine.  This currently plugs
    pending frames back into closure syntax; full stack-local beta/projection
    execution and completeness remain separate work before deployment. *)
Lemma bind_observe {A B} (p : partial A) (k : A -> partial B) result :
 p_bind p k ↦ result -> exists a, p ↦ a /\ k a ↦ result.
Proof.
 destruct p as [D v]. intros [[ha hb] output]. exists (v ha). split.
 - split; [exact ha|]. intro h. exact (unique_value (guarded D v) h ha).
 - split; [exact hb|]. intro h.
   transitivity (value (k (v ha)) hb); [apply unique_value|].
   exact (output (ex_intro _ ha hb)).
Qed.

Definition run declarations universes context s :=
 p_bind (spine_run s) (fun final =>
   TemplateClosureMachine.run declarations universes context (plug final.(focus) final.(pending))).
Theorem run_sound declarations universes context s result :
 run declarations universes context s ↦ result ->
 template_split_run declarations universes (split_local (request_whnf context (state_readback s))) ↦ result.
Proof.
 unfold run. intro execution.
 apply bind_observe in execution as [final [traversed computed]].
 apply TemplateClosureMachine.run_sound in computed.
 unfold TemplateClosureMachine.reference_run, TemplateClosureMachine.query in computed.
 rewrite plug_exact in computed. change (template_split_run declarations universes
   (split_local (request_whnf context (state_readback final))) ↦ result) in computed.
 now rewrite (spine_run_exact _ _ traversed) in computed.
Qed.

End TemplateClosureStack.
