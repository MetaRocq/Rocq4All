(* Distributed under the terms of the MIT license. *)
(** Compositional state effects with the observations of recursive calls
    retained. Callback summaries are interpreted separately from the caller's
    continuation, so completed traces can later discharge those summaries. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import LeanAst LeanNorm LeanQuotient LeanTranslate LeanTranslateRun
 LeanMutualTranslate LeanMutualBusy LeanMutualPending LeanMutualExecutionTrace.
Import ListNotations.
Local Open Scope ires_scope.

Definition mutual_state_progress before after := mutual_pending (mutual_pending_keys before) after.
Definition mutual_event_state (event : mutual_call_event) (st : istate) : Prop :=
 match event with
 | MutualCallEvent (CTranslate before _ _) response =>
     st = before \/ exists t after, response = IOk (t,after) /\ st = after
 | MutualCallEvent (CEnsure before _ _) response
 | MutualCallEvent (CImport before _) response =>
     st = before \/ exists after, response = IOk after /\ st = after
 | _ => False
 end.
Definition mutual_events_progress events after :=
 forall event, In event events -> forall before,
 mutual_event_state event before -> mutual_state_progress before after.
Lemma mutual_state_progress_refl st : mutual_state_progress st st.
Proof. apply mutual_pending_refl. Qed.
Lemma mutual_state_progress_trans before middle after :
 mutual_state_progress before middle -> mutual_state_progress middle after ->
 mutual_state_progress before after.
Proof. apply mutual_pending_trans. Qed.
Lemma mutual_events_progress_frame events before after :
 mutual_events_progress events before -> mutual_state_progress before after ->
 mutual_events_progress events after.
Proof. intros recorded grown event present input observed.
 eapply mutual_state_progress_trans;[eapply recorded;eassumption|exact grown]. Qed.
Lemma mutual_events_progress_nil after : mutual_events_progress [] after.
Proof. intros event []. Qed.
Lemma mutual_events_progress_app first second after :
 mutual_events_progress (first ++ second) after <->
 mutual_events_progress first after /\ mutual_events_progress second after.
Proof.
 split.
 - intros all. split;intros event present before observed; eapply all;
   [apply in_or_app;now left|exact observed|apply in_or_app;now right|exact observed].
 - intros [left right] event present before observed.
   apply in_app_iff in present. destruct present as [present|present];
   [eapply left|eapply right];eassumption.
Qed.

Section Body.
Variable post : forall request : call, cret request -> list mutual_call_event -> Prop.
Inductive mutual_body_trace {A : Type} : orec call cret A -> A -> list mutual_call_event -> Prop :=
 | MutualBodyReturn : forall (value : A), mutual_body_trace (o_ret value) value []
 | MutualBodyGuard : forall (guard : hProp) (next : guard -> orec call cret A)
     (evidence : guard) result events,
     mutual_body_trace (next evidence) result events ->
     mutual_body_trace (o_grd guard next) result events
 | MutualBodyCall : forall request (next : cret request -> orec call cret A)
     response result called remaining,
     post request response called ->
     mutual_body_trace (next response) result remaining ->
     mutual_body_trace (o_rec request next) result
       (MutualCallEvent request response :: called ++ remaining).

Lemma mutual_body_trace_view {A} operation (result : A) events :
 mutual_body_trace operation result events ->
 match operation with
 | o_ret value => result = value /\ events = []
 | o_grd guard next => exists evidence, mutual_body_trace (next evidence) result events
 | o_rec request next => exists response called remaining,
     post request response called /\ mutual_body_trace (next response) result remaining /\
     events = MutualCallEvent request response :: called ++ remaining
 end.
Proof. intros traced. destruct traced;cbn;eauto 8. Qed.

Lemma mutual_body_trace_bind A B (operation : orec call cret A)
 (next : A -> orec call cret B) result events :
 mutual_body_trace (orec_bind operation next) result events ->
 exists middle called remaining,
   mutual_body_trace operation middle called /\
   mutual_body_trace (next middle) result remaining /\ events = called ++ remaining.
Proof.
 revert result events. induction operation as [value|guard continuation IH|request continuation IH];
 cbn [orec_bind];intros result events traced.
 - exists value,[],events. split;[constructor|]. now split.
 - apply mutual_body_trace_view in traced. destruct traced as [evidence traced].
   destruct (IH evidence _ _ traced) as [middle [called [remaining [first [second same]]]]].
   exists middle,called,remaining. split;[econstructor;exact first|]. now split.
 - apply mutual_body_trace_view in traced.
   destruct traced as [response [called [remaining [summary [traced same]]]]].
   destruct (IH response _ _ traced) as [middle [first [second [initial [last split_events]]]]].
   exists middle,(MutualCallEvent request response :: called ++ first),second.
   split;[econstructor;eassumption|]. split;[exact last|].
   subst events remaining. cbn. now rewrite app_assoc.
Qed.

Definition mutual_flow {A} before (operation : M A) (output : A -> istate) :=
 forall result events, mutual_body_trace operation (IOk result) events ->
 mutual_state_progress before (output result) /\ mutual_events_progress events (output result).

Lemma mutual_flow_return {A} before (value : A) output :
 mutual_state_progress before (output value) -> mutual_flow before (mret value) output.
Proof. intros grown result events traced. apply mutual_body_trace_view in traced.
 destruct traced as [same ->]. injection same as same. subst result.
 split;[exact grown|apply mutual_events_progress_nil]. Qed.
Lemma mutual_flow_reject {A} before error (output : A -> istate) :
 mutual_flow before (mreject error) output.
Proof. intros result events traced. apply mutual_body_trace_view in traced. destruct traced as [same _]. discriminate. Qed.
Lemma mutual_flow_decline {A} before error (output : A -> istate) :
 mutual_flow before (mdecline error) output.
Proof. intros result events traced. apply mutual_body_trace_view in traced. destruct traced as [same _]. discriminate. Qed.
Lemma mutual_flow_bind {A B} before (operation : M A) middle (next : A -> M B) output :
 mutual_flow before operation middle ->
 (forall value, mutual_flow (middle value) (next value) output) ->
 mutual_flow before (mbind operation next) output.
Proof.
 intros first second result events traced.
 destruct (mutual_body_trace_bind _ _ _ _ _ _ traced)
   as [[value|error|error] [called [remaining [initial [last same]]]]];
 cbn [mbind orec_bind] in last;try solve [apply mutual_body_trace_view in last;destruct last as [impossible _];discriminate].
 destruct (first _ _ initial) as [grown recorded].
 destruct (second value _ _ last) as [finished later]. subst events. split.
 - eapply mutual_state_progress_trans;eassumption.
 - apply mutual_events_progress_app. split;[|exact later].
   eapply mutual_events_progress_frame;eassumption.
Qed.
End Body.

Definition mutual_stateful_trace_summary request (output : answer request -> istate)
 (response : cret request) events :=
 okQ (fun value => mutual_events_progress (MutualCallEvent request response :: events) (output value)) response.
Definition mutual_pure_trace_summary request (response : cret request) events :=
 forall after, mutual_events_progress (MutualCallEvent request response :: events) after.
Definition mutual_call_trace_summary (request : call) : cret request -> list mutual_call_event -> Prop :=
 match request as request return cret request -> list mutual_call_event -> Prop with
 | CTranslate before env e => mutual_stateful_trace_summary (CTranslate before env e) (@snd _ istate)
 | CEnsure before name mask => mutual_stateful_trace_summary (CEnsure before name mask) (fun st => st)
 | CImport before source => mutual_stateful_trace_summary (CImport before source) (fun st => st)
 | CWhnf g t => mutual_pure_trace_summary (CWhnf g t)
 | CInfer g ctx t => mutual_pure_trace_summary (CInfer g ctx t)
 | CAnnotate g ctx t => mutual_pure_trace_summary (CAnnotate g ctx t)
 | CProject g ctx k t => mutual_pure_trace_summary (CProject g ctx k t)
 end.
Local Abbreviation flow := (mutual_flow mutual_call_trace_summary).
Local Abbreviation body_trace := (mutual_body_trace mutual_call_trace_summary).

Lemma mutual_flow_start {A} before middle (operation : M A) output :
 mutual_state_progress before middle -> flow middle operation output -> flow before operation output.
Proof. intros initial safe result events traced. destruct (safe _ _ traced) as [grown recorded].
 split;[eapply mutual_state_progress_trans;eassumption|exact recorded]. Qed.

Lemma mutual_pure_body_events A (operation : orec call cret A) :
 @owp pure_call (fun _ _ => True) _ operation (fun _ => True) ->
 forall result events, body_trace operation result events ->
 forall after, mutual_events_progress events after.
Proof.
 induction operation as [value|guard next IH|request next IH];cbn [owp];
 intros pure result events traced after;apply mutual_body_trace_view in traced.
 - destruct traced as [_ ->]. apply mutual_events_progress_nil.
 - destruct traced as [evidence traced]. eapply IH;[apply pure|eassumption].
 - destruct traced as [response [called [remaining [summary [traced ->]]]]].
   destruct pure as [requested rest].
   change (mutual_events_progress ((MutualCallEvent request response :: called) ++ remaining) after).
   apply mutual_events_progress_app. split.
   + destruct request;cbn [pure_call] in requested;try contradiction;exact (summary after).
   + eapply IH;[apply rest;exact I|eassumption].
Qed.

Lemma mutual_flow_pure_then {A B} before (operation : M A) (next : A -> M B) output :
 @owp pure_call (fun _ _ => True) _ operation (fun _ => True) ->
 (forall value, flow before (next value) output) ->
 flow before (mbind operation next) output.
Proof.
 intros pure continuation result events traced.
 destruct (mutual_body_trace_bind _ _ _ _ _ _ _ traced)
   as [[value|error|error] [called [remaining [initial [last same]]]]];
 cbn [mbind orec_bind] in last;try solve [apply mutual_body_trace_view in last;destruct last as [impossible _];discriminate].
 destruct (continuation value _ _ last) as [grown recorded]. subst events.
 split;[exact grown|]. apply mutual_events_progress_app. split;[|exact recorded].
 eapply mutual_pure_body_events;[exact pure|exact initial].
Qed.

Lemma mutual_flow_translate st env e : flow st (translate st env e) (@snd _ istate).
Proof.
 intros result events traced. apply mutual_body_trace_view in traced.
 destruct traced as [response [called [remaining [summary [returned ->]]]]].
 apply mutual_body_trace_view in returned. destruct returned as [<- ->].
 rewrite app_nil_r. split.
 - apply (summary (MutualCallEvent (CTranslate st env e) (IOk result)) (or_introl eq_refl) st).
   now left.
 - exact summary.
Qed.
Lemma mutual_flow_ensure st name mask : flow st (ensure st name mask) (fun st => st).
Proof.
 intros result events traced. apply mutual_body_trace_view in traced.
 destruct traced as [response [called [remaining [summary [returned ->]]]]].
 apply mutual_body_trace_view in returned. destruct returned as [<- ->].
 rewrite app_nil_r. split.
 - apply (summary (MutualCallEvent (CEnsure st name mask) (IOk result)) (or_introl eq_refl) st).
   now left.
 - exact summary.
Qed.

Lemma mutual_flow_pure_pre c : pure_call c -> pure_call c.
Proof. auto. Qed.
Ltac flow_pure :=
 eapply mutual_flow_pure_then;
 [owp_triv_pure mutual_flow_pure_pre|];let value := fresh "a" in intros value;
 try (lazymatch type of value with (_ * _)%type => destruct value end).
Ltac flow_fail := first [apply mutual_flow_reject|apply mutual_flow_decline].
Ltac flow_return := apply mutual_flow_return;apply mutual_state_progress_refl.

Lemma flow_translate_bind {A} st env e (k : _ -> M A) output :
 (forall t after, flow after (k (t,after)) output) ->
 flow st (mbind (translate st env e) k) output.
Proof. intros next. eapply mutual_flow_bind;[apply mutual_flow_translate|].
 intros [t after]. apply next. Qed.
Lemma flow_annotated st env e : flow st (translate_annotated st env e) (@snd _ istate).
Proof. unfold translate_annotated. apply flow_translate_bind. intros t after.
 flow_pure. flow_return. Qed.
Lemma flow_annotated_bind {A} st env e (k : _ -> M A) output :
 (forall t after, flow after (k (t,after)) output) ->
 flow st (mbind (translate_annotated st env e) k) output.
Proof. intros next. eapply mutual_flow_bind;[apply flow_annotated|].
 intros [t after]. apply next. Qed.
Lemma flow_ensure_bind {A} st name mask (k : istate -> M A) output :
 (forall after, flow after (k after) output) ->
 flow st (mbind (ensure st name mask) k) output.
Proof. intros next. eapply mutual_flow_bind;[apply mutual_flow_ensure|exact next]. Qed.
Lemma flow_smap {A B} (action : istate -> A -> M (B*istate)) st xs :
 (forall before x, In x xs -> flow before (action before x) (@snd _ istate)) ->
 flow st (smap action st xs) (@snd _ istate).
Proof.
 intros actions. induction xs as [|x xs IH] in st,actions |- *;cbn [smap];[flow_return|].
 eapply mutual_flow_bind;[apply actions;now left|]. intros [value after].
 eapply mutual_flow_bind;[apply IH;intros;apply actions;now right|].
 intros [values finished]. flow_return.
Qed.
Lemma flow_smap_bind {A B C} (action : istate -> A -> M (B*istate)) st xs
 (next : list B * istate -> M C) output :
 (forall before x, In x xs -> flow before (action before x) (@snd _ istate)) ->
 (forall values after, flow after (next (values,after)) output) ->
 flow st (mbind (smap action st xs) next) output.
Proof. intros actions continuation. eapply mutual_flow_bind;[now apply flow_smap|].
 intros [values after]. apply continuation. Qed.
Lemma flow_smap2 {A B C} (action : istate -> A -> B -> M (C*istate)) st xs ys :
 (forall before x y, In x xs -> flow before (action before x y) (@snd _ istate)) ->
 flow st (smap2 action st xs ys) (@snd _ istate).
Proof.
 intros actions. induction xs as [|x xs IH] in st,ys,actions |- *;destruct ys;
 cbn [smap2];try flow_fail;[flow_return|].
 eapply mutual_flow_bind;[apply actions;now left|]. intros [value after].
 eapply mutual_flow_bind;[apply IH;intros;apply actions;now right|].
 intros [values finished]. flow_return.
Qed.
Lemma flow_smap2_bind {A B C D} (action : istate -> A -> B -> M (C*istate)) st xs ys
 (next : list C * istate -> M D) output :
 (forall before x y, In x xs -> flow before (action before x y) (@snd _ istate)) ->
 (forall values after, flow after (next (values,after)) output) ->
 flow st (mbind (smap2 action st xs ys) next) output.
Proof. intros actions continuation. eapply mutual_flow_bind;[now apply flow_smap2|].
 intros [values after]. apply continuation. Qed.

Lemma flow_reference syms st name us : flow st (reference syms st name us) (@snd _ istate).
Proof. unfold reference. flow_pure. destruct Nat.ltb;[flow_fail|].
 destruct negb;[flow_fail|]. flow_pure.
 apply flow_ensure_bind. intros after. flow_return. Qed.
Lemma flow_reference_bind {A} syms st name us (next : _ -> M A) output :
 (forall t after, flow after (next (t,after)) output) ->
 flow st (mbind (reference syms st name us) next) output.
Proof. intros continuation. eapply mutual_flow_bind;[apply flow_reference|].
 intros [t after]. apply continuation. Qed.
Lemma flow_translate_step syms st env e : flow st (step_translate syms st env e) (@snd _ istate).
Proof.
 destruct e;cbn [step_translate].
 - flow_return.
 - flow_pure. flow_return.
 - flow_pure. apply flow_reference.
 - apply flow_translate_bind. intros t st1. apply flow_translate_bind. intros u st2. flow_return.
 - apply flow_translate_bind. intros t st1. apply flow_translate_bind. intros u st2. flow_return.
 - apply flow_translate_bind. intros t st1. apply flow_translate_bind. intros u st2. flow_return.
 - apply flow_translate_bind. intros t st1. apply flow_translate_bind. intros u st2.
   apply flow_translate_bind. intros b st3. flow_return.
 - apply flow_translate_bind. intros t st1. flow_return.
 - destruct (parse_decimal s) as [n|];[|flow_fail].
   destruct N.ltb;[flow_fail|].
   apply flow_reference_bind. intros z st1. apply flow_reference_bind. intros succ st2. flow_return.
 - flow_fail.
Qed.

Lemma flow_constant st env uctx mask name c : flow st (build_constant st env uctx mask name c) (fun st => st).
Proof.
 unfold build_constant. apply flow_annotated_bind. intros ty st1.
 eapply mutual_flow_pure_then;[destruct (xc_theorem c);owp_triv_pure mutual_flow_pure_pre|].
 intros _. eapply mutual_flow_bind with (middle := @snd _ istate).
 - destruct (xc_body c);[apply flow_annotated_bind;intros b st2;flow_return|flow_return].
 - intros [body st2]. flow_pure. apply mutual_flow_return.
   apply mutual_pending_push;[apply mutual_pending_refl|exact I].
Qed.

Lemma flow_ctor env uctx mask key nparams params st c :
 flow st (build_ctor env uctx mask key nparams params st c) (@snd _ istate).
Proof.
 unfold build_ctor. apply flow_annotated_bind. intros ty st1.
 destruct negb;[flow_fail|].
 eapply mutual_flow_bind with (middle := fun st => st).
 - destruct existsb;[|flow_return]. flow_pure. flow_pure. flow_pure. flow_pure.
   apply mutual_flow_return. apply mutual_pending_push;[apply mutual_pending_refl|exact I].
 - intros st2. flow_pure. destruct (products a) as [decls result].
   flow_pure. destruct negb;[flow_fail|]. destruct (deapp result) as [head args].
   eapply mutual_flow_pure_then.
   + destruct head;try exact I. destruct eq_inductive;exact I.
   + intros _. flow_pure. flow_return.
Qed.

Lemma flow_indexed_ctor env uctx mask owner member nparams params st c :
 flow st (mutual_build_ctor env uctx mask owner member nparams params st c) (@snd _ istate).
Proof.
 unfold mutual_build_ctor. apply flow_annotated_bind. intros ty st1.
 destruct negb;[flow_fail|].
 eapply mutual_flow_bind with (middle := fun st => st).
 - destruct existsb;[|flow_return]. flow_pure. flow_pure. flow_pure. flow_pure.
   apply mutual_flow_return. apply mutual_pending_push;[apply mutual_pending_refl|exact I].
 - intros st2. flow_pure. destruct (products a) as [decls result].
   flow_pure. destruct negb;[flow_fail|]. destruct (deapp result) as [head args].
   eapply mutual_flow_pure_then.
   + destruct head;try exact I. destruct eq_inductive;exact I.
   + intros _. flow_pure. flow_return.
Qed.

Lemma flow_arities st env first members :
 flow st (mutual_build_arities st env first members) (@snd _ istate).
Proof.
 unfold mutual_build_arities. apply flow_annotated_bind. intros ty st1.
 eapply flow_smap_bind.
 - intros st2 i member. cbn beta. destruct negb;[flow_fail|].
   apply flow_annotated_bind. intros ty' st3.
   destruct (products ty') as [decls result]. destruct negb;[flow_fail|].
   flow_pure. flow_pure. destruct result;try flow_fail. flow_return.
 - intros bodies st2. flow_return.
Qed.
Lemma flow_block st env uctx mask first members :
 flow st (mutual_build_inductive st env uctx mask first members) (fun st => st).
Proof.
 set (keys := map (fun i => kn (xi_name i) mask) members).
 unfold mutual_build_inductive. fold keys.
 eapply mutual_flow_bind with (middle := @snd _ istate).
 - eapply mutual_flow_start;[apply mutual_pending_allowed;apply mutual_pending_refl|apply flow_arities].
 - intros [[bodies params] st1].
   eapply mutual_flow_start;[apply mutual_pending_add;[apply mutual_pending_refl|exact I]|].
   eapply flow_smap2_bind.
   + intros st2 [j i] body member. cbn beta. eapply flow_smap_bind.
     * intros st3 c present. apply flow_indexed_ctor.
     * intros ctors st3. flow_return.
   + intros finished st2. destruct negb;[flow_fail|].
     apply mutual_flow_return.
     match goal with |- mutual_state_progress _ (set_done (set_busy ?state _) _) =>
       eapply (mutual_pending_finish _ state keys) end.
     * intros key member. apply in_or_app. now left.
     * apply mutual_pending_push;[apply mutual_pending_refl|exact I].
Qed.
Lemma flow_inductive st env uctx mask i :
 flow st (build_inductive st env uctx mask i) (fun st => st).
Proof.
 unfold build_inductive. apply flow_annotated_bind. intros ty st1.
 destruct (products ty) as [decls result]. destruct negb;[flow_fail|].
 eapply mutual_flow_pure_then;[destruct result;exact I|]. intros s.
 flow_pure. flow_pure.
 eapply mutual_flow_start;[apply mutual_pending_add;[apply mutual_pending_refl|exact I]|].
 eapply flow_smap_bind.
 - intros st2 c member. apply flow_ctor.
 - intros ctors st2. apply mutual_flow_return. apply mutual_pending_done_fold.
   apply mutual_pending_push;[apply mutual_pending_refl|exact I].
Qed.
Lemma flow_signature env uctx mask st r :
 flow st (nested_rec_signature env uctx mask st r) (@snd _ istate).
Proof.
 unfold nested_rec_signature. destruct negb;[flow_fail|].
 apply flow_annotated_bind. intros ty st1. flow_pure. apply mutual_flow_return.
 apply mutual_pending_add;[apply mutual_pending_refl|exact I].
Qed.
Lemma flow_rec_body i env st r ty :
 flow st (nested_rec_body i env st r ty) (@snd _ istate).
Proof.
 unfold nested_rec_body. destruct (products ty) as [decls result].
 destruct negb;[flow_fail|]. flow_pure. flow_pure.
 destruct (deapp a0) as [head args].
 eapply mutual_flow_pure_then;[destruct head;exact I|]. intros [ii iu].
 flow_pure. destruct orb;[flow_fail|].
 destruct (deapp result) as [motive ignored]. eapply flow_smap_bind.
 - intros st1 cd member. cbn beta. eapply mutual_flow_pure_then.
   + repeat match goal with |- context[match ?x with _ => _ end] => destruct x end;exact I.
   + intros rule. destruct negb;[flow_fail|].
     apply flow_translate_bind. intros rhs st2. flow_return.
 - intros branches st1. flow_pure. flow_return.
Qed.

Lemma flow_native_recursors st env uctx mask i :
 flow st (build_mutual_recursors st env uctx mask i) (fun st => st).
Proof.
 set (keys := map (fun r => kn (xrec_name r) mask)
 (List.app (filter (fun r => Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask)) (xi_recs i))
 (filter (fun r => negb (Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask))) (xi_recs i)))).
 unfold build_mutual_recursors. fold keys.
 eapply mutual_flow_start;[apply mutual_pending_allowed;apply mutual_pending_refl|].
 eapply flow_smap_bind.
 - intros st1 r member. apply flow_signature.
 - intros types st1. eapply flow_smap2_bind.
   + intros st2 r ty member. apply flow_rec_body.
   + intros bodies st2. flow_pure. destruct existsb;[flow_fail|].
     eapply flow_smap_bind.
     * intros st3 [j [key definition]] member. cbn beta. flow_pure. flow_pure.
       apply mutual_flow_return. apply mutual_pending_push;[apply mutual_pending_refl|exact I].
     * intros ignored st3. apply mutual_flow_return.
       apply (mutual_pending_finish _ st3 keys keys);[intros key present;exact present|apply mutual_pending_refl].
Qed.
Lemma flow_nested_recursors st env uctx mask i :
 flow st (build_nested_recursors st env uctx mask i) (fun st => st).
Proof.
 set (keys := map (fun r => kn (xrec_name r) mask)
 (List.app (filter (fun r => Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask)) (xi_recs i))
 (filter (fun r => negb (Kername.eqb (kn_rec (xrec_name r) mask) (kn_rec (nested_rec_name (xi_name i) 0) mask))) (xi_recs i)))).
 unfold build_nested_recursors. fold keys.
 eapply mutual_flow_start;[apply mutual_pending_allowed;apply mutual_pending_refl|].
 eapply flow_smap_bind.
 - intros st1 r member. apply flow_signature.
 - intros types st1. eapply flow_smap2_bind.
   + intros st2 r ty member. apply flow_rec_body.
   + intros bodies st2. flow_pure. destruct existsb;[flow_fail|].
     eapply flow_smap_bind.
     * intros st3 [key definition] member. cbn beta. flow_pure. flow_pure. flow_pure.
       apply mutual_flow_return. apply mutual_pending_push;[apply mutual_pending_refl|exact I].
     * intros ignored st3. apply mutual_flow_return.
       apply (mutual_pending_finish _ st3 keys keys);[intros key present;exact present|apply mutual_pending_refl].
Qed.
Lemma flow_recursor syms st env uctx mask i r :
 flow st (build_recursor syms st env uctx mask i r) (fun st => st).
Proof.
 unfold build_recursor. destruct orb;[flow_fail|]. flow_pure.
 apply flow_reference_bind. intros it st1.
 eapply mutual_flow_pure_then;[destruct it;exact I|]. intros [ii iu].
 flow_pure. apply flow_annotated_bind. intros ty st2.
 destruct (products ty) as [decls result]. destruct negb;[flow_fail|]. flow_pure.
 eapply mutual_flow_start;[apply mutual_pending_add;[apply mutual_pending_refl|exact I]|].
 eapply flow_smap2_bind.
 - intros st3 c cd member. cbn beta. eapply mutual_flow_pure_then.
   + repeat match goal with |- context[match ?x with _ => _ end] => destruct x end;exact I.
   + intros rule. destruct negb;[flow_fail|].
     apply flow_translate_bind. intros rhs st4. flow_return.
 - intros branches st3. flow_pure. flow_pure. flow_pure. apply mutual_flow_return.
   apply mutual_pending_push;[apply mutual_pending_refl|exact I].
Qed.
Lemma flow_references syms st refs : flow st (reference_all syms st refs) (fun st => st).
Proof.
 induction refs as [|[name us] refs IH] in st |- *;cbn [reference_all];[flow_return|].
 apply flow_reference_bind. intros t st1. apply IH.
Qed.
Lemma flow_quotient syms st env uctx mask q :
 flow st (build_quotient syms st env uctx mask q) (fun st => st).
Proof.
 unfold build_quotient. eapply mutual_flow_bind;[apply flow_references|]. intros st1.
 flow_pure. eapply mutual_flow_bind with (middle := @snd _ istate).
 - destruct N.eqb.
   + apply mutual_flow_return. apply mutual_pending_push;[apply mutual_pending_refl|exact I].
   + flow_pure. flow_pure. flow_pure. flow_pure.
     apply mutual_flow_return. apply mutual_pending_push;[apply mutual_pending_refl|exact I].
 - intros [uc st2]. apply flow_annotated_bind. intros claimed st3. flow_pure.
   apply mutual_flow_return. apply mutual_pending_push;[apply mutual_pending_refl|exact I].
Qed.
Lemma flow_ordinary_ensure syms st name mask : flow st (step_ensure syms st name mask) (fun st => st).
Proof.
 unfold step_ensure. destruct KernameSet.mem;[flow_return|].
 destruct (symbol_of syms name) as [sym|err|err];
 cbn [mlift mbind orec_bind];try flow_fail;try flow_fail.
 destruct sym;try apply mutual_flow_ensure.
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem;[flow_return|flow_fail]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end;cbn [mlift mbind orec_bind];try flow_fail;try flow_fail.
 all: eapply mutual_flow_bind with (middle := fun st => st);
 [eapply mutual_flow_start;
  [exact (mutual_pending_allowed _ st [kn name mask] (mutual_pending_refl st))|
   first [apply flow_constant|apply flow_inductive|apply flow_recursor|apply flow_quotient]]|
  intros st1;apply mutual_flow_return;
  exact (mutual_pending_finish _ st1 [kn name mask] [kn name mask] (fun k h => h) (mutual_pending_refl st1))].
Qed.
Lemma flow_nested_ensure syms st name mask : flow st (step_nested_ensure syms st name mask) (fun st => st).
Proof.
 unfold step_nested_ensure. destruct (symbol_of syms name) as [sym|err|err];try apply flow_ordinary_ensure.
 destruct sym;try apply flow_ordinary_ensure.
 destruct ordinary_inductive_recursors;[apply flow_ordinary_ensure|].
 destruct KernameSet.mem;[flow_return|]. destruct KernameSet.mem;
 [destruct KernameMap.mem;[flow_return|flow_fail]|].
 flow_pure. apply flow_nested_recursors.
Qed.
Lemma flow_grouped_ensure syms groups st name mask : flow st (mutual_ensure syms groups st name mask) (fun st => st).
Proof.
 unfold mutual_ensure. destruct (symbol_of syms name) as [sym|err|err];
 cbn [mlift mbind orec_bind];try flow_fail;try flow_fail.
 destruct sym;cbn beta iota zeta;try apply flow_nested_ensure;
 match goal with |- context[mutual_group_for groups ?name] =>
 destruct (mutual_group_for groups name) as [members|]
 end;try apply flow_nested_ensure.
 all: destruct KernameSet.mem;[flow_return|].
 all: destruct (nth_i members 0) as [first|err|err];
 cbn [mlift mbind orec_bind];try flow_fail;try flow_fail.
 all: destruct KernameSet.mem;
 [destruct KernameMap.mem;[flow_return|flow_fail]|].
 all: match goal with |- context[universe_context ?us ?m] =>
 destruct (universe_context us m) as [[env uc]|err|err]
 end;cbn [mlift mbind orec_bind];try flow_fail;try flow_fail.
 all: first [apply flow_native_recursors|apply flow_block].
Qed.
Lemma flow_mutual_reference syms groups st env name us :
 flow st (mutual_reference syms groups st env name us) (@snd _ istate).
Proof.
 unfold mutual_reference. flow_pure. destruct a;cbn beta iota zeta;try apply flow_translate_step;
 match goal with |- context[mutual_group_for ?gs ?key] =>destruct (mutual_group_for gs key) end;
 try apply flow_translate_step.
 all: flow_pure;flow_pure;flow_pure.
 all: match goal with |- context[if ?test then _ else _] =>destruct test end;[flow_fail|].
 all: flow_pure;apply flow_ensure_bind;intros st1;flow_return.
Qed.
Lemma flow_initial st name univs : flow st (initial st name univs) (fun st => st).
Proof. unfold initial. destruct Nat.ltb;[flow_fail|apply mutual_flow_ensure]. Qed.
Lemma flow_fold {A} (action : istate -> A -> M istate) xs st initial :
 (forall before x, flow before (action before x) (fun st => st)) ->
 flow st initial (fun st => st) ->
 flow st (fold_left (fun acc x => mbind acc (fun st => action st x)) xs initial) (fun st => st).
Proof.
 intros actions safe. induction xs as [|x xs IH] in initial,safe |- *;cbn [fold_left];auto.
 apply IH. eapply mutual_flow_bind;[exact safe|intros;apply actions].
Qed.
Lemma flow_import_step st ds : flow st (step_import st ds) (fun st => st).
Proof.
 induction ds as [|d ds IH] in st |- *;cbn [step_import];[flow_return|].
 destruct d;eapply mutual_flow_bind;
 [apply flow_initial|intros st1;apply IH|apply flow_initial|intros st1|
  apply flow_initial|intros st1;apply IH].
 eapply mutual_flow_bind;[apply flow_fold;[intros;apply flow_initial|flow_return]|].
 intros st2. apply IH.
Qed.

Lemma flow_translate_summary before env e operation :
 flow before operation (@snd _ istate) -> forall response events,
 body_trace operation response events ->
 mutual_call_trace_summary (CTranslate before env e) response events.
Proof.
 intros safe [result|error|error] events traced;cbn [mutual_call_trace_summary mutual_stateful_trace_summary okQ];try exact I.
 destruct (safe _ _ traced) as [grown recorded].
 intros event [<-|present] st observed;[|eapply recorded;eassumption].
 cbn [mutual_event_state] in observed.
 destruct observed as [->|[t [after [same ->]]]];[exact grown|].
 injection same as same. subst result. apply mutual_state_progress_refl.
Qed.
Lemma flow_ensure_summary before name mask operation :
 flow before operation (fun st => st) -> forall response events,
 body_trace operation response events ->
 mutual_call_trace_summary (CEnsure before name mask) response events.
Proof.
 intros safe [result|error|error] events traced;cbn [mutual_call_trace_summary mutual_stateful_trace_summary okQ];try exact I.
 destruct (safe _ _ traced) as [grown recorded].
 intros event [<-|present] st observed;[|eapply recorded;eassumption].
 cbn [mutual_event_state] in observed.
 destruct observed as [->|[after [same ->]]];[exact grown|].
 injection same as ->. apply mutual_state_progress_refl.
Qed.
Lemma flow_import_summary before source operation :
 flow before operation (fun st => st) -> forall response events,
 body_trace operation response events ->
 mutual_call_trace_summary (CImport before source) response events.
Proof.
 intros safe [result|error|error] events traced;cbn [mutual_call_trace_summary mutual_stateful_trace_summary okQ];try exact I.
 destruct (safe _ _ traced) as [grown recorded].
 intros event [<-|present] st observed;[|eapply recorded;eassumption].
 cbn [mutual_event_state] in observed.
 destruct observed as [->|[after [same ->]]];[exact grown|].
 injection same as ->. apply mutual_state_progress_refl.
Qed.

Theorem mutual_trace_summary_step syms groups request response events :
 body_trace (mutual_step syms groups request) response events ->
 mutual_call_trace_summary request response events.
Proof.
 destruct request;cbn [mutual_step step_nested step];intros traced.
 - intros after event [same|present] before observed.
   + subst event. cbn [mutual_event_state] in observed. contradiction.
   + eapply mutual_pure_body_events;[apply owp_whnf_any;exact mutual_flow_pure_pre|exact traced|exact present|exact observed].
 - intros after event [same|present] before observed.
   + subst event. cbn [mutual_event_state] in observed. contradiction.
   + eapply mutual_pure_body_events;[apply owp_infer_any;exact mutual_flow_pure_pre|exact traced|exact present|exact observed].
 - intros after event [same|present] before observed.
   + subst event. cbn [mutual_event_state] in observed. contradiction.
   + eapply mutual_pure_body_events;[apply owp_annotate_any;exact mutual_flow_pure_pre|exact traced|exact present|exact observed].
 - intros after event [same|present] before observed.
   + subst event. cbn [mutual_event_state] in observed. contradiction.
   + eapply mutual_pure_body_events;[apply owp_project_any;exact mutual_flow_pure_pre|exact traced|exact present|exact observed].
 - eapply flow_translate_summary;[|exact traced].
   destruct e;try apply flow_translate_step. apply flow_mutual_reference.
 - eapply flow_ensure_summary;[apply flow_grouped_ensure|exact traced].
 - eapply flow_import_summary;[apply flow_import_step|exact traced].
Qed.

Theorem mutual_execution_trace_body syms groups root operation response events :
 @mutual_execution_trace (mutual_step syms groups) root operation response events ->
 body_trace operation response events.
Proof.
 intros traced. induction traced.
 - constructor.
 - econstructor;eassumption.
 - econstructor;[eapply mutual_trace_summary_step;exact IHtraced1|exact IHtraced2].
Qed.

Theorem mutual_import_execution_progress ds groups source final events :
 @mutual_execution_trace (mutual_step (symbol_table ds) groups)
   (CImport st_init source) (mutual_step (symbol_table ds) groups (CImport st_init source))
   (IOk final) events ->
 mutual_events_progress events final.
Proof.
 intros traced. apply mutual_execution_trace_body in traced.
 pose proof (mutual_trace_summary_step _ _ (CImport st_init source) _ _ traced) as safe.
 intros event present before observed.
 apply (safe event (or_intror present) before observed).
Qed.

Theorem mutual_completed_ensure_pending ds groups source final before name mask key :
 graph (mutual_step (symbol_table ds) groups) (CImport st_init source) (IOk final) ->
 LeanMutualDone.mutual_call_prefix ds groups (CEnsure before name mask) _
   (mutual_step (symbol_table ds) groups (CImport st_init source)) ->
 KernameSet.mem key (mutual_pending_keys before) = true ->
 KernameSet.mem key (st_busy final) = false ->
 KernameSet.mem key (st_done final) = true.
Proof.
 intros executed reached pending inactive.
 destruct (mutual_graph_execution_trace _ _ _ _ executed) as [events traced].
 destruct (mutual_completed_prefix_event _ _ _ _ _ _ _ traced reached) as [response present].
 pose proof (mutual_import_execution_progress _ _ _ _ _ traced) as safe.
 apply (mutual_pending_settled before final key);[|now apply mutual_pending_keys_spec|exact inactive].
 apply (safe _ present before). now left.
Qed.

Theorem mutual_completed_ensure_progress ds groups source final before name mask after :
 graph (mutual_step (symbol_table ds) groups) (CImport st_init source) (IOk final) ->
 LeanMutualDone.mutual_call_prefix ds groups (CEnsure before name mask) _
   (mutual_step (symbol_table ds) groups (CImport st_init source)) ->
 graph (mutual_step (symbol_table ds) groups) (CEnsure before name mask) (IOk after) ->
 mutual_state_progress before final /\ mutual_state_progress after final.
Proof.
 intros completed reached executed.
 destruct (mutual_graph_execution_trace _ _ _ _ completed) as [events traced].
 destruct (mutual_completed_prefix_event _ _ _ _ _ _ _ traced reached) as [response present].
 assert (response = IOk after) as ->.
 { eapply graph_functional;[eapply mutual_execution_trace_event_graph;eassumption|exact executed]. }
 pose proof (mutual_import_execution_progress _ _ _ _ _ traced) as safe.
 split;apply (safe _ present).
 - now left.
 - right. exists after. now split.
Qed.

Theorem mutual_completed_ensure_result_done ds groups source final before name mask after key :
 graph (mutual_step (symbol_table ds) groups) (CImport st_init source) (IOk final) ->
 LeanMutualDone.mutual_call_prefix ds groups (CEnsure before name mask) _
   (mutual_step (symbol_table ds) groups (CImport st_init source)) ->
 graph (mutual_step (symbol_table ds) groups) (CEnsure before name mask) (IOk after) ->
 KernameSet.mem key (st_done after) = true ->
 KernameSet.mem key (st_done final) = true.
Proof.
 intros completed reached executed done.
 destruct (mutual_completed_ensure_progress _ _ _ _ _ _ _ _ completed reached executed) as [_ grown].
 eapply mutual_pending_settled;[exact grown|now right|].
 eapply mutual_import_idle;[exact completed|apply mutual_init_idle].
Qed.
