(* Distributed under the terms of the MIT license. *)
(** Actual source traversal supplies completed records for every source recursor.
    The done invariant is propagated internally, not assumed at the output. *)
From Stdlib Require Import List NArith.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanNorm LeanMutualTranslate LeanMutualTranslateRun LeanMutualResolve
 LeanMutualStateGrowth LeanMutualBusy LeanMutualImportRequests LeanMutualRecursorEnsure
 LeanMutualRecursorMetadata LeanMutualDone LeanMutualRecursorAvailability.
Import ListNotations.

Section Completion.
Variables (source : lfile) (resolved : rstate) (groups : list (list xind)).
Hypothesis checked : mutual_source_names_unique source = true.
Hypothesis resolution : mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups).
Let ds := List.rev (rs_decls resolved).
Variables (owner : xind) (r : xrec).
Hypothesis observed : rec_in ds owner r.
Let watched := xrec_name r.
Let arity := List.length (xrec_univs r).
Local Abbreviation cache := (mutual_done watched 0 arity).
Local Abbreviation dwp := (@owp (mutual_done_pre watched 0 arity)
 (mutual_done_post ds groups watched 0 arity)).
Definition source_recursor_record st :=
 exists record, In record (st_decls st) /\ mutual_recursor_record_metadata 0 r record.
Definition source_recursor_covered st names := In watched names -> source_recursor_record st.

Lemma source_recursor_record_frame before after :
 mutual_growth_from before (st_globals after) (st_decls after) ->
 source_recursor_record before -> source_recursor_record after.
Proof.
 intros [keys [prefix declarations]] [record [present metadata]].
 exists record. split;[rewrite declarations;apply in_or_app;now right|exact metadata].
Qed.
Lemma source_recursor_initial st name universes : cache st -> mutual_idle st ->
 dwp (initial st name universes) (okQ (fun after =>
 cache after /\ mutual_idle after /\ mutual_growth_from st (st_globals after) (st_decls after) /\
 (name = watched -> source_recursor_record after))).
Proof.
 intros valid idle. unfold initial. destruct Nat.ltb;[exact I|]. unfold ensure.
 cbn [owp mutual_done_pre]. split;[exact valid|].
 intros [after|error|error] response;cbn [mutual_done_post okQ] in *;try exact I.
 destruct response as [executed valid_after]. split;[exact valid_after|].
 split;[eapply mutual_ensure_idle;eassumption|].
 split;[eapply mutual_ensure_state_growth;exact executed|]. intro same. subst name.
 eapply mutual_idle_recursor_completed_from_cache;
 [exact checked|exact resolution|exact observed|apply N.shiftr_0_l|exact valid|exact idle|exact executed].
Qed.
Lemma source_recursor_fold recursors action prior base :
 dwp action (okQ (fun st => cache st /\ mutual_idle st /\
  mutual_growth_from base (st_globals st) (st_decls st) /\ source_recursor_covered st prior)) ->
 dwp (fold_left (fun m rec => mbind m (fun st => initial st (xrec_name rec) (xrec_univs rec))) recursors action)
 (okQ (fun final => cache final /\ mutual_idle final /\
  mutual_growth_from base (st_globals final) (st_decls final) /\
  source_recursor_covered final (List.app prior (map xrec_name recursors)))).
Proof.
 induction recursors as [|rec rest IH] in action,prior |- *;intro ready;cbn [fold_left map].
 - now rewrite List.app_nil_r.
 - replace (List.app prior (xrec_name rec :: map xrec_name rest)) with
   (List.app (List.app prior [xrec_name rec]) (map xrec_name rest)) by (now rewrite <- List.app_assoc).
   apply IH. apply owp_mbind. eapply owp_mono;[|exact ready].
   intros [st|error|error] progress;cbn [okQ] in *;try exact I.
   destruct progress as [valid [idle [grown covered]]].
   eapply owp_mono;[|apply source_recursor_initial;[exact valid|exact idle]].
   intros [after|error|error] progress;cbn [okQ] in *;try exact I.
   destruct progress as [valid' [idle' [grown' now_ready]]].
   split;[exact valid'|]. split;[exact idle'|].
   split;[eapply mutual_growth_trans;eassumption|].
   intros member. apply in_app_or in member. destruct member as [earlier|[same|impossible]].
   + eapply source_recursor_record_frame;[exact grown'|now apply covered].
   + now apply now_ready.
   + contradiction.
Qed.

Theorem source_recursor_import_step declarations : forall st,
 cache st -> mutual_idle st ->
 dwp (step_import st declarations) (okQ (fun final =>
 cache final /\ mutual_idle final /\ mutual_growth_from st (st_globals final) (st_decls final) /\
 source_recursor_covered final (mutual_source_requests declarations))).
Proof.
 induction declarations as [|decl rest IH];intros st valid idle.
 - apply owp_mret. split;[exact valid|]. split;[exact idle|].
   split;[apply mutual_growth_seed|intros impossible;contradiction].
 - destruct decl as [c|i|q];cbn [step_import mutual_source_requests flat_map mutual_declaration_requests].
   all: apply owp_mbind; eapply owp_mono;[|apply source_recursor_initial;[exact valid|exact idle]].
   all: intros [after|error|error] progress;cbn [okQ] in *;try exact I.
   all: destruct progress as [valid' [idle' [grown initial_ready]]].
   2: { apply owp_mbind. eapply owp_mono.
        2: { apply (source_recursor_fold (xi_recs i) (mret after) [xi_name i] st).
             apply owp_mret. split;[exact valid'|]. split;[exact idle'|].
             split;[exact grown|]. intros [same|impossible];[now apply initial_ready|contradiction]. }
        intros [finished|error|error] progress;cbn [okQ] in *;try exact I.
        destruct progress as [valid'' [idle'' [grown' covered]]].
        eapply owp_mono;[|apply IH;[exact valid''|exact idle'']].
        intros [final|error|error] progress;cbn [okQ] in *;try exact I.
        destruct progress as [valid_final [idle_final [grown_final tail_ready]]].
        split;[exact valid_final|]. split;[exact idle_final|].
        split;[eapply mutual_growth_trans;eassumption|].
        intros member. apply in_app_or in member. destruct member as [earlier|later].
        - eapply source_recursor_record_frame;[exact grown_final|now apply covered].
        - now apply tail_ready. }
   all: eapply owp_mono;[|apply IH;[exact valid'|exact idle']].
   all: intros [final|error|error] progress;cbn [okQ] in *;try exact I.
   all: destruct progress as [valid_final [idle_final [grown_final tail_ready]]].
   all: split;[exact valid_final|];split;[exact idle_final|];split;[eapply mutual_growth_trans;eassumption|].
   all: intros [same|later];[eapply source_recursor_record_frame;[exact grown_final|now apply initial_ready]|now apply tail_ready].
Qed.

Lemma source_done_graph_wp a (operation : orec call cret (cret a)) value :
 orec_graph (mutual_step (symbol_table ds) groups) operation value ->
 forall Q, dwp operation Q -> Q value.
Proof.
 intro executed. induction executed;intros Q ready;cbn [owp] in ready.
 - exact ready.
 - apply IHexecuted,ready.
 - apply IHexecuted2. apply (proj2 ready).
   pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
   eapply mutual_done_graph;
    [exact (done_source_symbols ds unique owner r 0 observed)|
     exact (done_resolved_groups _ _ _ owner r 0 resolution unique observed)|
     exact executed1|exact (proj1 ready)].
Qed.

Theorem source_recursor_import_completed final :
 graph (mutual_step (symbol_table ds) groups) (CImport st_init ds) (IOk final) ->
 source_recursor_record final.
Proof.
 intro executed.
 assert (member : In watched (mutual_source_requests ds)).
 { destruct observed as [present included]. unfold mutual_source_requests.
   apply in_flat_map. exists (XDInd owner). split;[exact present|].
   cbn [mutual_declaration_requests]. right. now apply in_map. }
 assert (progress : cache final /\ mutual_idle final /\
  mutual_growth_from st_init (st_globals final) (st_decls final) /\
  source_recursor_covered final (mutual_source_requests ds)).
 { eapply (source_done_graph_wp _ _ _ executed
    (okQ (fun out => cache out /\ mutual_idle out /\
     mutual_growth_from st_init (st_globals out) (st_decls out) /\
     source_recursor_covered out (mutual_source_requests ds)))).
   apply source_recursor_import_step;[apply mutual_done_seed|apply mutual_init_idle]. }
 exact (proj2 (proj2 (proj2 progress)) member).
Qed.
End Completion.
