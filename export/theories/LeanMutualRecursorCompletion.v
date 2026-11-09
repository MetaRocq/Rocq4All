(* Distributed under the terms of the MIT license. *)
(** The exact bookkeeping transition following actual native recursor emission.
    Newly marked group keys are backed by emitted records. Preserving that fact
    for arbitrary cached calls still requires the import-wide done invariant. *)
From Stdlib Require Import List NArith Bool Sorting.Permutation.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun LeanBack
 LeanMutualTranslate LeanMutualTranslateRun LeanMutualResolve LeanMutualRecursorMetadata LeanMutualRecursorFrame LeanMutualRecursorEnsure.
Import ListNotations.

Lemma mutual_done_fold keys bits key :
 KernameSet.mem key (fold_left (fun s k => KernameSet.add k s) keys bits) = true <->
 In key keys \/ KernameSet.mem key bits = true.
Proof.
 induction keys as [|head keys IH] in bits |- *; cbn [fold_left In].
 - tauto.
 - rewrite IH. rewrite !KernameSet.mem_spec,KernameSet.add_spec. cbn [In]. intuition congruence.
Qed.

Section Completion.
Variables (ds : list xdecl) (groups : list (list xind)).
Local Abbreviation gwp := (@owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups))).

Definition native_recursors_finished env uctx mask first final :=
 exists ordered bodies before emitted,
 ordered = (let main := kn_rec (nested_rec_name (xi_name first) 0) mask in
  List.app (filter (fun r => Kername.eqb (kn_rec (xrec_name r) mask) main) (xi_recs first))
    (filter (fun r => negb (Kername.eqb (kn_rec (xrec_name r) mask) main)) (xi_recs first))) /\
 Forall2 (fun r d => exists origin ty,
   mutual_rec_body_source ds groups env first origin r ty d) ordered bodies /\
 (let group := combine (map (fun r => kn_rec (xrec_name r) mask) ordered) bodies in
  native_emission_trace ds groups uctx group (combine (seq 0 (List.length group)) group) before emitted) /\
 final = set_done
   (set_busy emitted (fold_left (fun bits key => KernameSet.remove key bits)
      (map (fun r => kn (xrec_name r) mask) ordered) (st_busy emitted)))
   (fold_left (fun bits key => KernameSet.add key bits)
      (map (fun r => kn (xrec_name r) mask) ordered) (st_done emitted)).

Theorem mutual_build_recursors_finished st env uctx mask first :
 gwp (build_mutual_recursors st env uctx mask first)
 (okQ (native_recursors_finished env uctx mask first)).
Proof.
 unfold build_mutual_recursors. eapply mutual_gwp_bind.
 - apply mutual_gwp_smap with (R := fun (_ : xrec) (_ : term) => True).
   intros state r. eapply owp_mono; [|apply mutual_gwp_true].
   intros [result|error|error] ignored; exact I.
 - intros [types state1] typed. eapply mutual_gwp_bind.
   + eapply mutual_gwp_smap2 with (R := fun (_ : xrec) (_ : term) => True)
       (S := fun r d => exists origin ty, mutual_rec_body_source ds groups env first origin r ty d).
     * intros state r ty ignored. eapply owp_mono; [|apply mutual_nested_rec_body_source].
       intros [[d state2]|error|error] source; cbn [okQ]; try exact I.
       exists state,ty. exact source.
     * exact typed.
   + intros [bodies state2] related. cbv beta iota zeta in related |- *.
     apply mutual_gwp_any_then. intro own.
     destruct (existsb _ bodies); [cbn [mdecline owp okQ]; exact I|].
     eapply mutual_gwp_bind; [apply mutual_native_emission_source|].
     intros [values state3] emitted. apply owp_mret.
     eexists. exists bodies,state2,state3. split; [reflexivity|].
     split; [exact related|]. split; [exact emitted|reflexivity].
Qed.

Lemma mutual_native_emission_flags uctx group entries before final :
 native_emission_trace ds groups uctx group entries before final ->
 st_done final = st_done before /\ st_busy final = st_busy before.
Proof. intro trace. induction trace; [split; reflexivity|exact IHtrace]. Qed.

Lemma mutual_finished_done_history env uctx mask first final :
 native_recursors_finished env uctx mask first final ->
 exists before, forall key,
 KernameSet.mem key (st_done final) = true <->
 In key (map (fun r => kn (xrec_name r) mask) (xi_recs first)) \/
 KernameSet.mem key (st_done before) = true.
Proof.
 intros [ordered [bodies [before [emitted [order [related [trace ->]]]]]]].
 exists before. intro key. cbn [st_done set_done]. rewrite mutual_done_fold.
 pose proof (mutual_native_emission_flags _ _ _ _ _ trace) as [done busy]. rewrite done.
 assert (permutation : Permutation
   (map (fun r => kn (xrec_name r) mask) ordered)
   (map (fun r => kn (xrec_name r) mask) (xi_recs first))).
 { apply Permutation_map. rewrite order. apply mutual_partition_permutation. }
 split; intros [member|old]; [left|now right|left|now right].
 - eapply Permutation_in; eassumption.
 - eapply Permutation_in; [apply Permutation_sym; exact permutation|exact member].
Qed.

Lemma mutual_finished_source env uctx mask first final :
 native_recursors_finished env uctx mask first final ->
 native_recursors_emitted ds groups env uctx mask first final.
Proof.
 intros [ordered [bodies [before [emitted [order [related [trace ->]]]]]]].
 exists ordered,bodies,before,emitted. split; [exact order|].
 split; [exact related|]. split; [exact trace|]. split; reflexivity.
Qed.

Lemma mutual_finished_group_done env uctx mask first final :
 native_recursors_finished env uctx mask first final ->
 forall r, In r (xi_recs first) ->
 KernameSet.mem (kn (xrec_name r) mask) (st_done final) = true.
Proof.
 intros [ordered [bodies [before [emitted [order [related [trace ->]]]]]]].
 intros r member. cbn [st_done set_done]. apply mutual_done_fold. left.
 apply (in_map (fun r => kn (xrec_name r) mask) ordered r).
 rewrite order. now apply mutual_partition_in.
Qed.

Definition mutual_completed_recursor_records mask first final :=
 forall r, In r (xi_recs first) ->
 KernameSet.mem (kn (xrec_name r) mask) (st_done final) = true /\
 exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record.

Theorem mutual_build_recursors_completed_records st env uctx mask first ns :
 universe_context ns mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length ns)) = 0%N ->
 gwp (build_mutual_recursors st env uctx mask first)
 (okQ (mutual_completed_recursor_records mask first)).
Proof.
 intros context bounded. eapply owp_mono.
 2: { apply mutual_owp_conjunction; [apply mutual_build_recursors_finished|apply mutual_native_signature_lengths]. }
 intros [final|error|error] hypotheses; cbn [okQ] in *; try exact I.
 destruct hypotheses as [finished sizes].
 pose proof (mutual_finished_source _ _ _ _ _ finished) as source.
 destruct (mutual_native_emitted_universe_metadata ds groups final env uctx mask first ns
   context bounded source sizes) as [ordered [records [prefix [emission [coverage headers]]]]].
 intros r member. split; [eapply mutual_finished_group_done; eassumption|].
 assert (present : In r ordered) by (now apply coverage).
 assert (chosen : exists record, In record records /\ mutual_recursor_record_metadata mask r record).
 { clear context bounded source sizes finished coverage member emission.
   induction headers as [|head record rest records header headers IH]; [contradiction|].
   destruct present as [<-|present].
   - exists record. split; [now left|exact header].
   - destruct (IH present) as [record' [included metadata]].
     exists record'. split; [now right|exact metadata]. }
 destruct chosen as [record [selected metadata]].
 exists record. split; [|exact metadata]. rewrite emission.
 apply in_or_app. left. now apply -> in_rev.
Qed.
End Completion.

(** The fresh dispatch supplies the actual context used by the producer. *)
Theorem mutual_fresh_recursors_completed ds groups st name mask i r members first :
 symbol_of (symbol_table ds) name = IOk (SymR i r) ->
 mutual_group_for groups (xi_name i) = Some members -> nth_i members 0 = IOk first ->
 KernameSet.mem (kn name mask) (st_done st) = false ->
 KernameSet.mem (kn name mask) (st_busy st) = false ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups)) _
 (mutual_ensure (symbol_table ds) groups st name mask)
 (okQ (mutual_completed_recursor_records mask (mutual_with_recs first (flat_map xi_recs members)))).
Proof.
 intros symbol grouped headed fresh idle bounded.
 unfold mutual_ensure. rewrite symbol. cbn [mbind mlift orec_bind]. rewrite grouped,fresh.
 cbn [mbind mlift orec_bind]. rewrite headed. cbn [mbind mlift orec_bind]. rewrite idle.
 destruct (universe_context (xrec_univs r) mask) as [[env uctx]|error|error] eqn:context;
 cbn [mbind mlift orec_bind owp okQ]; try exact I.
 eapply mutual_build_recursors_completed_records; eassumption.
Qed.

Theorem mutual_fresh_requested_completed f resolved groups st name mask i r members first :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk (SymR i r) ->
 mutual_group_for groups (xi_name i) = Some members -> nth_i members 0 = IOk first ->
 KernameSet.mem (kn name mask) (st_done st) = false ->
 KernameSet.mem (kn name mask) (st_busy st) = false ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)) _
 (mutual_ensure (symbol_table (List.rev (rs_decls resolved))) groups st name mask)
 (okQ (fun final => KernameSet.mem (kn name mask) (st_done final) = true /\
   exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record)).
Proof.
 intros checked resolution symbol grouped headed fresh idle bounded.
 destruct (mutual_resolved_symbol_recursors _ _ _ _ _ _ _ checked resolution symbol grouped)
  as [named member].
 eapply owp_mono. 2: { eapply mutual_fresh_recursors_completed; eassumption. }
 intros [final|error|error] completed; cbn [okQ] in *; try exact I.
 specialize (completed r member). now rewrite named in completed.
Qed.

Corollary mutual_fresh_requested_completed_graph f resolved groups st name mask i r members first final :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk (SymR i r) ->
 mutual_group_for groups (xi_name i) = Some members -> nth_i members 0 = IOk first ->
 KernameSet.mem (kn name mask) (st_done st) = false ->
 KernameSet.mem (kn name mask) (st_busy st) = false ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
  (CEnsure st name mask) (IOk final) ->
 KernameSet.mem (kn name mask) (st_done final) = true /\
 exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record.
Proof.
 intros checked resolution symbol grouped headed fresh idle bounded executed.
 eapply (mutual_graph_owp _ (CEnsure st name mask) _ _ executed
   (okQ (fun final => KernameSet.mem (kn name mask) (st_done final) = true /\
    exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record))).
 eapply mutual_fresh_requested_completed; eassumption.
Qed.
