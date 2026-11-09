(* Distributed under the terms of the MIT license. *)
(** Completed-import availability for reachable specializations. Busy
    shortcuts are discharged through their completed enclosing execution. *)
From Stdlib Require Import List NArith.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import LeanAst LeanNorm LeanQuotient LeanTranslate LeanTranslateRun
 LeanMutualTranslate LeanMutualTranslateRun LeanMutualResolve LeanMutualDone LeanMutualBusy LeanMutualPending
 LeanMutualExecutionTrace LeanMutualTraceFlow LeanMutualRecursorEnsure
 LeanMutualRecursorAvailability LeanMutualRecursorMetadata LeanMutualConstantDone
 LeanMutualSourceConstants LeanNestedRecursorCompletion.
Import ListNotations.

Lemma constant_inactive_ensure_marked ds groups before c mask after :
 symbol_of (symbol_table ds) (xc_name c) = IOk (SymC c) ->
 KernameSet.mem (kn (xc_name c) mask) (st_busy before) = false ->
 graph (mutual_step (symbol_table ds) groups) (CEnsure before (xc_name c) mask) (IOk after) ->
 KernameSet.mem (kn (xc_name c) mask) (st_done after) = true.
Proof.
 intros found inactive executed.
 eapply (mutual_graph_owp _ (CEnsure before (xc_name c) mask) _ _ executed
   (okQ (fun state => KernameSet.mem (kn (xc_name c) mask) (st_done state) = true))).
 cbn [mutual_step]. unfold mutual_ensure. rewrite found. cbn [mlift mbind orec_bind].
 unfold step_nested_ensure. rewrite found. cbn [mlift mbind orec_bind].
 unfold step_ensure. destruct (KernameSet.mem (kn (xc_name c) mask) (st_done before)) eqn:cached;
 [apply owp_mret;exact cached|]. rewrite found. cbn [mlift mbind orec_bind symbol_univs]. rewrite inactive.
 destruct (universe_context (xc_univs c) mask) as [[env uctx]|error|error];
 cbn [mlift mbind orec_bind];try exact I.
 apply mutual_gwp_any_then. intros state.
 apply owp_mret. cbn [set_done st_done]. apply KernameSet.mem_spec,KernameSet.add_spec. now left.
Qed.

Theorem source_constant_reachable_import_completed source resolved groups watch mask before after final :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDConst watch) (List.rev (rs_decls resolved)) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) ->
 mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CEnsure before (xc_name watch) mask) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CEnsure before (xc_name watch) mask) (IOk after) ->
 ConstantCache.done_recorded (xc_name watch) mask (List.length (xc_univs watch))
   (ConstantCache.body_present (xc_body watch)) final.
Proof.
 intros checked resolution observed completed reached executed.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 assert (marked : KernameSet.mem (kn (xc_name watch) mask) (st_done final) = true).
 { destruct (KernameSet.mem (kn (xc_name watch) mask) (st_busy before)) eqn:active.
   - eapply mutual_completed_ensure_pending;[exact completed|exact reached| |].
     + apply mutual_pending_keys_spec. now left.
     + eapply mutual_import_idle;[exact completed|apply mutual_init_idle].
   - destruct (mutual_successful_ensure_symbol _ _ _ _ _ _ executed) as [symbol found].
     pose proof (constant_owned_symbol _ _ _ unique observed found) as ->.
     eapply mutual_completed_ensure_result_done;[exact completed|exact reached|exact executed|].
     eapply constant_inactive_ensure_marked;eassumption. }
 pose proof (ConstantCache.mutual_done_import _ _ (xc_name watch) mask
   (List.length (xc_univs watch)) (ConstantCache.body_present (xc_body watch)) final
   (constant_source_symbols _ _ _ unique observed)
   (constant_resolved_groups _ _ _ _ _ resolution unique observed) completed) as cache.
 exact (cache marked).
Qed.

Theorem source_recursor_reachable_import_completed source resolved groups owner r mask before after final :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 rec_in (List.rev (rs_decls resolved)) owner r ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) ->
 mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CEnsure before (xrec_name r) mask) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CEnsure before (xrec_name r) mask) (IOk after) ->
 exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record.
Proof.
 intros checked resolution observed bounded completed reached executed.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 assert (marked : KernameSet.mem (kn (xrec_name r) mask) (st_done final) = true).
 { destruct (KernameSet.mem (kn (xrec_name r) mask) (st_done before)) eqn:cached.
   - eapply mutual_completed_ensure_pending;[exact completed|exact reached| |].
     + apply mutual_pending_keys_spec. now right.
     + eapply mutual_import_idle;[exact completed|apply mutual_init_idle].
   - destruct (KernameSet.mem (kn (xrec_name r) mask) (st_busy before)) eqn:active.
     + eapply mutual_completed_ensure_pending;[exact completed|exact reached| |].
       * apply mutual_pending_keys_spec. now left.
       * eapply mutual_import_idle;[exact completed|apply mutual_init_idle].
     + destruct (mutual_successful_ensure_symbol _ _ _ _ _ _ executed) as [symbol found].
       pose proof (mutual_owned_recursor_symbol _ _ _ _ unique observed found) as ->.
       assert (marked_after : KernameSet.mem (kn (xrec_name r) mask) (st_done after) = true).
       { pose proof (mutual_graph_owp _ (CEnsure before (xrec_name r) mask) _ _ executed _
           (mutual_fresh_recursor_completion _ _ _ _ _ _ _ _ checked resolution found cached active bounded)) as done.
         exact (proj1 done). }
       eapply mutual_completed_ensure_result_done;[exact completed|exact reached|exact executed|exact marked_after]. }
 eapply mutual_resolved_done_records;[exact resolution|exact unique|exact completed|exact observed|exact bounded|exact marked].
Qed.
