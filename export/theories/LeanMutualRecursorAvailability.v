(* Distributed under the terms of the MIT license. *)
(** Successful, reachable idle recursor requests: fresh and cached branches
    both return actual completed source-header records. This is not yet a
    whole-declaration/source-file equality theorem. *)
From Stdlib Require Import List NArith.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanBackInj LeanNorm LeanMutualTranslate LeanMutualTranslateRun LeanMutualResolve
 LeanMutualStateGrowth LeanMutualBusy LeanMutualRecursorEnsure LeanMutualRecursorMetadata
 LeanNestedRecursorCompletion LeanMutualDone.
Import ListNotations.

Lemma mutual_successful_ensure_symbol ds groups before name mask after :
 graph (mutual_step (symbol_table ds) groups) (CEnsure before name mask) (IOk after) ->
 exists symbol, symbol_of (symbol_table ds) name = IOk symbol.
Proof.
 intro executed. eapply (mutual_graph_owp _ (CEnsure before name mask) _ _ executed
  (okQ (fun _ => exists symbol, symbol_of (symbol_table ds) name = IOk symbol))).
 cbn [mutual_step]. unfold mutual_ensure.
 destruct (symbol_of (symbol_table ds) name) as [symbol|error|error] eqn:found;
 cbn [mlift mbind orec_bind];try exact I.
 eapply owp_mono;[|apply mutual_gwp_true].
 intros [final|error|error] ignored;cbn [okQ];try exact I. now exists symbol.
Qed.

Lemma mutual_owned_recursor_symbol ds owner r symbol :
 NoDup (map name_key (LeanNorm.all_names ds)) -> rec_in ds owner r ->
 symbol_of (symbol_table ds) (xrec_name r) = IOk symbol -> symbol = SymR owner r.
Proof.
 intros unique observed found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key (xrec_name r)) (symbol_table ds)) as [actual|] eqn:lookup;
 [|discriminate]. injection found as same. subst symbol.
 pose proof (symbol_table_find _ _ _ lookup) as owned.
 destruct actual as [c|i|i j|i other|q];cbn in owned.
 - destruct owned as [member same]. exfalso.
   exact (rec_not_decl ds unique owner r (XDConst c) observed member same).
 - destruct owned as [member same]. exfalso.
   exact (rec_not_decl ds unique owner r (XDInd i) observed member same).
 - destruct owned as [member [c [selected same]]]. exfalso.
   apply (rec_not_ctor ds unique owner r i c observed member);[eapply nth_error_In;exact selected|exact same].
 - destruct owned as [member [included same]].
   destruct (rec_same ds unique owner r i other observed (conj member included) same) as [-> ->]. reflexivity.
 - destruct owned as [member same]. exfalso.
   exact (rec_not_decl ds unique owner r (XDQuot q) observed member same).
Qed.

Theorem mutual_reachable_idle_recursor_completed f resolved groups before owner r mask after :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 rec_in (List.rev (rs_decls resolved)) owner r ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 mutual_call_prefix (List.rev (rs_decls resolved)) groups
  (CEnsure before (xrec_name r) mask) _
  (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
   (CImport st_init (List.rev (rs_decls resolved)))) ->
 mutual_idle before ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
  (CEnsure before (xrec_name r) mask) (IOk after) ->
 exists record, In record (st_decls after) /\ mutual_recursor_record_metadata mask r record.
Proof.
 intros checked resolution observed bounded reached idle executed.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 destruct (KernameSet.mem (kn (xrec_name r) mask) (st_done before)) eqn:done.
 - destruct (mutual_reachable_done_cache _ _ _ _ resolution unique reached
    before (xrec_name r) mask eq_refl owner r mask observed bounded done)
    as [record [present metadata]].
   exists record. split;[|exact metadata].
   destruct (mutual_ensure_state_growth _ _ _ _ _ _ executed) as [globals [prefix declarations]].
   rewrite declarations. apply in_or_app. now right.
 - destruct (mutual_successful_ensure_symbol _ _ _ _ _ _ executed) as [symbol found].
   pose proof (mutual_owned_recursor_symbol _ _ _ _ unique observed found) as ->.
   eapply (mutual_graph_owp _ (CEnsure before (xrec_name r) mask) _ _ executed
    (okQ (fun final => exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record))).
   eapply owp_mono.
   2: { eapply mutual_fresh_recursor_completion;
         [exact checked|exact resolution|exact found|exact done|apply idle|exact bounded]. }
   intros [final|error|error] progress;cbn [okQ] in *;try exact I. exact (proj2 progress).
Qed.

Lemma mutual_idle_recursor_completed_from_cache f resolved groups before owner r mask after :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 rec_in (List.rev (rs_decls resolved)) owner r ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 mutual_done (xrec_name r) mask (List.length (xrec_univs r)) before ->
 mutual_idle before ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
  (CEnsure before (xrec_name r) mask) (IOk after) ->
 exists record, In record (st_decls after) /\ mutual_recursor_record_metadata mask r record.
Proof.
 intros checked resolution observed bounded cache idle executed.
 destruct (KernameSet.mem (kn (xrec_name r) mask) (st_done before)) eqn:done.
 - destruct (cache done) as [record [present [key [c [body [decl [value arity]]]]]]].
   exists record. split.
   + destruct (mutual_ensure_state_growth _ _ _ _ _ _ executed) as [globals [prefix declarations]].
     rewrite declarations. apply in_or_app. now right.
   + split;[exact key|]. exists c,body. split;[exact decl|]. split;[exact value|].
     now rewrite (done_source_arity_bounded _ _ bounded) in arity.
 - pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
   destruct (mutual_successful_ensure_symbol _ _ _ _ _ _ executed) as [symbol found].
   pose proof (mutual_owned_recursor_symbol _ _ _ _ unique observed found) as ->.
   eapply (mutual_graph_owp _ (CEnsure before (xrec_name r) mask) _ _ executed
    (okQ (fun final => exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record))).
   eapply owp_mono.
   2: { eapply mutual_fresh_recursor_completion;
         [exact checked|exact resolution|exact found|exact done|apply idle|exact bounded]. }
   intros [final|error|error] progress;cbn [okQ] in *;try exact I. exact (proj2 progress).
Qed.
