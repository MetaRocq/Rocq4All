(* Distributed under the terms of the MIT license. *)
(** The fresh grouped-recursion ensure path establishes reference arities from
    source naming checks. Cached and busy ensures still need a state invariant;
    this theorem deliberately makes no assertion about their initial headers. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanMutualTranslate LeanMutualResolve LeanMutualRecursorFrame LeanMutualRecursorReferences.
Import ListNotations.

Theorem mutual_fresh_recursors_ensure f resolved groups st n mask i r members first :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) n = IOk (SymR i r) ->
 mutual_group_for groups (xi_name i) = Some members ->
 nth_i members 0 = IOk first ->
 KernameSet.mem (kn n mask) (st_done st) = false ->
 KernameSet.mem (kn n mask) (st_busy st) = false ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)) _
 (mutual_ensure (symbol_table (List.rev (rs_decls resolved))) groups st n mask)
 (okQ (mutual_recursor_global_references mask (mutual_with_recs first (flat_map xi_recs members)))).
Proof.
 intros checked resolution symbol grouped head fresh idle bounded.
 assert (registered : In members groups).
 { unfold mutual_group_for in grouped. apply find_some in grouped. exact (proj1 grouped). }
 unfold mutual_ensure. rewrite symbol. cbn [mbind mlift orec_bind]. rewrite grouped,fresh.
 cbn [mbind mlift orec_bind]. rewrite head. cbn [mbind mlift orec_bind]. rewrite idle.
 destruct (universe_context (xrec_univs r) mask) as [[env uctx]|error|error] eqn:context;
 cbn [mbind mlift orec_bind owp okQ]; try exact I.
 eapply mutual_registered_recursors_reference_ready; eassumption.
Qed.

Lemma mutual_graph_owp f a (o : orec call cret (cret a)) v :
 orec_graph f o v -> forall Q,
 @owp (fun _ => True) (graph f) _ o Q -> Q v.
Proof.
 intro executed. induction executed; intros Q ready; cbn [owp] in ready.
 - exact ready.
 - apply IHexecuted,ready.
 - apply IHexecuted2. apply (proj2 ready). exact executed1.
Qed.

Theorem mutual_fresh_recursors_execution f resolved groups st n mask i r members first final :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) n = IOk (SymR i r) ->
 mutual_group_for groups (xi_name i) = Some members ->
 nth_i members 0 = IOk first ->
 KernameSet.mem (kn n mask) (st_done st) = false ->
 KernameSet.mem (kn n mask) (st_busy st) = false ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 translator_pfix (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
  (CEnsure st n mask) ↦ IOk final ->
 mutual_recursor_global_references mask (mutual_with_recs first (flat_map xi_recs members)) final.
Proof.
 intros checked resolution symbol grouped head fresh idle bounded executed.
 pose proof (translator_pfix_graph _ _ _ executed) as traced.
 eapply (mutual_graph_owp _ (CEnsure st n mask) _ _ traced
  (okQ (mutual_recursor_global_references mask (mutual_with_recs first (flat_map xi_recs members))))).
 eapply mutual_fresh_recursors_ensure; eassumption.
Qed.

Theorem mutual_cached_or_fresh_recursors_ensure f resolved groups st n mask i r members first :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) n = IOk (SymR i r) ->
 mutual_group_for groups (xi_name i) = Some members ->
 nth_i members 0 = IOk first ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 (KernameSet.mem (kn n mask) (st_done st) = true \/
  KernameSet.mem (kn n mask) (st_busy st) = true ->
  mutual_recursor_global_references mask (mutual_with_recs first (flat_map xi_recs members)) st) ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)) _
 (mutual_ensure (symbol_table (List.rev (rs_decls resolved))) groups st n mask)
 (okQ (mutual_recursor_global_references mask (mutual_with_recs first (flat_map xi_recs members)))).
Proof.
 intros checked resolution symbol grouped head bounded retained.
 assert (registered : In members groups).
 { unfold mutual_group_for in grouped. apply find_some in grouped. exact (proj1 grouped). }
 unfold mutual_ensure. rewrite symbol. cbn [mbind mlift orec_bind]. rewrite grouped.
 destruct (KernameSet.mem (kn n mask) (st_done st)) eqn:done.
 - cbn [mret owp okQ]. apply retained. now left.
 - cbn [mbind mlift orec_bind]. rewrite head. cbn [mbind mlift orec_bind].
   destruct (KernameSet.mem (kn n mask) (st_busy st)) eqn:busy.
   + destruct (KernameMap.mem (kn_rec n mask) (st_globals st)); cbn [mret mreject owp okQ];
       [apply retained; now right|exact I].
   + destruct (universe_context (xrec_univs r) mask) as [[env uctx]|error|error] eqn:context;
       cbn [mbind mlift orec_bind owp okQ]; try exact I.
     eapply mutual_registered_recursors_reference_ready; eassumption.
Qed.

Corollary mutual_recursors_ensure_execution f resolved groups st n mask i r members first final :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) n = IOk (SymR i r) ->
 mutual_group_for groups (xi_name i) = Some members ->
 nth_i members 0 = IOk first ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 (KernameSet.mem (kn n mask) (st_done st) = true \/
  KernameSet.mem (kn n mask) (st_busy st) = true ->
  mutual_recursor_global_references mask (mutual_with_recs first (flat_map xi_recs members)) st) ->
 translator_pfix (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
  (CEnsure st n mask) ↦ IOk final ->
 mutual_recursor_global_references mask (mutual_with_recs first (flat_map xi_recs members)) final.
Proof.
 intros checked resolution symbol grouped head bounded retained executed.
 pose proof (translator_pfix_graph _ _ _ executed) as traced.
 eapply (mutual_graph_owp _ (CEnsure st n mask) _ _ traced
  (okQ (mutual_recursor_global_references mask (mutual_with_recs first (flat_map xi_recs members))))).
 eapply mutual_cached_or_fresh_recursors_ensure; eassumption.
Qed.
