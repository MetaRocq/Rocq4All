(* Distributed under the terms of the MIT license. *)
(** Grouped recursor reference contracts for actual ensure calls. Fresh calls
    establish every group header. Requested-header contracts also cover partially
    installed busy groups; present-header correctness and done-key availability
    remain explicit input invariants, not assumptions about all group members. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanMutualTranslate LeanMutualResolve LeanMutualRecursorFrame LeanMutualRecursorReferences LeanBack LeanBackInj.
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

(** A partially installed busy group need not have every signature yet.
    Only a present requested header is used by its cached return. *)
Definition mutual_recursors_present_headers mask first st : Prop :=
 forall r, In r (xi_recs first) ->
 KernameMap.mem (kn_rec (xrec_name r) mask) (st_globals st) = true ->
 forall G, bv_decls G = st_globals st ->
 univ_arity G false (kn_rec (xrec_name r) mask) mask = Some (List.length (xrec_univs r)).

Definition mutual_recursors_done_available mask first st : Prop :=
 forall r, In r (xi_recs first) ->
 KernameSet.mem (kn (xrec_name r) mask) (st_done st) = true ->
 KernameMap.mem (kn_rec (xrec_name r) mask) (st_globals st) = true.

Definition mutual_requested_recursor mask r st : Prop :=
 forall G, bv_decls G = st_globals st ->
 univ_arity G false (kn_rec (xrec_name r) mask) mask = Some (List.length (xrec_univs r)).

Lemma mutual_resolved_symbol_recursors f resolved groups n i r members :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) n = IOk (SymR i r) ->
 mutual_group_for groups (xi_name i) = Some members ->
 xrec_name r = n /\ In r (flat_map xi_recs members).
Proof.
 intros checked resolution symbol grouped.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 unfold symbol_of in symbol.
 destruct (KernameMap.find (name_key n) (symbol_table (List.rev (rs_decls resolved))))
  as [sym|] eqn:found; [|discriminate]. assert (same_symbol : sym = SymR i r) by congruence. subst sym.
 pose proof (symbol_table_find _ _ _ found) as [owned [rec_owned name]].
 apply name_key_inj in name. split; [now symmetry|].
 unfold mutual_group_for in grouped. apply List.find_some in grouped as [registered selected].
 apply existsb_exists in selected as [actual [present same_name]].
 apply LeanNorm.name_eqb_eq in same_name.
 assert (actual_owned : In (XDInd actual) (List.rev (rs_decls resolved))).
 { apply <- in_rev. rewrite List.rev_involutive.
   eapply mutual_resolved_group_member; eassumption. }
 assert (same : actual = i).
 { eapply (LeanTranslateRun.ind_names (List.rev (rs_decls resolved)) unique);
   [exact actual_owned|exact owned|]. now rewrite same_name. }
 subst actual. apply in_flat_map. exists i. auto.
Qed.

Theorem mutual_requested_recursors_ensure f resolved groups st n mask i r members first :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) n = IOk (SymR i r) ->
 mutual_group_for groups (xi_name i) = Some members -> nth_i members 0 = IOk first ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 mutual_recursors_present_headers mask (mutual_with_recs first (flat_map xi_recs members)) st ->
 mutual_recursors_done_available mask (mutual_with_recs first (flat_map xi_recs members)) st ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)) _
 (mutual_ensure (symbol_table (List.rev (rs_decls resolved))) groups st n mask)
 (okQ (mutual_requested_recursor mask r)).
Proof.
 intros checked resolution symbol grouped headed bounded present available.
 assert (registered : In members groups).
 { apply List.find_some in grouped. exact (proj1 grouped). }
 destruct (mutual_resolved_symbol_recursors _ _ _ _ _ _ _ checked resolution symbol grouped)
  as [named member].
 unfold mutual_ensure. rewrite symbol. cbn [mbind mlift orec_bind]. rewrite grouped. cbn [mutual_with_recs xi_recs] in present,available.
 destruct (KernameSet.mem (kn n mask) (st_done st)) eqn:done.
 - apply owp_mret. intros G env.
   apply (present r member); [apply available; [exact member|now rewrite named]|exact env].
 - rewrite headed. cbn beta.
   destruct (KernameSet.mem (kn n mask) (st_busy st)) eqn:busy.
   + destruct (KernameMap.mem (kn_rec n mask) (st_globals st)) eqn:installed; [|exact I].
     apply owp_mret. intros G env. apply (present r member); [now rewrite named|exact env].
   + unfold mlift,mbind. cbn [orec_bind].
     destruct (universe_context (xrec_univs r) mask) as [[env uctx]|err|err] eqn:context;
       cbn [owp okQ]; try exact I.
     eapply owp_mono.
     2: { eapply mutual_registered_recursors_reference_ready; eassumption. }
     intros [final|err|err] ready; cbn [okQ] in ready |- *; try exact I.
     intros G env'. exact (ready G env' r member).
Qed.

Corollary mutual_requested_recursors_execution f resolved groups st n mask i r members first final :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) n = IOk (SymR i r) ->
 mutual_group_for groups (xi_name i) = Some members -> nth_i members 0 = IOk first ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 mutual_recursors_present_headers mask (mutual_with_recs first (flat_map xi_recs members)) st ->
 mutual_recursors_done_available mask (mutual_with_recs first (flat_map xi_recs members)) st ->
 translator_pfix (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
    (CEnsure st n mask) ↦ IOk final ->
 mutual_requested_recursor mask r final.
Proof.
 intros checked resolution symbol grouped headed bounded present available executed.
 pose proof (translator_pfix_graph _ _ _ executed) as traced.
 eapply (mutual_graph_owp _ (CEnsure st n mask) _ _ traced
   (okQ (mutual_requested_recursor mask r))).
 eapply mutual_requested_recursors_ensure; eassumption.
Qed.
