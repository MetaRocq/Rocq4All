(* Distributed under the terms of the MIT license. *)
(** Completed-record bookkeeping for ordinary and ordered nested recursors.
    Together with the native producer this covers all fresh recursor calls.
    Cached-state reachability remains a separate induction. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun LeanReadbackTerm LeanBack LeanBackInj
 LeanMutualTranslate LeanMutualTranslateRun LeanMutualResolve LeanMutualRecursorMetadata LeanMutualRecursorCompletion LeanMutualRecursorEnsure.
Import ListNotations.

Inductive nested_record_emission (uctx : universes_decl) :
 list (kername * def term) -> istate -> istate -> Prop :=
| nre_nil st : nested_record_emission uctx [] st st
| nre_cons key d entries st body s final :
 nested_record_emission uctx entries
  (push st key (Env.ConstantDecl
   {| Env.cst_type := dtype d; Env.cst_body := Some body; Env.cst_universes := uctx;
      Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None |})) final ->
 nested_record_emission uctx ((key,d)::entries) st final.

Lemma nested_record_emission_flags uctx entries before final :
 nested_record_emission uctx entries before final ->
 st_done final = st_done before /\ st_busy final = st_busy before.
Proof. intro emitted. induction emitted; [split;reflexivity|exact IHemitted]. Qed.

Lemma nested_record_emission_append uctx entries before middle :
 nested_record_emission uctx entries before middle ->
 forall rest final, nested_record_emission uctx rest middle final ->
 nested_record_emission uctx (List.app entries rest) before final.
Proof.
 intro prefix. induction prefix; intros rest after suffix; cbn; [exact suffix|].
 econstructor. now apply IHprefix.
Qed.

Section Emission.
Variables (ds : list xdecl) (groups : list (list xind)).
Local Abbreviation gwp := (@owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups))).

Lemma nested_record_emit_action uctx (body_of : kername * def term -> M term) st entry :
 gwp (mlet body := body_of entry in
      mlet body := annotate (st_globals st) [] body in
      mlet s := sort_of (st_globals st) [] (dtype (snd entry)) in
      mret (tt,push st (fst entry) (Env.ConstantDecl
       {| Env.cst_type := dtype (snd entry); Env.cst_body := Some body;
          Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s;
          Env.cst_quot := None |})))
 (okQ (fun p => nested_record_emission uctx [entry] st (snd p))).
Proof.
 apply mutual_gwp_any_then. intro body. apply mutual_gwp_any_then. intro annotated.
 apply mutual_gwp_any_then. intro s. apply owp_mret.
 destruct entry. cbn. econstructor. constructor.
Qed.

Lemma nested_record_emit_list uctx (action : istate -> kername * def term -> M (unit * istate))
 st entries :
 (forall state entry, gwp (action state entry)
   (okQ (fun p => nested_record_emission uctx [entry] state (snd p)))) ->
 gwp (smap action st entries)
 (okQ (fun p => nested_record_emission uctx entries st (snd p))).
Proof.
 intro one. induction entries as [|entry entries IH] in st |- *; cbn [smap].
 - apply owp_mret. constructor.
 - eapply mutual_gwp_bind; [apply one|].
   intros [value middle] first. eapply mutual_gwp_bind; [apply IH|].
   intros [values final] tail. apply owp_mret.
   change (nested_record_emission uctx (List.app [entry] entries) st final).
   eapply nested_record_emission_append; eassumption.
Qed.

Lemma nested_emitted_source_records (env : uenv) uctx mask ordered bodies before final :
 mutual_universe_arity uctx mask = List.length env ->
 Forall2 (fun r (_ : def term) => List.length (xrec_univs r) = List.length env) ordered bodies ->
 nested_record_emission uctx
  (combine (map (fun r => kn_rec (xrec_name r) mask) ordered) bodies) before final ->
 exists records,
 st_decls final = List.app (List.rev records) (st_decls before) /\
 Forall2 (mutual_recursor_record_metadata mask) ordered records.
Proof.
 intros arity related. induction related as [|r d rs bodies size related IH] in before,final |- *;
 cbn [map combine]; intro emitted; inversion emitted; subst.
 - exists []. split; [reflexivity|constructor].
 - match goal with tail : nested_record_emission _ _ _ final |- _ =>
    destruct (IH _ _ tail) as [records [declarations metadata]]
   end.
   eexists ((kn_rec (xrec_name r) mask,_)::records).
   split.
   + cbn [List.rev]. rewrite <- List.app_assoc. exact declarations.
   + constructor; [|exact metadata]. split; [reflexivity|].
     eexists. eexists. split; [reflexivity|]. split; [reflexivity|].
     change (mutual_universe_arity uctx mask = List.length (xrec_univs r)).
     congruence.
Qed.

Theorem nested_build_recursors_completed st env uctx mask first ns :
 universe_context ns mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length ns)) = 0%N ->
 gwp (build_nested_recursors st env uctx mask first)
 (okQ (mutual_completed_recursor_records mask first)).
Proof.
 intros context bounded. unfold build_nested_recursors.
 eapply mutual_gwp_bind.
 - apply mutual_gwp_smap with (R := fun r (_ : term) => List.length (xrec_univs r) = List.length env).
   intros state r. apply mutual_signature_universe_length.
 - intros [types state1] typed. eapply mutual_gwp_bind.
   + eapply mutual_gwp_smap2 with
      (R := fun r (_ : term) => List.length (xrec_univs r) = List.length env)
      (S := fun r (_ : def term) => List.length (xrec_univs r) = List.length env).
     * intros state r ty size. eapply owp_mono; [|apply mutual_gwp_true].
       intros [v|error|error] ignored; cbn [okQ]; auto.
     * exact typed.
   + intros [bodies state2] related. cbv beta iota zeta in related |- *.
     apply mutual_gwp_any_then. intro own. destruct existsb; [exact I|].
     eapply mutual_gwp_bind.
     * apply nested_record_emit_list. intros state [key d].
       apply mutual_gwp_any_then. intro body. apply mutual_gwp_any_then. intro annotated.
       apply mutual_gwp_any_then. intro s. apply owp_mret. econstructor. constructor.
     * intros [ignored state3] emitted. apply owp_mret. intros r member.
       assert (included : In r
        (List.app (filter (fun r => Kername.eqb (kn_rec (xrec_name r) mask)
                 (kn_rec (nested_rec_name (xi_name first) 0) mask)) (xi_recs first))
         (filter (fun r => negb (Kername.eqb (kn_rec (xrec_name r) mask)
                 (kn_rec (nested_rec_name (xi_name first) 0) mask))) (xi_recs first))))
        by (now apply mutual_partition_in).
       split.
       -- cbn [st_done set_done]. apply mutual_done_fold. left. apply (in_map (fun r => kn (xrec_name r) mask)). exact included.
       -- destruct (nested_emitted_source_records env uctx mask _ _ _ _
             (mutual_context_universe_arity _ _ _ _ context bounded) related emitted)
            as [records [declarations metadata]].
          cbn [snd] in declarations.
          assert (chosen : exists record, In record records /\ mutual_recursor_record_metadata mask r record).
          { clear context bounded related emitted member declarations typed.
            induction metadata; [contradiction|]. destruct included as [<-|included].
            - exists y. split; [now left|assumption].
            - destruct (IHmetadata included) as [record [present header]].
              exists record. split; [now right|assumption]. }
          destruct chosen as [record [present header]]. exists record. split; [|exact header].
          cbn [set_done set_busy st_decls]. rewrite declarations. apply in_or_app. left.
          now apply -> in_rev.
Qed.
Lemma recursor_context_arity r mask env uctx :
 universe_context (xrec_univs r) mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 mutual_universe_arity uctx mask = List.length (xrec_univs r).
Proof.
 intros context bounded. destruct (uctx_at _ _ _ _ context) as [constraints [-> [_ ->]]].
 unfold mutual_universe_arity. cbn [fst]. rewrite List.length_map. now apply arity_mask.
Qed.

Theorem ordinary_build_recursor_completed st env uctx mask first r :
 mutual_universe_arity uctx mask = List.length (xrec_univs r) ->
 gwp (build_recursor (symbol_table ds) st env uctx mask first r)
 (okQ (fun final => exists record, In record (st_decls final) /\
    mutual_recursor_record_metadata mask r record)).
Proof.
 intro arity. unfold build_recursor. destruct orb; [exact I|].
 apply mutual_gwp_any_then. intro ius.
 apply mutual_gwp_any_then. intros [it state1].
 apply mutual_gwp_any_then. intros [ii iu].
 apply mutual_gwp_any_then. intros [mb ib].
 apply mutual_gwp_any_then. intros [ty state2].
 destruct (products ty) as [decls result]. destruct negb; [exact I|].
 apply mutual_gwp_any_then. intro type_sort.
 apply mutual_gwp_any_then. intros [branches state3].
 apply mutual_gwp_any_then. intro raw_body.
 apply mutual_gwp_any_then. intro body.
 apply mutual_gwp_any_then. intro s. apply owp_mret.
 eexists. split; [cbn [push st_decls];now left|].
 split; [reflexivity|]. eexists. eexists. split; [reflexivity|].
 split; [reflexivity|exact arity].
Qed.
Lemma recursor_plain_universe_arity uctx mask :
 mutual_universe_arity (plain_universes uctx) mask = mutual_universe_arity uctx mask.
Proof. destruct uctx as [|[names constraints]]; reflexivity. Qed.

Theorem ordinary_fresh_recursor_completed st name mask first r :
 symbol_of (symbol_table ds) name = IOk (SymR first r) ->
 KernameSet.mem (kn name mask) (st_done st) = false ->
 KernameSet.mem (kn name mask) (st_busy st) = false ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 gwp (step_ensure (symbol_table ds) st name mask)
 (okQ (fun final => KernameSet.mem (kn name mask) (st_done final) = true /\
  exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record)).
Proof.
 intros symbol fresh idle bounded. unfold step_ensure. rewrite fresh,symbol.
 cbn [mbind mlift orec_bind]. rewrite idle. cbn [symbol_univs].
 destruct (universe_context (xrec_univs r) mask) as [[env uctx]|error|error] eqn:context;
 cbn [mbind mlift orec_bind owp okQ]; try exact I.
 eapply mutual_gwp_bind.
 - apply ordinary_build_recursor_completed.
   destruct (name_eqb name eq_name && N.eqb mask 0); [rewrite recursor_plain_universe_arity|];
   eapply recursor_context_arity; eassumption.
 - intros final completed. apply owp_mret. split; [|exact completed].
   cbn [set_done st_done]. apply KernameSet.mem_spec,KernameSet.add_spec. now left.
Qed.

Lemma nested_symbol_recursor name first r :
 symbol_of (symbol_table ds) name = IOk (SymR first r) ->
 xrec_name r = name /\ In r (xi_recs first).
Proof.
 unfold symbol_of. destruct (KernameMap.find (name_key name) (symbol_table ds)) as [sym|] eqn:found;
 [|discriminate]. intro result. assert (same : sym = SymR first r) by congruence. subst sym.
 destruct (symbol_table_find _ _ _ found) as [owned [member named]].
 apply name_key_inj in named. split; [now symmetry|exact member].
Qed.

Theorem nested_fresh_ensure_completed st name mask first r :
 symbol_of (symbol_table ds) name = IOk (SymR first r) ->
 mutual_group_for groups (xi_name first) = None ->
 KernameSet.mem (kn name mask) (st_done st) = false ->
 KernameSet.mem (kn name mask) (st_busy st) = false ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 gwp (mutual_ensure (symbol_table ds) groups st name mask)
 (okQ (fun final => KernameSet.mem (kn name mask) (st_done final) = true /\
  exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record)).
Proof.
 intros symbol ungrouped fresh idle bounded.
 destruct (nested_symbol_recursor _ _ _ symbol) as [named member].
 unfold mutual_ensure. rewrite symbol. cbn [mbind mlift orec_bind]. rewrite ungrouped.
 unfold step_nested_ensure. rewrite symbol.
 destruct (ordinary_inductive_recursors first).
 - eapply ordinary_fresh_recursor_completed; eassumption.
 - rewrite fresh,idle.
   destruct (universe_context (xrec_univs r) mask) as [[env uctx]|error|error] eqn:context;
    cbn [mbind mlift orec_bind owp okQ]; try exact I.
   eapply owp_mono. 2: { eapply nested_build_recursors_completed; eassumption. }
   intros [final|error|error] completed; cbn [okQ] in *; try exact I.
   specialize (completed r member). now rewrite named in completed.
Qed.
End Emission.

(** All three fresh producers: ordinary, ordered nested, and native mutual. *)
Theorem mutual_fresh_recursor_completion f resolved groups st name mask first r :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk (SymR first r) ->
 KernameSet.mem (kn name mask) (st_done st) = false ->
 KernameSet.mem (kn name mask) (st_busy st) = false ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)) _
 (mutual_ensure (symbol_table (List.rev (rs_decls resolved))) groups st name mask)
 (okQ (fun final => KernameSet.mem (kn name mask) (st_done final) = true /\
  exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record)).
Proof.
 intros checked resolution symbol fresh idle bounded.
 destruct (mutual_group_for groups (xi_name first)) as [members|] eqn:grouped.
 - destruct (nth_i members 0) as [owner|error|error] eqn:headed.
   + eapply mutual_fresh_requested_completed; eassumption.
   + unfold mutual_ensure. rewrite symbol. cbn [mbind mlift orec_bind]. rewrite grouped,fresh.
     cbn [mbind mlift orec_bind]. rewrite headed. exact I.
   + unfold mutual_ensure. rewrite symbol. cbn [mbind mlift orec_bind]. rewrite grouped,fresh.
     cbn [mbind mlift orec_bind]. rewrite headed. exact I.
 - eapply nested_fresh_ensure_completed; eassumption.
Qed.

Corollary mutual_fresh_recursor_completion_execution f resolved groups st name mask first r final :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk (SymR first r) ->
 KernameSet.mem (kn name mask) (st_done st) = false ->
 KernameSet.mem (kn name mask) (st_busy st) = false ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 translator_pfix (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
  (CEnsure st name mask) ↦ IOk final ->
 KernameSet.mem (kn name mask) (st_done final) = true /\
 exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record.
Proof.
 intros checked resolution symbol fresh idle bounded executed.
 pose proof (translator_pfix_graph _ _ _ executed) as traced.
 eapply (mutual_graph_owp _ (CEnsure st name mask) _ _ traced
  (okQ (fun final => KernameSet.mem (kn name mask) (st_done final) = true /\
   exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record))).
 eapply mutual_fresh_recursor_completion; eassumption.
Qed.
