(* Distributed under the terms of the MIT license. *)
(** Recursor reference facts in the actual post-emission global map. Distinct
    keys are required only of the source recursor inventory, not of an assumed
    generated output. Later compatible metadata updates preserve these facts.
    This is not yet preservation through every import call. *)
From Stdlib Require Import List NArith Bool Lia Sorting.Permutation.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanTranslateRun
 LeanNorm LeanBack LeanBackInj LeanMutualTranslate LeanMutualTranslateRun
 LeanMutualMetadata LeanMutualRecursorMetadata.
Import ListNotations.

Lemma mutual_partition_permutation {A} (select : A -> bool) xs :
 Permutation (List.app (filter select xs) (filter (fun x => negb (select x)) xs)) xs.
Proof.
 induction xs as [|x xs IH]; cbn; [constructor|].
 destruct (select x); cbn.
 - now constructor.
 - eapply Permutation_trans; [apply Permutation_sym,Permutation_middle|now constructor].
Qed.

Lemma mutual_record_metadata_keys mask rs records :
 Forall2 (mutual_recursor_record_metadata mask) rs records ->
 map fst records = map (fun r => kn_rec (xrec_name r) mask) rs.
Proof. intro related. induction related; cbn; [reflexivity|]. destruct H as [key rest]. now rewrite key,IHrelated. Qed.

Definition mutual_record_globals (g : genv) records :=
 fold_left (fun g entry => KernameMap.add (fst entry) (snd entry) g) records g.

Lemma mutual_record_globals_benv records G :
 bv_decls (fold_left mutual_benv_step records G) = mutual_record_globals (bv_decls G) records.
Proof. induction records as [|[key d] records IH] in G |- *; cbn; [reflexivity|]. apply IH. Qed.

Lemma mutual_record_globals_lookup g records key d :
 NoDup (map fst records) -> In (key,d) records ->
 KernameMap.find key (mutual_record_globals g records) = Some d.
Proof.
 intros unique present.
 pose proof (mutual_record_globals_benv records
   {| bv_decls := g; bv_certs := KernameMap.empty _ |}) as indexed.
 cbn [bv_decls] in indexed. rewrite <- indexed.
 eapply fold_decls_in; [intros; reflexivity|exact unique|exact present].
Qed.

Lemma mutual_native_emission_state ds groups uctx group entries before after :
 native_emission_trace ds groups uctx group entries before after ->
 exists records,
  st_decls after = List.app (List.rev records) (st_decls before) /\
  st_globals after = mutual_record_globals (st_globals before) records /\
  Forall2 (native_recursor_layout uctx) entries records.
Proof.
 intro emitted. induction emitted as
   [st|j key d rest st body inferred s final annotated annotation inferred_graph head_graph tail IH].
 - exists []. repeat split; try reflexivity. constructor.
 - destruct IH as [records [decls [globals related]]].
   exists ((key,Env.ConstantDecl
     {| Env.cst_type := dtype d; Env.cst_body := Some body;
        Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s;
        Env.cst_quot := None |})::records).
   split.
   + cbn [List.rev]. rewrite <- List.app_assoc. exact decls.
   + split; [exact globals|]. constructor; [|exact related].
     split; [reflexivity|]. exists body,s. reflexivity.
Qed.

Lemma mutual_source_ordered_keys mask first ordered :
 ordered =
  (let main := kn_rec (nested_rec_name (xi_name first) 0) mask in
   List.app (filter (fun r => Kername.eqb (kn_rec (xrec_name r) mask) main) (xi_recs first))
    (filter (fun r => negb (Kername.eqb (kn_rec (xrec_name r) mask) main)) (xi_recs first))) ->
 NoDup (map (fun r => kn_rec (xrec_name r) mask) (xi_recs first)) ->
 NoDup (map (fun r => kn_rec (xrec_name r) mask) ordered).
Proof.
 intros -> unique. eapply Permutation_NoDup; [|exact unique].
 apply Permutation_map,Permutation_sym,mutual_partition_permutation.
Qed.

Definition mutual_recursor_global_references mask first st :=
 forall G, bv_decls G = st_globals st -> forall r, In r (xi_recs first) ->
 univ_arity G false (kn_rec (xrec_name r) mask) mask = Some (List.length (xrec_univs r)).

Theorem mutual_native_emitted_global_references ds groups st env uctx mask first ns :
 universe_context ns mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length ns)) = 0%N ->
 NoDup (map (fun r => kn_rec (xrec_name r) mask) (xi_recs first)) ->
 native_recursors_emitted ds groups env uctx mask first st ->
 Forall (fun r => List.length (xrec_univs r) = List.length env) (xi_recs first) ->
 mutual_recursor_global_references mask first st.
Proof.
 intros context bounded unique [ordered [bodies [before [after [order [related [emitted [decls globals]]]]]]]] sizes.
 destruct (mutual_native_emission_state ds groups _ _ _ _ _ emitted)
  as [records [emission [map_equation layout]]].
 assert (headers : Forall2 (mutual_recursor_record_metadata mask) ordered records).
 { eapply mutual_recursor_records; [eapply mutual_context_universe_arity; eassumption| | |exact layout].
   - apply Forall_forall. intros r present. rewrite order in present.
     apply in_app_iff in present. destruct present as [present|present];
       apply filter_In in present; eapply (proj1 (Forall_forall _ _) sizes); exact (proj1 present).
   - apply mutual_recursor_entries. now apply Forall2_length in related. }
 assert (distinct : NoDup (map fst records)).
 { rewrite (mutual_record_metadata_keys _ _ _ headers). eapply mutual_source_ordered_keys; eassumption. }
 intros G environment r present.
 assert (member : In r ordered) by (rewrite order; apply mutual_partition_in; exact present).
 assert (record : exists entry, In entry records /\ mutual_recursor_record_metadata mask r entry).
 { clear context bounded unique order related emitted decls globals emission map_equation sizes distinct present layout.
   induction headers as [|head entry rest entries metadata headers IH]; [contradiction|].
   destruct member as [<-|member].
   - exists entry. split; [now left|exact metadata].
   - destruct (IH member) as [chosen [selected metadata']]. exists chosen. split; [now right|exact metadata']. }
 destruct record as [[key d] [selected metadata]].
 eapply mutual_recursor_reference_arity; [exact metadata|].
 unfold lookup. rewrite environment,globals,map_equation.
 eapply mutual_record_globals_lookup; eassumption.
Qed.

Theorem mutual_build_recursors_global_references ds groups st env uctx mask first ns :
 universe_context ns mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length ns)) = 0%N ->
 NoDup (map (fun r => kn_rec (xrec_name r) mask) (xi_recs first)) ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups)) _
 (build_mutual_recursors st env uctx mask first)
 (okQ (mutual_recursor_global_references mask first)).
Proof.
 intros context bounded unique. eapply owp_mono.
 2: { apply mutual_native_source_and_universes. }
 intros [final|err|err] hypotheses; cbn [okQ] in *; try exact I.
 destruct hypotheses as [source sizes]. eapply mutual_native_emitted_global_references; eassumption.
Qed.

Lemma mutual_recursor_global_references_frame mask first st G G' :
 mutual_recursor_global_references mask first st ->
 bv_decls G = st_globals st -> mutual_back_metadata G G' ->
 forall r, In r (xi_recs first) ->
 univ_arity G' false (kn_rec (xrec_name r) mask) mask = Some (List.length (xrec_univs r)).
Proof.
 intros references environment frame r present.
 eapply mutual_metadata_univ_arity; [exact frame|]. eapply references; eassumption.
Qed.
