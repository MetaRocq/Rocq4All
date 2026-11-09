(* Distributed under the terms of the MIT license. *)
(** Universe metadata from the actual native recursor signature and emission
    passes. This supplies local reference facts; preservation and availability
    at every import call remain an independent invariant. *)
From Stdlib Require Import List NArith Bool Lia.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanTranslateRun
 LeanNorm LeanNormProps LeanBack LeanBackInj LeanReadbackTerm
 LeanMutualTranslate LeanMutualTranslateRun.
Import ListNotations.

Lemma mutual_owp_conjunction pre post A (o : orec call cret A) P Q :
 @owp pre post A o P -> @owp pre post A o Q ->
 @owp pre post A o (fun v => P v /\ Q v).
Proof.
 induction o as [v|guard k IH|c k IH]; cbn [owp]; intros first second.
 - now split.
 - intro evidence. apply IH; auto.
 - split; [exact (proj1 first)|]. intros v callback.
   apply IH; [exact (proj2 first v callback)|exact (proj2 second v callback)].
Qed.

Definition mutual_universe_arity (uctx : universes_decl) (mask : N) :=
 (match uctx with Monomorphic_ctx => 0 | Polymorphic_ctx ctx => List.length (fst ctx) end + popcount mask)%nat.

Lemma mutual_ugen_length ns mask position index :
 List.length (fst (fst (ugen ns mask position index))) = List.length ns.
Proof.
 induction ns as [|n ns IH] in position,index |- *; cbn [ugen]; [reflexivity|].
 destruct (N.testbit mask (N.of_nat position));
 destruct (ugen ns mask (S position) _) as [[env names] next] eqn:tail;
 cbn; f_equal;
 match type of tail with ugen _ _ _ ?idx = _ => specialize (IH (S position) idx) end;
 rewrite tail in IH; exact IH.
Qed.

Lemma mutual_context_universe_arity ns mask env uctx :
 universe_context ns mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length ns)) = 0%N ->
 mutual_universe_arity uctx mask = List.length env.
Proof.
 intros translated bounded. destruct (uctx_at _ _ _ _ translated) as [cs [-> [_ ->]]].
 unfold mutual_universe_arity. cbn [fst]. rewrite List.length_map,mutual_ugen_length.
 now apply arity_mask.
Qed.

Lemma mutual_partition_in {A} (select : A -> bool) xs x :
 In x xs -> In x (List.app (filter select xs) (filter (fun y => negb (select y)) xs)).
Proof.
 intro present. apply in_app_iff. destruct (select x) eqn:chosen.
 - left. apply filter_In. split; assumption.
 - right. apply filter_In. split; [exact present|]. now rewrite chosen.
Qed.

Section Signatures.
Variables (ds : list xdecl) (groups : list (list xind)).
Let syms := symbol_table ds.
Local Abbreviation gwp := (@owp (fun _ => True) (graph (mutual_step syms groups))).

Lemma mutual_signature_universe_length env uctx mask st r :
 gwp (nested_rec_signature env uctx mask st r)
  (okQ (fun _ => List.length (xrec_univs r) = List.length env)).
Proof.
 unfold nested_rec_signature. destruct negb eqn:agrees; [exact I|].
 apply negb_false_iff in agrees. pose proof (forallb2_length _ _ _ agrees) as sizes.
 rewrite List.length_map in sizes.
 eapply owp_mono; [|apply mutual_gwp_true].
 intros [v|err|err] ignored; cbn [okQ]; auto.
Qed.

Lemma mutual_signature_header st env uctx mask r :
 gwp (nested_rec_signature env uctx mask st r)
 (okQ (fun output => exists c,
   KernameMap.find (kn_rec (xrec_name r) mask) (st_globals (snd output)) = Some (Env.ConstantDecl c) /\
   Env.cst_type c = fst output /\ Env.cst_body c = None /\ Env.cst_universes c = uctx /\
   List.length (xrec_univs r) = List.length env)).
Proof.
 unfold nested_rec_signature. destruct negb eqn:agrees; [exact I|].
 apply negb_false_iff in agrees. pose proof (forallb2_length _ _ _ agrees) as sizes.
 rewrite List.length_map in sizes.
 eapply mutual_gwp_bind with (R := fun _ => True).
 { eapply owp_mono; [|apply mutual_gwp_true]. intros [v|err|err] ignored; exact I. }
 intros [ty state] ignored.
 apply mutual_gwp_any_then. intro sort. apply owp_mret. eexists.
 split.
 - cbn [snd add_global st_globals]. rewrite KernameMapFact.F.add_o.
   destruct (KernameMapFact.F.eq_dec _ _) as [same|impossible]; [reflexivity|].
   exfalso. apply impossible,KernameMap.E.eq_refl.
 - repeat split; auto.
Qed.

Lemma mutual_native_signature_lengths st env uctx mask first :
 gwp (build_mutual_recursors st env uctx mask first)
  (okQ (fun _ => Forall (fun r => List.length (xrec_univs r) = List.length env) (xi_recs first))).
Proof.
 unfold build_mutual_recursors. eapply mutual_gwp_bind.
 - apply mutual_gwp_smap with (R := fun r (_ : term) => List.length (xrec_univs r) = List.length env).
   intros state r. apply mutual_signature_universe_length.
 - intros [types state] typed. eapply owp_mono; [|apply mutual_gwp_true].
   intros [v|err|err] ignored; cbn [okQ]; try exact I.
   apply Forall_forall. intros r present.
   match type of typed with Forall2 _ ?xs _ =>
     assert (ordered : In r xs) by (apply mutual_partition_in; exact present)
   end.
   clear ignored. induction typed; cbn in ordered; [contradiction|].
   destruct ordered as [<-|member]; auto.
Qed.

Theorem mutual_native_source_and_universes st env uctx mask first :
 gwp (build_mutual_recursors st env uctx mask first)
 (okQ (fun final => native_recursors_emitted ds groups env uctx mask first final /\
   Forall (fun r => List.length (xrec_univs r) = List.length env) (xi_recs first))).
Proof.
 eapply owp_mono.
 2: { eapply mutual_owp_conjunction; [apply mutual_build_recursors_native_source|apply mutual_native_signature_lengths]. }
 intros [final|err|err] [source sizes]; cbn [okQ] in *; auto.
Qed.
End Signatures.

Lemma mutual_recursor_entries mask rs (bodies : list (def term)) :
 List.length rs = List.length bodies -> forall offset,
 Forall2 (fun r entry => fst (snd entry) = kn_rec (xrec_name r) mask) rs
  (let group := combine (map (fun r => kn_rec (xrec_name r) mask) rs) bodies in
   combine (seq offset (List.length group)) group).
Proof.
 revert bodies. induction rs as [|r rs IH]; intros [|body bodies] count offset;
 cbn in *; try discriminate; constructor; [reflexivity|]. apply IH. lia.
Qed.

Definition mutual_recursor_record_metadata mask (r : xrec) (record : kername * Env.global_decl) :=
 fst record = kn_rec (xrec_name r) mask /\
 exists c body, snd record = Env.ConstantDecl c /\ Env.cst_body c = Some body /\
   mutual_universe_arity (Env.cst_universes c) mask = List.length (xrec_univs r).

Lemma mutual_recursor_records (env : uenv) uctx mask rs entries records :
 mutual_universe_arity uctx mask = List.length env ->
 Forall (fun r => List.length (xrec_univs r) = List.length env) rs ->
 Forall2 (fun r entry => fst (snd entry) = kn_rec (xrec_name r) mask) rs entries ->
 Forall2 (native_recursor_layout uctx) entries records ->
 Forall2 (mutual_recursor_record_metadata mask) rs records.
Proof.
 intros arity sizes related. revert records sizes.
 induction related as [|r entry rs entries key related IH]; intros records sizes emitted;
 inversion emitted as [|entry0 record entries0 records0 layout tail]; subst; constructor.
 - destruct layout as [named [body [sort shape]]].
   split; [congruence|]. rewrite shape. eexists. exists body.
   split; [reflexivity|]. split; [reflexivity|].
   change (mutual_universe_arity uctx mask = List.length (xrec_univs r)).
   rewrite arity. symmetry. exact (Forall_inv sizes).
 - apply IH; [apply Forall_inv_tail with (a := r); exact sizes|assumption].
Qed.

Theorem mutual_native_emitted_universe_metadata ds groups st env uctx mask first ns :
 universe_context ns mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length ns)) = 0%N ->
 native_recursors_emitted ds groups env uctx mask first st ->
 Forall (fun r => List.length (xrec_univs r) = List.length env) (xi_recs first) ->
 exists ordered records prefix,
   st_decls st = List.app (List.rev records) (st_decls prefix) /\
   (forall r, In r (xi_recs first) -> In r ordered) /\
   Forall2 (mutual_recursor_record_metadata mask) ordered records.
Proof.
 intros context bounded [ordered [bodies [before [after [order [related [emitted [decls globals]]]]]]]] sizes.
 destruct (mutual_native_emission_declarations ds groups _ _ _ _ _ emitted)
   as [records [emission layout]].
 exists ordered,records,before. split; [congruence|].
 assert (included : forall r, In r ordered -> In r (xi_recs first)).
 { intros r present. rewrite order in present. apply in_app_iff in present.
   destruct present as [present|present]; apply filter_In in present; exact (proj1 present). }
 split.
 - intros r present. rewrite order. apply mutual_partition_in. exact present.
 - eapply mutual_recursor_records; [eapply mutual_context_universe_arity; eassumption| | |exact layout].
   + apply Forall_forall. intros r present. apply (proj1 (Forall_forall _ _) sizes),included,present.
   + apply mutual_recursor_entries. now apply Forall2_length in related.
Qed.

Lemma mutual_recursor_reference_arity G mask r record :
 mutual_recursor_record_metadata mask r record ->
 lookup G (fst record) = Some (snd record) ->
 univ_arity G false (kn_rec (xrec_name r) mask) mask = Some (List.length (xrec_univs r)).
Proof.
 intros [key [c [body [declared [defined arity]]]]] found.
 rewrite key,declared in found. unfold univ_arity. rewrite found. cbn.
 unfold mutual_universe_arity in arity.
 destruct (Env.cst_universes c) as [|[names constraints]]; cbn in arity |- *; congruence.
Qed.

Theorem mutual_build_recursors_record_metadata ds groups st env uctx mask first ns :
 universe_context ns mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length ns)) = 0%N ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups)) _
 (build_mutual_recursors st env uctx mask first)
 (okQ (fun final => exists ordered records prefix,
   st_decls final = List.app (List.rev records) (st_decls prefix) /\
   (forall r, In r (xi_recs first) -> In r ordered) /\
   Forall2 (mutual_recursor_record_metadata mask) ordered records)).
Proof.
 intros context bounded. eapply owp_mono.
 2: { apply mutual_native_source_and_universes. }
 intros [final|err|err] hypotheses; cbn [okQ] in *; try exact I.
 destruct hypotheses as [source sizes].
 eapply mutual_native_emitted_universe_metadata; eassumption.
Qed.

Lemma mutual_recursor_output_lookup (raw : Env.global_env) records prefix key d :
 Env.declarations raw = List.app (List.rev records) prefix ->
 NoDup (map fst records) -> In (key,d) records ->
 lookup (benv_of raw) key = Some d.
Proof.
 intros declarations unique present. unfold lookup,benv_of.
 rewrite declarations,List.rev_app_distr,List.rev_involutive,fold_left_app.
 eapply fold_decls_in; [intros; reflexivity|exact unique|exact present].
Qed.

Theorem mutual_emitted_recursor_reference (raw : Env.global_env) mask ordered records prefix r :
 Env.declarations raw = List.app (List.rev records) prefix ->
 NoDup (map fst records) ->
 Forall2 (mutual_recursor_record_metadata mask) ordered records ->
 In r ordered ->
 univ_arity (benv_of raw) false (kn_rec (xrec_name r) mask) mask = Some (List.length (xrec_univs r)).
Proof.
 intros declarations unique related present.
 assert (witness : exists record, In record records /\ mutual_recursor_record_metadata mask r record).
 { clear declarations unique. induction related as [|head record rest records metadata related IH]; [contradiction|].
   destruct present as [<-|present].
   - exists record. split; [now left|exact metadata].
   - destruct (IH present) as [chosen [member typed]]. exists chosen. split; [now right|exact typed]. }
 destruct witness as [[key d] [member metadata]].
 eapply mutual_recursor_reference_arity; [exact metadata|].
 eapply mutual_recursor_output_lookup; eassumption.
Qed.
