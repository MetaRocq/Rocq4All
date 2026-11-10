(* Distributed under the terms of the MIT license. *)
(** Source-owned quotient cache authority and completed-import availability. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanBackInj LeanNorm LeanMutualTranslate LeanMutualTranslateRun LeanMutualResolve
 LeanMutualDone LeanMutualQuotientDone LeanMutualBusy LeanMutualStateGrowth
 LeanMutualRecursorEnsure LeanMutualRecursorAvailability LeanMutualImportRequests LeanMutualQuotientMetadata
 LeanMutualPending LeanMutualTraceFlow LeanNormProps.
Import ListNotations.

Section Authority.
Variables (ds : list xdecl) (watch : xquot) (mask : N).
Hypothesis unique : NoDup (map name_key (LeanNorm.all_names ds)).
Hypothesis observed : In (XDQuot watch) ds.
Let name := xq_name watch.
Lemma quotient_source_other_decl d : In d ds -> d <> XDQuot watch ->
 QuotientCache.nonrec_name watch mask (LeanNorm.xdecl_name d).
Proof.
 intros member different instance same. apply kn_inj in same as [names masks].
 apply different. eapply (names_same ds unique d (XDQuot watch));
 [exact member|exact observed|apply decl_name_in|apply decl_name_in|]. exact (f_equal name_key names).
Qed.
Lemma quotient_source_constant c : In (XDConst c) ds ->
 QuotientCache.done_authority_constant watch mask c.
Proof. intros member. apply (quotient_source_other_decl (XDConst c) member);discriminate. Qed.
Lemma quotient_source_quotient q : In (XDQuot q) ds ->
 QuotientCache.done_authority_quotient watch mask q.
Proof.
 intros member instance same. apply kn_inj in same as [names masks].
 assert (identical : XDQuot q = XDQuot watch).
 { eapply (names_same ds unique (XDQuot q) (XDQuot watch));
   [exact member|exact observed|apply decl_name_in|apply decl_name_in|]. exact (f_equal name_key names). }
 now inversion identical.
Qed.
Lemma quotient_source_constructor i c : In (XDInd i) ds -> In c (xi_ctors i) ->
 QuotientCache.done_authority_constructor watch mask c.
Proof.
 intros owner member instance same. apply kn_inj in same as [names masks].
 apply (ctor_not_decl ds (XDQuot watch) i c unique observed owner member).
 exact (f_equal name_key names).
Qed.
Lemma quotient_source_recursor i r : In (XDInd i) ds -> In r (xi_recs i) ->
 QuotientCache.done_authority_recursor watch mask r.
Proof.
 intros owner member instance same. apply kn_inj in same as [names masks].
 apply (rec_not_decl ds unique i r (XDQuot watch) (conj owner member) observed).
 exact (f_equal name_key names).
Qed.
Lemma quotient_source_inductive i : In (XDInd i) ds ->
 QuotientCache.done_authority_inductive watch mask i.
Proof.
 intro member. split;[apply (quotient_source_other_decl (XDInd i) member);discriminate|].
 split;intros;[eapply quotient_source_constructor|eapply quotient_source_recursor];eassumption.
Qed.
Lemma quotient_source_symbols :
 QuotientCache.mutual_done_symbols watch mask (symbol_table ds).
Proof.
 intros requested sym found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key requested) (symbol_table ds)) as [actual|] eqn:lookup;
 [|discriminate]. injection found as same. subst sym.
 pose proof (symbol_table_find ds _ _ lookup) as owner.
 destruct actual as [c|i|i j|i r|q];cbn in owner |- *.
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;[reflexivity|now apply quotient_source_constant].
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;[apply (quotient_source_other_decl (XDInd i) member);discriminate|now apply quotient_source_inductive].
 - destruct owner as [member [c [selected same]]]. apply name_key_inj in same. subst requested.
   split;[eapply quotient_source_constructor;[exact member|eapply nth_error_In;exact selected]|now apply quotient_source_inductive].
 - destruct owner as [member [included same]]. apply name_key_inj in same. subst requested.
   split;[reflexivity|]. split;[now apply quotient_source_inductive|eapply quotient_source_recursor;eassumption].
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;[reflexivity|now apply quotient_source_quotient].
Qed.
End Authority.
Lemma quotient_resolved_groups lines resolved groups watch mask :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 In (XDQuot watch) (List.rev (rs_decls resolved)) ->
 QuotientCache.mutual_done_groups watch mask groups.
Proof.
 intros resolution unique observed name members selected.
 apply List.find_some in selected as [present found]. apply Forall_forall.
 intros i member. eapply quotient_source_inductive;[exact unique|exact observed|].
 apply <- in_rev. rewrite List.rev_involutive.
 eapply mutual_resolved_group_member;eassumption.
Qed.

Lemma quotient_owned_symbol ds watch symbol :
 NoDup (map name_key (LeanNorm.all_names ds)) -> In (XDQuot watch) ds ->
 symbol_of (symbol_table ds) (xq_name watch) = IOk symbol -> symbol = SymQ watch.
Proof.
 intros unique observed found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key (xq_name watch)) (symbol_table ds)) as [actual|] eqn:lookup;
 [|discriminate]. injection found as same. subst symbol.
 pose proof (symbol_table_find ds _ _ lookup) as owned.
 destruct actual as [c|i|i j|i r|q];cbn in owned.
 - destruct owned as [member names].
   assert (impossible : XDQuot watch = XDConst c).
   { eapply (names_same ds unique (XDQuot watch) (XDConst c));
     [exact observed|exact member|apply decl_name_in|apply decl_name_in|exact names]. }
   discriminate impossible.
 - destruct owned as [member names].
   assert (impossible : XDQuot watch = XDInd i).
   { eapply (names_same ds unique (XDQuot watch) (XDInd i));
     [exact observed|exact member|apply decl_name_in|apply decl_name_in|exact names]. }
   discriminate impossible.
 - destruct owned as [member [c [selected names]]]. exfalso.
   assert (chosen : In c (xi_ctors i)) by (eapply nth_error_In;exact selected).
   apply (ctor_not_decl ds (XDQuot watch) i c unique observed member chosen). now symmetry.
 - destruct owned as [member [included names]]. exfalso.
   exact (rec_not_decl ds unique i r (XDQuot watch) (conj member included) observed (eq_sym names)).
 - destruct owned as [member names].
   assert (identical : XDQuot watch = XDQuot q).
   { eapply (names_same ds unique (XDQuot watch) (XDQuot q));
     [exact observed|exact member|apply decl_name_in|apply decl_name_in|exact names]. }
   now inversion identical.
Qed.
Lemma quotient_inactive_ensure_marked ds groups before c mask after :
 symbol_of (symbol_table ds) (xq_name c) = IOk (SymQ c) ->
 KernameSet.mem (kn (xq_name c) mask) (st_busy before) = false ->
 graph (mutual_step (symbol_table ds) groups) (CEnsure before (xq_name c) mask) (IOk after) ->
 KernameSet.mem (kn (xq_name c) mask) (st_done after) = true.
Proof.
 intros found inactive executed.
 eapply (mutual_graph_owp _ (CEnsure before (xq_name c) mask) _ _ executed
   (okQ (fun state => KernameSet.mem (kn (xq_name c) mask) (st_done state) = true))).
 cbn [mutual_step]. unfold mutual_ensure. rewrite found. cbn [mlift mbind orec_bind].
 unfold step_nested_ensure. rewrite found. cbn [mlift mbind orec_bind].
 unfold step_ensure. destruct (KernameSet.mem (kn (xq_name c) mask) (st_done before)) eqn:cached;
 [apply owp_mret;exact cached|]. rewrite found. cbn [mlift mbind orec_bind symbol_univs]. rewrite inactive.
 destruct (universe_context (xq_univs c) mask) as [[env uctx]|error|error];
 cbn [mlift mbind orec_bind];try exact I.
 apply mutual_gwp_any_then. intros state.
 apply owp_mret. cbn [set_done st_done]. apply KernameSet.mem_spec,KernameSet.add_spec. now left.
Qed.

Theorem source_quotient_reachable_import_completed source resolved groups watch mask before after final :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDQuot watch) (List.rev (rs_decls resolved)) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) ->
 mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CEnsure before (xq_name watch) mask) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CEnsure before (xq_name watch) mask) (IOk after) ->
 QuotientCache.done_recorded (List.rev (rs_decls resolved)) groups watch mask final.
Proof.
 intros checked resolution observed completed reached executed.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 assert (marked : KernameSet.mem (kn (xq_name watch) mask) (st_done final) = true).
 { destruct (KernameSet.mem (kn (xq_name watch) mask) (st_busy before)) eqn:active.
   - eapply mutual_completed_ensure_pending;[exact completed|exact reached| |].
     + apply mutual_pending_keys_spec. now left.
     + eapply mutual_import_idle;[exact completed|apply mutual_init_idle].
   - destruct (mutual_successful_ensure_symbol _ _ _ _ _ _ executed) as [symbol found].
     pose proof (quotient_owned_symbol _ _ _ unique observed found) as ->.
     eapply mutual_completed_ensure_result_done;[exact completed|exact reached|exact executed|].
     eapply quotient_inactive_ensure_marked;eassumption. }
 pose proof (QuotientCache.mutual_done_import _ _ watch mask final
   (quotient_source_symbols _ _ _ unique observed)
   (quotient_resolved_groups _ _ _ _ _ resolution unique observed) completed) as cache.
 exact (cache marked).
Qed.



Lemma mutual_resolve_one_quotient_shape st groups line final registry :
 mutual_resolve_one st groups line = IOk (final,registry) ->
 Forall LeanNormProps.quot_ok (rs_decls st) -> Forall LeanNormProps.quot_ok (rs_decls final).
Proof.
 unfold mutual_resolve_one. destruct (mutual_source_group line) as [[[types ctors] recs]|].
 - destruct (mutual_resolve_block st types ctors recs) as [[next members]|err|err] eqn:built;
   cbn [ibind];try discriminate. intros [= <- <-] previous.
   rewrite (mutual_resolve_block_declarations _ _ _ _ _ _ built). apply List.Forall_app. split;[|exact previous].
   apply Forall_rev,Forall_forall. intros d included. apply in_map_iff in included as [i [<- _]]. exact I.
 - destruct (r_line st line) as [next|err|err] eqn:built;cbn [ibind];try discriminate.
   intros [= <- <-] previous. destruct line;cbn [r_line] in built.
   4: eapply r_decl_quot_ok;eassumption.
   all: repeat match type of built with
   | ibind ?m _ = IOk _ => destruct m eqn:?;cbn [ibind] in built;try discriminate built
   end;injection built as <-;exact previous.
Qed.

Theorem mutual_resolved_quotient_shape lines final groups :
 mutual_resolve_lines rs_init [] lines = IOk (final,groups) ->
 Forall LeanNormProps.quot_ok (List.rev (rs_decls final)).
Proof.
 enough (preserved : forall lines st groups final registry,
   mutual_resolve_lines st groups lines = IOk (final,registry) ->
   Forall LeanNormProps.quot_ok (rs_decls st) -> Forall LeanNormProps.quot_ok (rs_decls final)).
 { intros built. apply Forall_rev. eapply preserved;[exact built|constructor]. }
 intros pending. induction pending as [|line pending IH];intros st registry after finished built previous.
 - cbn [mutual_resolve_lines] in built. now injection built as <- <-.
 - rewrite mutual_resolve_cons in built.
   destruct (mutual_resolve_one st registry line) as [[next middle]|err|err] eqn:step;
   cbn [ibind] in built;try discriminate.
   eapply IH;[exact built|]. eapply mutual_resolve_one_quotient_shape;eassumption.
Qed.


Definition source_quotient_record ds groups q st := QuotientCache.done_recorded ds groups q 0 st.

Section Completion.
Variables (source : lfile) (resolved : rstate) (groups : list (list xind)).
Hypothesis checked : mutual_source_names_unique source = true.
Hypothesis resolution : mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups).
Let ds := List.rev (rs_decls resolved).
Variable watch : xquot.
Hypothesis observed : In (XDQuot watch) ds.
Let watched := xq_name watch.
Local Abbreviation cache := (QuotientCache.mutual_done ds groups watch 0).
Local Abbreviation dwp := (@owp (QuotientCache.mutual_done_pre ds groups watch 0)
 (QuotientCache.mutual_done_post ds groups watch 0)).
Local Definition source_quotient_ready st := source_quotient_record ds groups watch st.
Definition source_quotient_covered st names := In watched names -> source_quotient_ready st.

Lemma source_quotient_ready_frame before after :
 mutual_growth_from before (st_globals after) (st_decls after) ->
 source_quotient_ready before -> source_quotient_ready after.
Proof.
 intros [keys [prefix declarations]] [primitive [certificate [present [cert_present metadata]]]].
 exists primitive,certificate. split;[rewrite declarations;apply in_or_app;now right|].
 split;[rewrite declarations;apply in_or_app;now right|exact metadata].
Qed.
Lemma source_quotient_initial st name universes : cache st -> mutual_idle st ->
 dwp (initial st name universes) (okQ (fun after =>
 cache after /\ mutual_idle after /\ mutual_growth_from st (st_globals after) (st_decls after) /\
 (name = watched -> source_quotient_ready after))).
Proof.
 intros valid idle. unfold initial. destruct Nat.ltb;[exact I|]. unfold ensure.
 cbn [owp QuotientCache.mutual_done_pre]. split;[exact valid|].
 intros [after|error|error] response;cbn [QuotientCache.mutual_done_post okQ] in *;try exact I.
 destruct response as [executed valid_after]. split;[exact valid_after|].
 split;[eapply mutual_ensure_idle;eassumption|].
 split;[eapply mutual_ensure_state_growth;exact executed|]. intro same. subst name.
 destruct (mutual_successful_ensure_symbol ds groups st watched 0 after executed) as [sym found].
 assert (same_symbol : sym = SymQ watch).
 { eapply quotient_owned_symbol;[eapply mutual_source_names_unique_sound;eassumption|exact observed|exact found]. }
 subst sym. apply valid_after. eapply quotient_inactive_ensure_marked;[exact found|apply idle|exact executed].
Qed.
Lemma source_quotient_fold recursors action prior base :
 dwp action (okQ (fun st => cache st /\ mutual_idle st /\
  mutual_growth_from base (st_globals st) (st_decls st) /\ source_quotient_covered st prior)) ->
 dwp (fold_left (fun m rec => mbind m (fun st => initial st (xrec_name rec) (xrec_univs rec))) recursors action)
 (okQ (fun final => cache final /\ mutual_idle final /\
  mutual_growth_from base (st_globals final) (st_decls final) /\
  source_quotient_covered final (List.app prior (map xrec_name recursors)))).
Proof.
 induction recursors as [|rec rest IH] in action,prior |- *;intro ready;cbn [fold_left map].
 - now rewrite List.app_nil_r.
 - replace (List.app prior (xrec_name rec :: map xrec_name rest)) with
   (List.app (List.app prior [xrec_name rec]) (map xrec_name rest)) by (now rewrite <- List.app_assoc).
   apply IH. apply owp_mbind. eapply owp_mono;[|exact ready].
   intros [st|error|error] progress;cbn [okQ] in *;try exact I.
   destruct progress as [valid [idle [grown covered]]].
   eapply owp_mono;[|apply source_quotient_initial;[exact valid|exact idle]].
   intros [after|error|error] progress;cbn [okQ] in *;try exact I.
   destruct progress as [valid' [idle' [grown' now_ready]]].
   split;[exact valid'|]. split;[exact idle'|].
   split;[eapply mutual_growth_trans;eassumption|].
   intros member. apply in_app_or in member. destruct member as [earlier|[same|impossible]].
   + eapply source_quotient_ready_frame;[exact grown'|now apply covered].
   + now apply now_ready.
   + contradiction.
Qed.

Theorem source_quotient_import_step declarations : forall st,
 cache st -> mutual_idle st ->
 dwp (step_import st declarations) (okQ (fun final =>
 cache final /\ mutual_idle final /\ mutual_growth_from st (st_globals final) (st_decls final) /\
 source_quotient_covered final (mutual_source_requests declarations))).
Proof.
 induction declarations as [|decl rest IH];intros st valid idle.
 - apply owp_mret. split;[exact valid|]. split;[exact idle|].
   split;[apply mutual_growth_seed|intros impossible;contradiction].
 - destruct decl as [c|i|q];cbn [step_import mutual_source_requests flat_map mutual_declaration_requests].
   all: apply owp_mbind; eapply owp_mono;[|apply source_quotient_initial;[exact valid|exact idle]].
   all: intros [after|error|error] progress;cbn [okQ] in *;try exact I.
   all: destruct progress as [valid' [idle' [grown initial_ready]]].
   2: { apply owp_mbind. eapply owp_mono.
        2: { apply (source_quotient_fold (xi_recs i) (mret after) [xi_name i] st).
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
        - eapply source_quotient_ready_frame;[exact grown_final|now apply covered].
        - now apply tail_ready. }
   all: eapply owp_mono;[|apply IH;[exact valid'|exact idle']].
   all: intros [final|error|error] progress;cbn [okQ] in *;try exact I.
   all: destruct progress as [valid_final [idle_final [grown_final tail_ready]]].
   all: split;[exact valid_final|];split;[exact idle_final|];split;[eapply mutual_growth_trans;eassumption|].
   all: intros [same|later];[eapply source_quotient_ready_frame;[exact grown_final|now apply initial_ready]|now apply tail_ready].
Qed.

Lemma source_quotient_graph_wp a (operation : orec call cret (cret a)) value :
 orec_graph (mutual_step (symbol_table ds) groups) operation value ->
 forall Q, dwp operation Q -> Q value.
Proof.
 intro executed. induction executed;intros Q ready;cbn [owp] in ready.
 - exact ready.
 - apply IHexecuted,ready.
 - apply IHexecuted2. apply (proj2 ready).
   pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
   eapply QuotientCache.mutual_done_graph;
    [exact (quotient_source_symbols ds watch 0 unique observed)|
     exact (quotient_resolved_groups _ _ _ watch 0 resolution unique observed)|
     exact executed1|exact (proj1 ready)].
Qed.

Theorem source_quotient_import_completed final :
 graph (mutual_step (symbol_table ds) groups) (CImport st_init ds) (IOk final) ->
 source_quotient_ready final.
Proof.
 intro executed.
 assert (member : In watched (mutual_source_requests ds)).
 { unfold mutual_source_requests. apply in_flat_map. exists (XDQuot watch).
   split;[exact observed|]. cbn [mutual_declaration_requests]. now left. }
 assert (progress : cache final /\ mutual_idle final /\
  mutual_growth_from st_init (st_globals final) (st_decls final) /\
  source_quotient_covered final (mutual_source_requests ds)).
 { eapply (source_quotient_graph_wp _ _ _ executed
    (okQ (fun out => cache out /\ mutual_idle out /\
     mutual_growth_from st_init (st_globals out) (st_decls out) /\
     source_quotient_covered out (mutual_source_requests ds)))).
   apply source_quotient_import_step;[apply QuotientCache.mutual_done_seed|apply mutual_init_idle]. }
 exact (proj2 (proj2 (proj2 progress)) member).
Qed.
End Completion.
