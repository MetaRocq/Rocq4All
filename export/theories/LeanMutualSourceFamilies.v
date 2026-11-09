(* Distributed under the terms of the MIT license. *)
(** Family source authority, reachable-cache validity, and actual traversal
    completion. Full constructor inventories and masked universe counts are retained. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanBackInj LeanNorm LeanMutualTranslate LeanMutualTranslateRun LeanMutualResolve
 LeanMutualDone LeanMutualFamilyMetadata LeanMutualFamilyDone LeanMutualBusy LeanMutualStateGrowth
 LeanMutualRecursorEnsure LeanMutualRecursorAvailability LeanMutualImportRequests LeanMutualRecursorCompletion
 LeanMutualPending LeanMutualExecutionTrace LeanMutualTraceFlow.
Import ListNotations.

Section Authority.
Variables (ds : list xdecl) (watch : xind) (mask : N).
Hypothesis unique : NoDup (map name_key (LeanNorm.all_names ds)).
Hypothesis observed : In (XDInd watch) ds.
Let name := xi_name watch.
Lemma family_source_other_decl d : In d ds -> d <> XDInd watch ->
 FamilyCache.nonrec_name watch mask (LeanNorm.xdecl_name d).
Proof.
 intros member different instance same. apply kn_inj in same as [names masks].
 apply different. eapply (names_same ds unique d (XDInd watch));
 [exact member|exact observed|apply decl_name_in|apply decl_name_in|]. exact (f_equal name_key names).
Qed.
Lemma family_source_constant c : In (XDConst c) ds ->
 FamilyCache.done_authority_constant watch mask c.
Proof. intro member. apply (family_source_other_decl (XDConst c) member);discriminate. Qed.
Lemma family_source_constructor i c : In (XDInd i) ds -> In c (xi_ctors i) ->
 FamilyCache.done_authority_constructor watch mask c.
Proof.
 intros owner member instance same. apply kn_inj in same as [names masks].
 apply (ctor_not_decl ds (XDInd watch) i c unique observed owner member).
 exact (f_equal name_key names).
Qed.
Lemma family_source_recursor i r : In (XDInd i) ds -> In r (xi_recs i) ->
 FamilyCache.done_authority_recursor watch mask r.
Proof.
 intros owner member instance same. apply kn_inj in same as [names masks].
 apply (rec_not_decl ds unique i r (XDInd watch) (conj owner member) observed).
 exact (f_equal name_key names).
Qed.
Lemma family_source_inductive i : In (XDInd i) ds ->
 FamilyCache.done_authority_inductive watch mask i.
Proof.
 intro member. split.
 - intros instance same. apply kn_inj in same as [names masks].
   assert (identical : XDInd i = XDInd watch).
   { eapply (names_same ds unique (XDInd i) (XDInd watch));
     [exact member|exact observed|apply decl_name_in|apply decl_name_in|]. exact (f_equal name_key names). }
   now inversion identical.
 -
 split;intros;[eapply family_source_constructor|eapply family_source_recursor];eassumption.
Qed.
Lemma family_source_symbols :
 FamilyCache.mutual_done_symbols watch mask (symbol_table ds).
Proof.
 intros requested sym found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key requested) (symbol_table ds)) as [actual|] eqn:lookup;
 [|discriminate]. injection found as same. subst sym.
 pose proof (symbol_table_find ds _ _ lookup) as owner.
 destruct actual as [c|i|i j|i r|q];cbn in owner |- *.
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;[reflexivity|now apply family_source_constant].
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;[reflexivity|now apply family_source_inductive].
 - destruct owner as [member [c [selected same]]]. apply name_key_inj in same. subst requested.
   split;[eapply family_source_constructor;[exact member|eapply nth_error_In;exact selected]|now apply family_source_inductive].
 - destruct owner as [member [included same]]. apply name_key_inj in same. subst requested.
   split;[reflexivity|]. split;[now apply family_source_inductive|eapply family_source_recursor;eassumption].
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;apply (family_source_other_decl (XDQuot q) member);discriminate.
Qed.
End Authority.
Lemma family_resolved_groups lines resolved groups watch mask :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) ->
 FamilyCache.mutual_done_groups watch mask groups.
Proof.
 intros resolution unique observed. split.
 - intros name members selected.
   apply List.find_some in selected as [present found]. apply Forall_forall.
   intros i member. eapply family_source_inductive;[exact unique|exact observed|].
   apply <- in_rev. rewrite List.rev_involutive.
   eapply mutual_resolved_group_member;eassumption.
 - split;[eapply family_resolved_registry_layout;eassumption|].
   intros name members selected i member.
   eapply mutual_resolved_group_member_lookup;[exact resolution|exact unique| |exact member].
   apply List.find_some in selected as [present _]. exact present.
Qed.

Lemma family_owned_symbol ds watch symbol :
 NoDup (map name_key (LeanNorm.all_names ds)) -> In (XDInd watch) ds ->
 symbol_of (symbol_table ds) (xi_name watch) = IOk symbol -> symbol = SymI watch.
Proof.
 intros unique observed found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key (xi_name watch)) (symbol_table ds)) as [actual|] eqn:lookup;
 [|discriminate]. injection found as same. subst symbol.
 pose proof (symbol_table_find ds _ _ lookup) as owned.
 destruct actual as [c|i|i j|i r|q];cbn in owned.
 - destruct owned as [member names].
   assert (impossible : XDInd watch = XDConst c).
   { eapply (names_same ds unique (XDInd watch) (XDConst c));
     [exact observed|exact member|apply decl_name_in|apply decl_name_in|exact names]. }
   discriminate impossible.
 - destruct owned as [member names].
   assert (identical : XDInd watch = XDInd i).
   { eapply (names_same ds unique (XDInd watch) (XDInd i));
     [exact observed|exact member|apply decl_name_in|apply decl_name_in|exact names]. }
   now inversion identical.
 - destruct owned as [member [c [selected names]]]. exfalso.
   assert (chosen : In c (xi_ctors i)) by (eapply nth_error_In;exact selected).
   apply (ctor_not_decl ds (XDInd watch) i c unique observed member chosen). now symmetry.
 - destruct owned as [member [included names]]. exfalso.
   exact (rec_not_decl ds unique i r (XDInd watch) (conj member included) observed (eq_sym names)).
 - destruct owned as [member names].
   assert (impossible : XDInd watch = XDQuot q).
   { eapply (names_same ds unique (XDInd watch) (XDQuot q));
     [exact observed|exact member|apply decl_name_in|apply decl_name_in|exact names]. }
   discriminate impossible.
Qed.
Lemma family_resolved_group_contains lines resolved groups watch members :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) ->
 mutual_group_for groups (xi_name watch) = Some members -> In watch members.
Proof.
 intros resolution unique observed selected.
 apply find_some in selected as [registered matches].
 apply existsb_exists in matches as [actual [member same]].
 apply LeanNorm.name_eqb_eq in same.
 assert (owned : In (XDInd actual) (List.rev (rs_decls resolved))).
 { apply -> in_rev. eapply mutual_resolved_group_member;eassumption. }
 assert (identical : actual = watch).
 { eapply (ind_names _ unique);[exact owned|exact observed|]. now rewrite same. }
 now subst actual.
Qed.

Lemma family_block_marks ds groups st env uctx mask first members watch :
 In watch members ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups)) _
 (mutual_build_inductive st env uctx mask first members)
 (okQ (fun after => KernameSet.mem (kn (xi_name watch) mask) (st_done after) = true)).
Proof.
 intro member. unfold mutual_build_inductive.
 apply mutual_gwp_any_then. intros [[bodies params] state].
 apply mutual_gwp_any_then. intros [finished final].
 destruct negb;[exact I|]. apply owp_mret.
 cbn [set_done st_done]. apply LeanMutualRecursorCompletion.mutual_done_fold.
 left. apply in_or_app;left. apply in_map_iff. exists watch. now split.
Qed.

(** Only the owner of this family request must be inactive. Other source
    declarations may be under construction, as is usual for specializations. *)
Definition family_request_owner groups i :=
 match mutual_group_for groups (xi_name i) with
 | Some (first::_) => first
 | _ => i
 end.

Lemma family_inactive_ensure_marked ds groups before i mask after :
 symbol_of (symbol_table ds) (xi_name i) = IOk (SymI i) ->
 KernameSet.mem (kn (xi_name (family_request_owner groups i)) mask) (st_busy before) = false ->
 (forall members, mutual_group_for groups (xi_name i) = Some members -> In i members) ->
 graph (mutual_step (symbol_table ds) groups) (CEnsure before (xi_name i) mask) (IOk after) ->
 KernameSet.mem (kn (xi_name i) mask) (st_done after) = true.
Proof.
 intros found inactive grouped executed.
 eapply (mutual_graph_owp _ (CEnsure before (xi_name i) mask) _ _ executed
   (okQ (fun state => KernameSet.mem (kn (xi_name i) mask) (st_done state) = true))).
 cbn [mutual_step]. unfold mutual_ensure. rewrite found. cbn [mlift mbind orec_bind].
 unfold family_request_owner in inactive.
 destruct (mutual_group_for groups (xi_name i)) as [members|] eqn:group_found.
 - destruct (KernameSet.mem (kn (xi_name i) mask) (st_done before)) eqn:cached;[apply owp_mret;exact cached|].
   destruct members as [|first rest];cbn [nth_i mlift mbind orec_bind];try exact I.
   rewrite inactive.
   destruct (universe_context (xi_univs first) mask) as [[env uctx]|error|error];
   cbn [mlift mbind orec_bind];try exact I.
   apply family_block_marks. now apply grouped.
 - unfold step_nested_ensure. rewrite found. cbn [mlift mbind orec_bind].
   unfold step_ensure. destruct (KernameSet.mem (kn (xi_name i) mask) (st_done before)) eqn:cached;[apply owp_mret;exact cached|].
   rewrite found. cbn [mlift mbind orec_bind symbol_univs]. rewrite inactive.
   destruct (universe_context (xi_univs i) mask) as [[env uctx]|error|error];
   cbn [mlift mbind orec_bind];try exact I.
   apply mutual_gwp_any_then. intros state. apply owp_mret.
   cbn [set_done st_done]. apply KernameSet.mem_spec,KernameSet.add_spec. now left.
Qed.

Lemma family_idle_ensure_marked ds groups before i mask after :
 symbol_of (symbol_table ds) (xi_name i) = IOk (SymI i) -> mutual_idle before ->
 (forall members, mutual_group_for groups (xi_name i) = Some members -> In i members) ->
 graph (mutual_step (symbol_table ds) groups) (CEnsure before (xi_name i) mask) (IOk after) ->
 KernameSet.mem (kn (xi_name i) mask) (st_done after) = true.
Proof.
 intros found idle grouped executed.
 eapply family_inactive_ensure_marked;[exact found|apply idle|exact grouped|exact executed].
Qed.

Definition source_family_record groups i st := FamilyCache.done_recorded groups i 0 st.

Section Completion.
Variables (source : lfile) (resolved : rstate) (groups : list (list xind)).
Hypothesis checked : mutual_source_names_unique source = true.
Hypothesis resolution : mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups).
Let ds := List.rev (rs_decls resolved).
Variable watch : xind.
Hypothesis observed : In (XDInd watch) ds.
Let watched := xi_name watch.
Local Abbreviation cache := (FamilyCache.mutual_done groups watch 0).
Local Abbreviation dwp := (@owp (FamilyCache.mutual_done_pre groups watch 0)
 (FamilyCache.mutual_done_post ds groups watch 0)).
Local Definition source_family_ready st := source_family_record groups watch st.
Definition source_family_covered st names := In watched names -> source_family_ready st.

Lemma source_family_ready_frame before after :
 mutual_growth_from before (st_globals after) (st_decls after) ->
 source_family_ready before -> source_family_ready after.
Proof.
 intros [keys [prefix declarations]] [record [present metadata]].
 exists record. split;[rewrite declarations;apply in_or_app;now right|exact metadata].
Qed.
Lemma source_family_initial st name universes : cache st -> mutual_idle st ->
 dwp (initial st name universes) (okQ (fun after =>
 cache after /\ mutual_idle after /\ mutual_growth_from st (st_globals after) (st_decls after) /\
 (name = watched -> source_family_ready after))).
Proof.
 intros valid idle. unfold initial. destruct Nat.ltb;[exact I|]. unfold ensure.
 cbn [owp FamilyCache.mutual_done_pre]. split;[exact valid|].
 intros [after|error|error] response;cbn [FamilyCache.mutual_done_post okQ] in *;try exact I.
 destruct response as [executed valid_after]. split;[exact valid_after|].
 split;[eapply mutual_ensure_idle;eassumption|].
 split;[eapply mutual_ensure_state_growth;exact executed|]. intro same. subst name.
 destruct (mutual_successful_ensure_symbol ds groups st watched 0 after executed) as [sym found].
 assert (same_symbol : sym = SymI watch).
 { eapply family_owned_symbol;[eapply mutual_source_names_unique_sound;eassumption|exact observed|exact found]. }
 subst sym. apply valid_after. eapply family_idle_ensure_marked;[exact found|exact idle| |exact executed].
 intros members selected. eapply family_resolved_group_contains;
 [exact resolution|eapply mutual_source_names_unique_sound;eassumption|exact observed|exact selected].
Qed.
Lemma source_family_fold recursors action prior base :
 dwp action (okQ (fun st => cache st /\ mutual_idle st /\
  mutual_growth_from base (st_globals st) (st_decls st) /\ source_family_covered st prior)) ->
 dwp (fold_left (fun m rec => mbind m (fun st => initial st (xrec_name rec) (xrec_univs rec))) recursors action)
 (okQ (fun final => cache final /\ mutual_idle final /\
  mutual_growth_from base (st_globals final) (st_decls final) /\
  source_family_covered final (List.app prior (map xrec_name recursors)))).
Proof.
 induction recursors as [|rec rest IH] in action,prior |- *;intro ready;cbn [fold_left map].
 - now rewrite List.app_nil_r.
 - replace (List.app prior (xrec_name rec :: map xrec_name rest)) with
   (List.app (List.app prior [xrec_name rec]) (map xrec_name rest)) by (now rewrite <- List.app_assoc).
   apply IH. apply owp_mbind. eapply owp_mono;[|exact ready].
   intros [st|error|error] progress;cbn [okQ] in *;try exact I.
   destruct progress as [valid [idle [grown covered]]].
   eapply owp_mono;[|apply source_family_initial;[exact valid|exact idle]].
   intros [after|error|error] progress;cbn [okQ] in *;try exact I.
   destruct progress as [valid' [idle' [grown' now_ready]]].
   split;[exact valid'|]. split;[exact idle'|].
   split;[eapply mutual_growth_trans;eassumption|].
   intros member. apply in_app_or in member. destruct member as [earlier|[same|impossible]].
   + eapply source_family_ready_frame;[exact grown'|now apply covered].
   + now apply now_ready.
   + contradiction.
Qed.

Theorem source_family_import_step declarations : forall st,
 cache st -> mutual_idle st ->
 dwp (step_import st declarations) (okQ (fun final =>
 cache final /\ mutual_idle final /\ mutual_growth_from st (st_globals final) (st_decls final) /\
 source_family_covered final (mutual_source_requests declarations))).
Proof.
 induction declarations as [|decl rest IH];intros st valid idle.
 - apply owp_mret. split;[exact valid|]. split;[exact idle|].
   split;[apply mutual_growth_seed|intros impossible;contradiction].
 - destruct decl as [c|i|q];cbn [step_import mutual_source_requests flat_map mutual_declaration_requests].
   all: apply owp_mbind; eapply owp_mono;[|apply source_family_initial;[exact valid|exact idle]].
   all: intros [after|error|error] progress;cbn [okQ] in *;try exact I.
   all: destruct progress as [valid' [idle' [grown initial_ready]]].
   2: { apply owp_mbind. eapply owp_mono.
        2: { apply (source_family_fold (xi_recs i) (mret after) [xi_name i] st).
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
        - eapply source_family_ready_frame;[exact grown_final|now apply covered].
        - now apply tail_ready. }
   all: eapply owp_mono;[|apply IH;[exact valid'|exact idle']].
   all: intros [final|error|error] progress;cbn [okQ] in *;try exact I.
   all: destruct progress as [valid_final [idle_final [grown_final tail_ready]]].
   all: split;[exact valid_final|];split;[exact idle_final|];split;[eapply mutual_growth_trans;eassumption|].
   all: intros [same|later];[eapply source_family_ready_frame;[exact grown_final|now apply initial_ready]|now apply tail_ready].
Qed.

Lemma source_family_graph_wp a (operation : orec call cret (cret a)) value :
 orec_graph (mutual_step (symbol_table ds) groups) operation value ->
 forall Q, dwp operation Q -> Q value.
Proof.
 intro executed. induction executed;intros Q ready;cbn [owp] in ready.
 - exact ready.
 - apply IHexecuted,ready.
 - apply IHexecuted2. apply (proj2 ready).
   pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
   eapply FamilyCache.mutual_done_graph;
    [exact (family_source_symbols ds watch 0 unique observed)|
     exact (family_resolved_groups _ _ _ watch 0 resolution unique observed)|
     exact executed1|exact (proj1 ready)].
Qed.

Theorem source_family_import_completed final :
 graph (mutual_step (symbol_table ds) groups) (CImport st_init ds) (IOk final) ->
 source_family_ready final.
Proof.
 intro executed.
 assert (member : In watched (mutual_source_requests ds)).
 { unfold mutual_source_requests. apply in_flat_map. exists (XDInd watch).
   split;[exact observed|]. cbn [mutual_declaration_requests]. now left. }
 assert (progress : cache final /\ mutual_idle final /\
  mutual_growth_from st_init (st_globals final) (st_decls final) /\
  source_family_covered final (mutual_source_requests ds)).
 { eapply (source_family_graph_wp _ _ _ executed
    (okQ (fun out => cache out /\ mutual_idle out /\
     mutual_growth_from st_init (st_globals out) (st_decls out) /\
     source_family_covered out (mutual_source_requests ds)))).
   apply source_family_import_step;[apply FamilyCache.mutual_done_seed|apply mutual_init_idle]. }
 exact (proj2 (proj2 (proj2 progress)) member).
Qed.
End Completion.

(** Every completed specialization has full metadata, regardless of mask.
    Unlike [source_family_import_completed], this theorem still requires
    the final done bit; it does not cover a reference's busy shortcut. *)
Theorem source_family_done_completed source resolved groups watch mask final :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) ->
 KernameSet.mem (kn (xi_name watch) mask) (st_done final) = true ->
 FamilyCache.done_recorded groups watch mask final.
Proof.
 intros checked resolution observed executed marked.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 pose proof (FamilyCache.mutual_done_import _ _ watch mask final
  (family_source_symbols _ _ _ unique observed)
  (family_resolved_groups _ _ _ _ _ resolution unique observed) executed) as cache.
 exact (cache marked).
Qed.

Theorem source_family_reachable_cache_valid source resolved groups watch mask target :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) ->
 LeanMutualDone.mutual_call_prefix (List.rev (rs_decls resolved)) groups target _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 FamilyCache.mutual_done_pre groups watch mask target.
Proof.
 intros checked resolution observed reached.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 pose proof (family_source_symbols _ watch mask unique observed) as names.
 pose proof (family_resolved_groups _ _ _ watch mask resolution unique observed) as grouped.
 pose proof (FamilyCache.mutual_done_prefix_valid _ _ watch mask names grouped _ _ _ reached) as prefix.
 apply prefix. eapply owp_mono;[intros;exact I|].
 eapply FamilyCache.mutual_done_step_wp;
 [exact names|exact grouped|apply FamilyCache.mutual_done_seed].
Qed.

(** A reachable request with an inactive owner completes at its actual mask,
    including nonzero masks. Both fresh and cached returns are covered. *)
Theorem source_family_reachable_inactive_completed source resolved groups watch mask before after :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) ->
 LeanMutualDone.mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CEnsure before (xi_name watch) mask) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 KernameSet.mem (kn (xi_name (family_request_owner groups watch)) mask) (st_busy before) = false ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CEnsure before (xi_name watch) mask) (IOk after) ->
 FamilyCache.done_recorded groups watch mask after.
Proof.
 intros checked resolution observed reached inactive executed.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 pose proof (family_source_symbols _ watch mask unique observed) as names.
 pose proof (family_resolved_groups _ _ _ watch mask resolution unique observed) as grouped.
 assert (ready : FamilyCache.mutual_done groups watch mask before).
 { change (FamilyCache.mutual_done_pre groups watch mask (CEnsure before (xi_name watch) mask)).
   eapply source_family_reachable_cache_valid;eassumption. }
 pose proof (proj2 (FamilyCache.mutual_done_graph _ _ _ _ _ _ names grouped executed ready)) as valid.
 apply valid.
 destruct (mutual_successful_ensure_symbol _ _ _ _ _ _ executed) as [symbol found].
 assert (same : symbol = SymI watch) by (eapply family_owned_symbol;eassumption).
 subst symbol. eapply family_inactive_ensure_marked;
 [exact found|exact inactive| |exact executed].
 intros members selected. eapply family_resolved_group_contains;
 [exact resolution|exact unique|exact observed|exact selected].
Qed.

Corollary source_family_reachable_idle_completed source resolved groups watch mask before after :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) ->
 LeanMutualDone.mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CEnsure before (xi_name watch) mask) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 mutual_idle before ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CEnsure before (xi_name watch) mask) (IOk after) ->
 FamilyCache.done_recorded groups watch mask after.
Proof.
 intros checked resolution observed reached idle executed.
 eapply source_family_reachable_inactive_completed;
 [exact checked|exact resolution|exact observed|exact reached|apply idle|exact executed].
Qed.

(** No inactivity premise is required for this classification of an actual
    request. The active alternative records exactly the remaining obligation. *)
Corollary source_family_reachable_completed_or_active source resolved groups watch mask before after :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) ->
 LeanMutualDone.mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CEnsure before (xi_name watch) mask) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CEnsure before (xi_name watch) mask) (IOk after) ->
 FamilyCache.done_recorded groups watch mask after \/
 (KernameSet.mem (kn (xi_name (family_request_owner groups watch)) mask) (st_busy before) = true /\
  KernameSet.mem (kn (xi_name watch) mask) (st_done before) = false).
Proof.
 intros checked resolution observed reached executed.
 destruct (KernameSet.mem (kn (xi_name watch) mask) (st_done before)) eqn:cached.
 - left. pose proof (source_family_reachable_cache_valid _ _ _ watch mask _
     checked resolution observed reached) as valid.
   destruct (valid cached) as [record [present metadata]].
   exists record. split;[|exact metadata].
   destruct (mutual_ensure_state_growth _ _ _ _ _ _ executed) as [globals [prefix emitted]].
   rewrite emitted. apply in_or_app. now right.
 - destruct (KernameSet.mem (kn (xi_name (family_request_owner groups watch)) mask)
    (st_busy before)) eqn:active;[right;now split|left].
   eapply source_family_reachable_inactive_completed;eassumption.
Qed.

Lemma family_owner_source_and_record source resolved groups watch mask :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) ->
 In (XDInd (family_request_owner groups watch)) (List.rev (rs_decls resolved)) /\
 forall record, FamilyCache.done_record groups (family_request_owner groups watch) mask record ->
 FamilyCache.done_record groups watch mask record.
Proof.
 intros checked resolution observed.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 unfold family_request_owner.
 destruct (mutual_group_for groups (xi_name watch)) as [[|first rest]|] eqn:selected.
 - pose proof (family_resolved_group_contains _ _ _ _ _ resolution unique observed selected) as impossible.
   contradiction.
 - pose proof selected as registered. apply List.find_some in registered as [registered _].
   assert (owner_lookup : mutual_group_for groups (xi_name first) = Some (first::rest)).
   { eapply mutual_resolved_group_member_lookup;[exact resolution|exact unique|exact registered|now left]. }
   pose proof (family_resolved_group_contains _ _ _ _ _ resolution unique observed selected) as watch_member.
   split.
   + apply <- in_rev. rewrite List.rev_involutive.
     eapply mutual_resolved_group_member;[exact resolution|exact registered|now left].
   + intros record [own inventory]. split.
     * eapply inventory;[exact owner_lookup|exact watch_member].
     * intros members found peer included. rewrite selected in found. injection found as <-.
       eapply inventory;[exact owner_lookup|exact included].
 - split;[exact observed|auto].
Qed.

(** Every successful family request in an actual completed import has a
    completed inventory in that import's final state. Active temporary
    families are discharged by their enclosing builder, including requests
    for another member of the same native mutual block. *)
Theorem source_family_reachable_import_completed source resolved groups watch mask before after final :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) ->
 LeanMutualDone.mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CEnsure before (xi_name watch) mask) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CEnsure before (xi_name watch) mask) (IOk after) ->
 FamilyCache.done_recorded groups watch mask final.
Proof.
 intros checked resolution observed completed reached executed.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 destruct (KernameSet.mem (kn (xi_name (family_request_owner groups watch)) mask)
   (st_busy before)) eqn:active.
 - destruct (family_owner_source_and_record _ _ _ _ mask checked resolution observed)
     as [owner_source transfer].
   assert (marked : KernameSet.mem (kn (xi_name (family_request_owner groups watch)) mask) (st_done final) = true).
   { eapply mutual_completed_ensure_pending;[exact completed|exact reached| |].
     - apply mutual_pending_keys_spec. now left.
     - eapply mutual_import_idle;[exact completed|apply mutual_init_idle]. }
   destruct (source_family_done_completed _ _ _ _ mask _ checked resolution owner_source completed marked)
     as [record [present metadata]].
   exists record. split;[exact present|now apply transfer].
 - assert (marked : KernameSet.mem (kn (xi_name watch) mask) (st_done after) = true).
   { destruct (mutual_successful_ensure_symbol _ _ _ _ _ _ executed) as [symbol found].
     pose proof (family_owned_symbol _ _ _ unique observed found) as ->.
     eapply family_inactive_ensure_marked;[exact found|exact active| |exact executed].
     intros members selected. eapply family_resolved_group_contains;eassumption. }
   eapply source_family_done_completed;[exact checked|exact resolution|exact observed|exact completed|].
   eapply mutual_completed_ensure_result_done;[exact completed|exact reached|exact executed|exact marked].
Qed.
