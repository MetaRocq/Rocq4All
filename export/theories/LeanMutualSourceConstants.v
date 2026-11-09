(* Distributed under the terms of the MIT license. *)
(** Constant source authority, reachable-cache validity, and actual traversal
    completion. Body presence is preserved, not yet body/source semantics. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanBackInj LeanNorm LeanMutualTranslate LeanMutualTranslateRun LeanMutualResolve
 LeanMutualDone LeanMutualConstantDone LeanMutualBusy LeanMutualStateGrowth
 LeanMutualRecursorEnsure LeanMutualRecursorAvailability LeanMutualImportRequests.
Import ListNotations.

Section Authority.
Variables (ds : list xdecl) (watch : xconst) (mask : N).
Hypothesis unique : NoDup (map name_key (LeanNorm.all_names ds)).
Hypothesis observed : In (XDConst watch) ds.
Let name := xc_name watch.
Let size := List.length (xc_univs watch).
Let body := ConstantCache.body_present (xc_body watch).
Lemma constant_source_other_decl d : In d ds -> d <> XDConst watch ->
 ConstantCache.nonrec_name name mask (LeanNorm.xdecl_name d).
Proof.
 intros member different instance same. apply kn_inj in same as [names masks].
 apply different. eapply (names_same ds unique d (XDConst watch));
 [exact member|exact observed|apply decl_name_in|apply decl_name_in|]. exact (f_equal name_key names).
Qed.
Lemma constant_source_constant c : In (XDConst c) ds ->
 ConstantCache.done_authority_constant name mask size body c.
Proof.
 intros member instance same. apply kn_inj in same as [names masks].
 assert (identical : XDConst c = XDConst watch).
 { eapply (names_same ds unique (XDConst c) (XDConst watch));
   [exact member|exact observed|apply decl_name_in|apply decl_name_in|]. exact (f_equal name_key names). }
 inversion identical;subst. now split.
Qed.
Lemma constant_source_constructor i c : In (XDInd i) ds -> In c (xi_ctors i) ->
 ConstantCache.done_authority_constructor name mask c.
Proof.
 intros owner member instance same. apply kn_inj in same as [names masks].
 apply (ctor_not_decl ds (XDConst watch) i c unique observed owner member).
 exact (f_equal name_key names).
Qed.
Lemma constant_source_recursor i r : In (XDInd i) ds -> In r (xi_recs i) ->
 ConstantCache.done_authority_recursor name mask r.
Proof.
 intros owner member instance same. apply kn_inj in same as [names masks].
 apply (rec_not_decl ds unique i r (XDConst watch) (conj owner member) observed).
 exact (f_equal name_key names).
Qed.
Lemma constant_source_inductive i : In (XDInd i) ds ->
 ConstantCache.done_authority_inductive name mask i.
Proof.
 intro member. split;[apply (constant_source_other_decl (XDInd i) member);discriminate|].
 split;intros;[eapply constant_source_constructor|eapply constant_source_recursor];eassumption.
Qed.
Lemma constant_source_symbols :
 ConstantCache.mutual_done_symbols name mask size body (symbol_table ds).
Proof.
 intros requested sym found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key requested) (symbol_table ds)) as [actual|] eqn:lookup;
 [|discriminate]. injection found as same. subst sym.
 pose proof (symbol_table_find ds _ _ lookup) as owner.
 destruct actual as [c|i|i j|i r|q];cbn in owner |- *.
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;[reflexivity|now apply constant_source_constant].
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;[apply (constant_source_other_decl (XDInd i) member);discriminate|now apply constant_source_inductive].
 - destruct owner as [member [c [selected same]]]. apply name_key_inj in same. subst requested.
   split;[eapply constant_source_constructor;[exact member|eapply nth_error_In;exact selected]|now apply constant_source_inductive].
 - destruct owner as [member [included same]]. apply name_key_inj in same. subst requested.
   split;[reflexivity|]. split;[now apply constant_source_inductive|eapply constant_source_recursor;eassumption].
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;apply (constant_source_other_decl (XDQuot q) member);discriminate.
Qed.
End Authority.
Lemma constant_resolved_groups lines resolved groups watch mask :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 In (XDConst watch) (List.rev (rs_decls resolved)) ->
 ConstantCache.mutual_done_groups (xc_name watch) mask groups.
Proof.
 intros resolution unique observed name members selected.
 apply List.find_some in selected as [present found]. apply Forall_forall.
 intros i member. eapply constant_source_inductive;[exact unique|exact observed|].
 apply <- in_rev. rewrite List.rev_involutive.
 eapply mutual_resolved_group_member;eassumption.
Qed.

Lemma constant_owned_symbol ds watch symbol :
 NoDup (map name_key (LeanNorm.all_names ds)) -> In (XDConst watch) ds ->
 symbol_of (symbol_table ds) (xc_name watch) = IOk symbol -> symbol = SymC watch.
Proof.
 intros unique observed found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key (xc_name watch)) (symbol_table ds)) as [actual|] eqn:lookup;
 [|discriminate]. injection found as same. subst symbol.
 pose proof (symbol_table_find ds _ _ lookup) as owned.
 destruct actual as [c|i|i j|i r|q];cbn in owned.
 - destruct owned as [member names].
   assert (identical : XDConst watch = XDConst c).
   { eapply (names_same ds unique (XDConst watch) (XDConst c));
     [exact observed|exact member|apply decl_name_in|apply decl_name_in|exact names]. }
   now inversion identical.
 - destruct owned as [member names].
   assert (impossible : XDConst watch = XDInd i).
   { eapply (names_same ds unique (XDConst watch) (XDInd i));
     [exact observed|exact member|apply decl_name_in|apply decl_name_in|exact names]. }
   discriminate impossible.
 - destruct owned as [member [c [selected names]]]. exfalso.
   assert (chosen : In c (xi_ctors i)) by (eapply nth_error_In;exact selected).
   apply (ctor_not_decl ds (XDConst watch) i c unique observed member chosen). now symmetry.
 - destruct owned as [member [included names]]. exfalso.
   exact (rec_not_decl ds unique i r (XDConst watch) (conj member included) observed (eq_sym names)).
 - destruct owned as [member names].
   assert (impossible : XDConst watch = XDQuot q).
   { eapply (names_same ds unique (XDConst watch) (XDQuot q));
     [exact observed|exact member|apply decl_name_in|apply decl_name_in|exact names]. }
   discriminate impossible.
Qed.
Lemma constant_idle_ensure_marked ds groups before c mask after :
 symbol_of (symbol_table ds) (xc_name c) = IOk (SymC c) -> mutual_idle before ->
 graph (mutual_step (symbol_table ds) groups) (CEnsure before (xc_name c) mask) (IOk after) ->
 KernameSet.mem (kn (xc_name c) mask) (st_done after) = true.
Proof.
 intros found idle executed.
 eapply (mutual_graph_owp _ (CEnsure before (xc_name c) mask) _ _ executed
   (okQ (fun state => KernameSet.mem (kn (xc_name c) mask) (st_done state) = true))).
 cbn [mutual_step]. unfold mutual_ensure. rewrite found. cbn [mlift mbind orec_bind].
 unfold step_nested_ensure. rewrite found. cbn [mlift mbind orec_bind].
 unfold step_ensure. destruct (KernameSet.mem _ _) eqn:cached;
 [apply owp_mret;exact cached|]. rewrite found. cbn [mlift mbind orec_bind symbol_univs].
 rewrite (idle (kn (xc_name c) mask)).
 destruct (universe_context (xc_univs c) mask) as [[env uctx]|error|error];
 cbn [mlift mbind orec_bind];try exact I.
 apply mutual_gwp_any_then. intros state.
 apply owp_mret. cbn [set_done st_done]. apply KernameSet.mem_spec,KernameSet.add_spec. now left.
Qed.

Definition source_constant_record c st := ConstantCache.done_recorded (xc_name c) 0
 (List.length (xc_univs c)) (ConstantCache.body_present (xc_body c)) st.

Section Completion.
Variables (source : lfile) (resolved : rstate) (groups : list (list xind)).
Hypothesis checked : mutual_source_names_unique source = true.
Hypothesis resolution : mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups).
Let ds := List.rev (rs_decls resolved).
Variable watch : xconst.
Hypothesis observed : In (XDConst watch) ds.
Let watched := xc_name watch.
Let arity := List.length (xc_univs watch).
Let has_body := ConstantCache.body_present (xc_body watch).
Local Abbreviation cache := (ConstantCache.mutual_done watched 0 arity has_body).
Local Abbreviation dwp := (@owp (ConstantCache.mutual_done_pre watched 0 arity has_body)
 (ConstantCache.mutual_done_post ds groups watched 0 arity has_body)).
Local Definition source_constant_ready st := source_constant_record watch st.
Definition source_constant_covered st names := In watched names -> source_constant_ready st.

Lemma source_constant_ready_frame before after :
 mutual_growth_from before (st_globals after) (st_decls after) ->
 source_constant_ready before -> source_constant_ready after.
Proof.
 intros [keys [prefix declarations]] [record [present metadata]].
 exists record. split;[rewrite declarations;apply in_or_app;now right|exact metadata].
Qed.
Lemma source_constant_initial st name universes : cache st -> mutual_idle st ->
 dwp (initial st name universes) (okQ (fun after =>
 cache after /\ mutual_idle after /\ mutual_growth_from st (st_globals after) (st_decls after) /\
 (name = watched -> source_constant_ready after))).
Proof.
 intros valid idle. unfold initial. destruct Nat.ltb;[exact I|]. unfold ensure.
 cbn [owp ConstantCache.mutual_done_pre]. split;[exact valid|].
 intros [after|error|error] response;cbn [ConstantCache.mutual_done_post okQ] in *;try exact I.
 destruct response as [executed valid_after]. split;[exact valid_after|].
 split;[eapply mutual_ensure_idle;eassumption|].
 split;[eapply mutual_ensure_state_growth;exact executed|]. intro same. subst name.
 destruct (mutual_successful_ensure_symbol ds groups st watched 0 after executed) as [sym found].
 assert (same_symbol : sym = SymC watch).
 { eapply constant_owned_symbol;[eapply mutual_source_names_unique_sound;eassumption|exact observed|exact found]. }
 subst sym. apply valid_after. eapply constant_idle_ensure_marked; eassumption.
Qed.
Lemma source_constant_fold recursors action prior base :
 dwp action (okQ (fun st => cache st /\ mutual_idle st /\
  mutual_growth_from base (st_globals st) (st_decls st) /\ source_constant_covered st prior)) ->
 dwp (fold_left (fun m rec => mbind m (fun st => initial st (xrec_name rec) (xrec_univs rec))) recursors action)
 (okQ (fun final => cache final /\ mutual_idle final /\
  mutual_growth_from base (st_globals final) (st_decls final) /\
  source_constant_covered final (List.app prior (map xrec_name recursors)))).
Proof.
 induction recursors as [|rec rest IH] in action,prior |- *;intro ready;cbn [fold_left map].
 - now rewrite List.app_nil_r.
 - replace (List.app prior (xrec_name rec :: map xrec_name rest)) with
   (List.app (List.app prior [xrec_name rec]) (map xrec_name rest)) by (now rewrite <- List.app_assoc).
   apply IH. apply owp_mbind. eapply owp_mono;[|exact ready].
   intros [st|error|error] progress;cbn [okQ] in *;try exact I.
   destruct progress as [valid [idle [grown covered]]].
   eapply owp_mono;[|apply source_constant_initial;[exact valid|exact idle]].
   intros [after|error|error] progress;cbn [okQ] in *;try exact I.
   destruct progress as [valid' [idle' [grown' now_ready]]].
   split;[exact valid'|]. split;[exact idle'|].
   split;[eapply mutual_growth_trans;eassumption|].
   intros member. apply in_app_or in member. destruct member as [earlier|[same|impossible]].
   + eapply source_constant_ready_frame;[exact grown'|now apply covered].
   + now apply now_ready.
   + contradiction.
Qed.

Theorem source_constant_import_step declarations : forall st,
 cache st -> mutual_idle st ->
 dwp (step_import st declarations) (okQ (fun final =>
 cache final /\ mutual_idle final /\ mutual_growth_from st (st_globals final) (st_decls final) /\
 source_constant_covered final (mutual_source_requests declarations))).
Proof.
 induction declarations as [|decl rest IH];intros st valid idle.
 - apply owp_mret. split;[exact valid|]. split;[exact idle|].
   split;[apply mutual_growth_seed|intros impossible;contradiction].
 - destruct decl as [c|i|q];cbn [step_import mutual_source_requests flat_map mutual_declaration_requests].
   all: apply owp_mbind; eapply owp_mono;[|apply source_constant_initial;[exact valid|exact idle]].
   all: intros [after|error|error] progress;cbn [okQ] in *;try exact I.
   all: destruct progress as [valid' [idle' [grown initial_ready]]].
   2: { apply owp_mbind. eapply owp_mono.
        2: { apply (source_constant_fold (xi_recs i) (mret after) [xi_name i] st).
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
        - eapply source_constant_ready_frame;[exact grown_final|now apply covered].
        - now apply tail_ready. }
   all: eapply owp_mono;[|apply IH;[exact valid'|exact idle']].
   all: intros [final|error|error] progress;cbn [okQ] in *;try exact I.
   all: destruct progress as [valid_final [idle_final [grown_final tail_ready]]].
   all: split;[exact valid_final|];split;[exact idle_final|];split;[eapply mutual_growth_trans;eassumption|].
   all: intros [same|later];[eapply source_constant_ready_frame;[exact grown_final|now apply initial_ready]|now apply tail_ready].
Qed.

Lemma source_constant_graph_wp a (operation : orec call cret (cret a)) value :
 orec_graph (mutual_step (symbol_table ds) groups) operation value ->
 forall Q, dwp operation Q -> Q value.
Proof.
 intro executed. induction executed;intros Q ready;cbn [owp] in ready.
 - exact ready.
 - apply IHexecuted,ready.
 - apply IHexecuted2. apply (proj2 ready).
   pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
   eapply ConstantCache.mutual_done_graph;
    [exact (constant_source_symbols ds watch 0 unique observed)|
     exact (constant_resolved_groups _ _ _ watch 0 resolution unique observed)|
     exact executed1|exact (proj1 ready)].
Qed.

Theorem source_constant_import_completed final :
 graph (mutual_step (symbol_table ds) groups) (CImport st_init ds) (IOk final) ->
 source_constant_ready final.
Proof.
 intro executed.
 assert (member : In watched (mutual_source_requests ds)).
 { unfold mutual_source_requests. apply in_flat_map. exists (XDConst watch).
   split;[exact observed|]. cbn [mutual_declaration_requests]. now left. }
 assert (progress : cache final /\ mutual_idle final /\
  mutual_growth_from st_init (st_globals final) (st_decls final) /\
  source_constant_covered final (mutual_source_requests ds)).
 { eapply (source_constant_graph_wp _ _ _ executed
    (okQ (fun out => cache out /\ mutual_idle out /\
     mutual_growth_from st_init (st_globals out) (st_decls out) /\
     source_constant_covered out (mutual_source_requests ds)))).
   apply source_constant_import_step;[apply ConstantCache.mutual_done_seed|apply mutual_init_idle]. }
 exact (proj2 (proj2 (proj2 progress)) member).
Qed.
End Completion.
