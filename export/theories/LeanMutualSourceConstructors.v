(* Distributed under the terms of the MIT license. *)
(** Constructor aliases retain the completed inventory of their source
    family, including cached aliases and references through temporary blocks. *)
From Stdlib Require Import List NArith.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import LeanAst LeanNorm LeanBackInj LeanQuotient LeanTranslate LeanTranslateRun
 LeanMutualTranslate LeanMutualTranslateRun LeanMutualResolve LeanMutualDone LeanMutualBusy LeanMutualPending
 LeanMutualExecutionTrace LeanMutualTraceFlow LeanMutualRecursorEnsure LeanMutualRecursorAvailability
 LeanMutualFamilyMetadata LeanMutualFamilyDone LeanMutualSourceFamilies LeanMutualConstructorDone.
Import ListNotations.
Section Authority.
Variables (ds : list xdecl) (watch : xind) (mask : N) (watched_constructor : xctor).
Hypothesis unique : NoDup (map name_key (LeanNorm.all_names ds)).
Hypothesis observed : In (XDInd watch) ds.
Hypothesis chosen : In watched_constructor (xi_ctors watch).
Lemma constructor_source_decl d : In d ds ->
 ConstructorCache.nonrec_name mask watched_constructor (LeanNorm.xdecl_name d).
Proof.
 intros member instance same. apply kn_inj in same as [names bits].
 apply (ctor_not_decl ds d watch watched_constructor unique member observed chosen).
 symmetry. exact (f_equal name_key names).
Qed.
Lemma constructor_source_recursor i r : In (XDInd i) ds -> In r (xi_recs i) ->
 ConstructorCache.done_authority_recursor mask watched_constructor r.
Proof.
 intros owner member instance same. apply kn_inj in same as [names bits].
 apply (rec_not_ctor ds unique i r watch watched_constructor (conj owner member) observed chosen).
 exact (f_equal name_key names).
Qed.
Lemma constructor_source_inductive i : In (XDInd i) ds ->
 ConstructorCache.done_authority_inductive watch mask watched_constructor i.
Proof.
 intros member. split;[apply (constructor_source_decl (XDInd i));exact member|]. split.
 - intros c included instance same. apply kn_inj in same as [names bits].
   eapply ctor_same_owner;[exact unique|exact member|exact observed|exact included|exact chosen|exact names].
 - intros r included. now apply constructor_source_recursor with (i:=i).
Qed.
Lemma constructor_source_symbols :
 ConstructorCache.mutual_done_symbols watch mask watched_constructor (symbol_table ds).
Proof.
 intros requested sym found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key requested) (symbol_table ds)) as [actual|] eqn:lookup;
 [|discriminate]. injection found as same. subst sym.
 pose proof (symbol_table_find ds _ _ lookup) as owner.
 destruct actual as [c|i|i j|i r|q];cbn in owner |- *.
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;[reflexivity|apply (constructor_source_decl (XDConst c));exact member].
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;[reflexivity|now apply constructor_source_inductive].
 - destruct owner as [member [c [selected same]]]. split;[exact I|now apply constructor_source_inductive].
 - destruct owner as [member [included same]]. apply name_key_inj in same. subst requested.
   split;[reflexivity|]. split;[now apply constructor_source_inductive|eapply constructor_source_recursor;eassumption].
 - destruct owner as [member same]. apply name_key_inj in same. subst requested.
   split;apply (constructor_source_decl (XDQuot q));exact member.
Qed.
Lemma constructor_owned_symbol symbol :
 symbol_of (symbol_table ds) (xk_name watched_constructor) = IOk symbol ->
 exists index, symbol = SymK watch index.
Proof.
 intros found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key (xk_name watched_constructor)) (symbol_table ds)) as [actual|] eqn:lookup;
 [|discriminate]. injection found as same. subst symbol.
 pose proof (symbol_table_find ds _ _ lookup) as owner.
 destruct actual as [c|i|i j|i r|q];cbn in owner.
 - destruct owner as [member names]. exfalso.
   exact (ctor_not_decl ds (XDConst c) watch watched_constructor unique member observed chosen names).
 - destruct owner as [member names]. exfalso.
   exact (ctor_not_decl ds (XDInd i) watch watched_constructor unique member observed chosen names).
 - destruct owner as [member [c [selected names]]].
   apply name_key_inj in names. symmetry in names.
   assert (i=watch) as ->.
   { eapply ctor_same_owner;[exact unique|exact member|exact observed|eapply nth_error_In;exact selected|exact chosen|exact names]. }
   now exists j.
 - destruct owner as [member [included names]]. exfalso.
   exact (rec_not_ctor ds unique i r watch watched_constructor (conj member included) observed chosen (eq_sym names)).
 - destruct owner as [member names]. exfalso.
   exact (ctor_not_decl ds (XDQuot q) watch watched_constructor unique member observed chosen names).
Qed.
End Authority.

Lemma constructor_resolved_groups lines resolved groups watch mask c :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) -> In c (xi_ctors watch) ->
 ConstructorCache.mutual_done_groups watch mask c groups.
Proof.
 intros resolution unique observed chosen. split.
 - intros name members selected. apply List.find_some in selected as [present found].
   apply Forall_forall. intros i member. eapply constructor_source_inductive;
   [exact unique|exact observed|exact chosen|].
   apply <- in_rev. rewrite List.rev_involutive. eapply mutual_resolved_group_member;eassumption.
 - split;[eapply family_resolved_registry_layout;eassumption|].
   intros name members selected i member.
   eapply mutual_resolved_group_member_lookup;[exact resolution|exact unique| |exact member].
   apply List.find_some in selected as [present found]. exact present.
Qed.

Theorem source_constructor_done_completed source resolved groups watch c mask final :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) -> In c (xi_ctors watch) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) ->
 KernameSet.mem (kn (xk_name c) mask) (st_done final) = true ->
 FamilyCache.done_recorded groups watch mask final.
Proof.
 intros checked resolution observed chosen completed marked.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 pose proof (ConstructorCache.mutual_done_import _ _ watch mask c final
   (constructor_source_symbols _ _ _ _ unique observed chosen)
   (constructor_resolved_groups _ _ _ _ _ _ resolution unique observed chosen) completed) as cache.
 exact (cache marked).
Qed.

Lemma constructor_fresh_inactive_ensure_marked ds groups before watch c index mask after :
 NoDup (map name_key (LeanNorm.all_names ds)) -> In (XDInd watch) ds ->
 symbol_of (symbol_table ds) (xk_name c) = IOk (SymK watch index) ->
 KernameSet.mem (kn (xk_name c) mask) (st_done before) = false ->
 KernameSet.mem (kn (xi_name (family_request_owner groups watch)) mask) (st_busy before) = false ->
 (forall members, mutual_group_for groups (xi_name watch) = Some members -> In watch members) ->
 graph (mutual_step (symbol_table ds) groups) (CEnsure before (xk_name c) mask) (IOk after) ->
 KernameSet.mem (kn (xi_name watch) mask) (st_done after) = true.
Proof.
 intros unique observed found fresh inactive grouped executed.
 eapply (mutual_graph_owp _ (CEnsure before (xk_name c) mask) _ _ executed
   (okQ (fun state => KernameSet.mem (kn (xi_name watch) mask) (st_done state) = true))).
 cbn [mutual_step]. unfold mutual_ensure. rewrite found. cbn [mlift mbind orec_bind].
 unfold family_request_owner in inactive.
 destruct (mutual_group_for groups (xi_name watch)) as [members|] eqn:selected.
 - rewrite fresh. destruct members as [|first rest];cbn [nth_i mlift mbind orec_bind];try exact I.
   rewrite inactive. destruct (universe_context (xi_univs first) mask) as [[env uc]|err|err];
   cbn [mlift mbind orec_bind];try exact I. apply family_block_marks. now apply grouped.
 - unfold step_nested_ensure. rewrite found. cbn [mlift mbind orec_bind].
   unfold step_ensure. rewrite fresh,found. cbn [mlift mbind orec_bind ensure owp].
   split;[exact I|]. intros [state|err|err] called;cbn [okQ];try exact I.
   destruct (mutual_successful_ensure_symbol _ _ _ _ _ _ called) as [symbol family_found].
   pose proof (family_owned_symbol _ _ _ unique observed family_found) as ->.
   eapply (family_inactive_ensure_marked ds groups);[exact family_found| | |exact called].
   + unfold family_request_owner. now rewrite selected.
   + intros members impossible. rewrite selected in impossible. discriminate.
Qed.

Theorem source_constructor_reachable_import_completed source resolved groups watch c mask before after final :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDInd watch) (List.rev (rs_decls resolved)) -> In c (xi_ctors watch) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) ->
 mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CEnsure before (xk_name c) mask) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CEnsure before (xk_name c) mask) (IOk after) ->
 FamilyCache.done_recorded groups watch mask final.
Proof.
 intros checked resolution observed chosen completed reached executed.
 pose proof (mutual_source_names_unique_sound _ _ _ checked resolution) as unique.
 destruct (KernameSet.mem (kn (xk_name c) mask) (st_done before)) eqn:cached.
 - eapply source_constructor_done_completed;[exact checked|exact resolution|exact observed|exact chosen|exact completed|].
   eapply mutual_completed_ensure_pending;[exact completed|exact reached| |].
   + apply mutual_pending_keys_spec. now right.
   + eapply mutual_import_idle;[exact completed|apply mutual_init_idle].
 - destruct (KernameSet.mem (kn (xi_name (family_request_owner groups watch)) mask) (st_busy before)) eqn:active.
   + destruct (family_owner_source_and_record _ _ _ _ mask checked resolution observed) as [owner_source transfer].
     assert (marked : KernameSet.mem (kn (xi_name (family_request_owner groups watch)) mask) (st_done final) = true).
     { eapply mutual_completed_ensure_pending;[exact completed|exact reached| |].
       - apply mutual_pending_keys_spec. now left.
       - eapply mutual_import_idle;[exact completed|apply mutual_init_idle]. }
     destruct (source_family_done_completed _ _ _ _ mask _ checked resolution owner_source completed marked)
       as [record [present metadata]]. exists record. split;[exact present|now apply transfer].
   + destruct (mutual_successful_ensure_symbol _ _ _ _ _ _ executed) as [symbol found].
     destruct (constructor_owned_symbol _ _ _ unique observed chosen _ found) as [index ->].
     eapply source_family_done_completed;[exact checked|exact resolution|exact observed|exact completed|].
     eapply mutual_completed_ensure_result_done;[exact completed|exact reached|exact executed|].
     eapply constructor_fresh_inactive_ensure_marked;
     [exact unique|exact observed|exact found|exact cached|exact active| |exact executed].
     intros members selected. eapply family_resolved_group_contains;eassumption.
Qed.
