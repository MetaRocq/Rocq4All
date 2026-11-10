(* Distributed under the terms of the MIT license. *)
(** Completed recursor declarations survive all later translator effects.
    Final acceptance supplies key uniqueness from executable freshness checks.
    Actual completed traces discharge temporary busy references and retain
    cached constructor aliases. No caller supplies cache validity, an output
    header certificate, or additional normalization assumptions. *)
From Stdlib Require Import List NArith.
From Partial Require Import Partial Util PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes EnvironmentTyping config.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanFormat LeanQuotient LeanTranslate LeanTranslateRun LeanBack LeanBackInj
 LeanMutualTranslate LeanMutualBack LeanMutualStateGrowth LeanMutualMetadata LeanMutualRecursorMetadata
 LeanMutualRecursorFrame LeanMutualTranslateRun LeanMutualReadbackTerm LeanMutualResolve
 LeanMutualRecursorCompletion LeanNestedRecursorCompletion LeanMutualRecursorEnsure LeanMutualDone LeanMutualBusy LeanMutualRecursorAvailability LeanMutualConstantDone LeanMutualSourceConstants LeanMutualSourceFamilies LeanMutualFamilyMetadata LeanMutualFamilyDone LeanMutualSourceRecursors LeanMutualSpecializations LeanMutualExecutionTrace LeanMutualTraceFlow LeanMutualReferenceAvailability LeanMutualSourceConstructors LeanMutualQuotientDone LeanMutualQuotientMetadata LeanMutualSourceQuotients LeanMutualQuotientReadback LeanNormProps TemplateContract.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment
 TemplateKernelView TemplateNestedKernel TemplateMutualImport TemplateMutualMetadata TemplateDirectEnvCheck TemplateEnvUniverses.
Import ListNotations.

Lemma mutual_checked_declaration_fresh sprop guard worker univs retro prefix key raw checked :
 direct_global_declaration sprop guard worker univs retro prefix key raw ↦ Some checked ->
 direct_freshb key prefix = true.
Proof.
 unfold direct_global_declaration. destruct (direct_freshb key prefix) eqn:fresh; [reflexivity|].
 intro computed. apply kernel_ret_inv in computed. discriminate.
Qed.
Lemma mutual_checked_declarations_keys sprop guard worker univs retro raw checked :
 direct_global_declarations sprop guard worker univs retro raw ↦ Some checked ->
 NoDup (map fst checked) /\ map fst checked = map fst raw.
Proof.
 induction raw as [|[key decl] rest IH] in checked |- *; cbn [direct_global_declarations]; intro computed.
 - apply kernel_ret_inv in computed. inversion computed. split; constructor.
 - apply kernel_direct_bind_inv in computed as [tail [checked_tail computed]].
   apply kernel_direct_bind_inv in computed as [head [checked_head computed]].
   apply kernel_ret_inv in computed. inversion computed; subst checked.
   destruct (IH _ checked_tail) as [unique same]. cbn. split; [constructor|now rewrite same].
   + intro duplicate. apply in_map_iff in duplicate as [[other d] [equal present]]. cbn in equal. subst other.
     pose proof (mutual_checked_declaration_fresh _ _ _ _ _ _ _ _ _ checked_head) as fresh.
     unfold direct_freshb in fresh. apply forallb_forall with (x := (key,d)) in fresh; [|exact present].
     cbn in fresh. rewrite eqb_refl in fresh. discriminate.
   + exact unique.
Qed.
Theorem mutual_accepted_keys_unique {tgc : TemplateGuardChecker} sprop raw checked :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 NoDup (map fst (Env.declarations raw)) /\ NoDup (map fst (Env.declarations checked)).
Proof.
 unfold run_template_nested_kernel_environment,nested_kernel_environment,direct_global_environment.
 intro computed. destruct (on_global_univs_dec _); [|apply kernel_ret_inv in computed;discriminate].
 apply kernel_direct_bind_inv in computed as [declarations [checked_declarations computed]].
 apply kernel_ret_inv in computed. inversion computed; subst checked. cbn [Env.declarations].
 destruct (mutual_checked_declarations_keys _ _ _ _ _ _ _ checked_declarations) as [unique same].
 split; [now rewrite <- same|exact unique].
Qed.

Theorem mutual_completed_recursor_reference {tgc : TemplateGuardChecker}
 sprop raw checked before final mask r key decl :
 mutual_growth_from before (st_globals final) (st_decls final) ->
 In (key,decl) (st_decls before) ->
 mutual_recursor_record_metadata mask r (key,decl) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 univ_arity (benv_of checked) false (kn_rec (xrec_name r) mask) mask =
 Some (List.length (xrec_univs r)).
Proof.
 intros [_ [prefix extended]] present header declarations accepted.
 pose proof (mutual_accepted_keys_unique sprop raw checked accepted) as [raw_unique checked_unique].
 assert (record_in_raw : In (key,decl) (Env.declarations raw)).
 { rewrite declarations,extended. apply in_or_app. now right. }
 assert (read : univ_arity (benv_of raw) false (kn_rec (xrec_name r) mask) mask =
  Some (List.length (xrec_univs r))).
 { eapply mutual_recursor_reference_arity; [exact header|]. now apply In_lookup. }
 pose proof (run_template_nested_kernel_environment_view sprop raw checked accepted) as [view constraints].
 rewrite view. eapply mutual_metadata_univ_arity; [apply mutual_kernel_environment_metadata|exact read].
Qed.

Definition mutual_emitted_snapshot (raw : Env.global_env) (st : istate) : Env.global_env :=
 {| Env.universes := Env.universes raw; Env.declarations := st_decls st;
    Env.retroknowledge := Env.retroknowledge raw |}.

Theorem mutual_completed_inventory_frame {tgc : TemplateGuardChecker}
 sprop raw checked before final :
 mutual_growth_from before (st_globals final) (st_decls final) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 mutual_back_metadata (benv_of (mutual_emitted_snapshot raw before)) (benv_of checked).
Proof.
 intros [_ [prefix extended]] declarations accepted.
 pose proof (mutual_accepted_keys_unique sprop raw checked accepted) as [unique checked_unique].
 assert (raw_frame : mutual_back_metadata (benv_of (mutual_emitted_snapshot raw before)) (benv_of raw)).
 { intros key decl found. exists decl. split; [|apply mutual_decl_metadata_refl].
   change (lookup (benv_of raw) key = Some decl). apply In_lookup; [exact unique|].
   apply lookup_In in found. cbn [mutual_emitted_snapshot Env.declarations] in found.
   rewrite declarations,extended. apply in_or_app. now right. }
 pose proof (run_template_nested_kernel_environment_view sprop raw checked accepted) as [view constraints].
 rewrite view. eapply mutual_global_metadata_trans; [exact raw_frame|apply mutual_kernel_environment_metadata].
Qed.

Corollary mutual_completed_inventory_read {tgc : TemplateGuardChecker}
 sprop raw checked before final be t source :
 mutual_growth_from before (st_globals final) (st_decls final) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 mutual_lean_of_term (benv_of (mutual_emitted_snapshot raw before)) be t = Some source ->
 mutual_lean_of_term (benv_of checked) be t = Some source.
Proof.
 intros grown declarations accepted read. eapply mutual_metadata_read; [|exact read].
 eapply mutual_completed_inventory_frame; eassumption.
Qed.

Corollary mutual_later_import_reference_frame {tgc : TemplateGuardChecker}
 sprop raw checked
 syms groups before declarations final :
 graph (mutual_step syms groups) (CImport before declarations) (IOk final) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 mutual_back_metadata (benv_of (mutual_emitted_snapshot raw before)) (benv_of checked).
Proof.
 intros executed output accepted. eapply (mutual_completed_inventory_frame sprop raw checked before final);
 [eapply mutual_import_state_growth;exact executed|exact output|exact accepted].
Qed.

Lemma mutual_recursor_inventory_member mask ordered records r :
 Forall2 (mutual_recursor_record_metadata mask) ordered records -> In r ordered ->
 exists key decl, In (key,decl) records /\ mutual_recursor_record_metadata mask r (key,decl).
Proof.
 intro headers. induction headers as [|head [key decl] rest records header headers IH]; intro member;
 [contradiction|]. destruct member as [<-|member].
 - exists key,decl. split; [now left|exact header].
 - destruct (IH member) as [key' [decl' [present metadata]]].
   exists key',decl'. split; [now right|exact metadata].
Qed.

Definition mutual_future_group_references {tgc : TemplateGuardChecker}
 sprop mask first before : Prop :=
 forall final raw checked,
 mutual_growth_from before (st_globals final) (st_decls final) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 forall r, In r (xi_recs first) ->
 univ_arity (benv_of checked) false (kn_rec (xrec_name r) mask) mask =
 Some (List.length (xrec_univs r)).

Theorem mutual_build_recursors_future_references {tgc : TemplateGuardChecker}
 sprop ds groups st env uctx mask first ns :
 universe_context ns mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length ns)) = 0%N ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups)) _
 (build_mutual_recursors st env uctx mask first)
 (okQ (mutual_future_group_references sprop mask first)).
Proof.
 intros context bounded. eapply owp_mono.
 2: { eapply mutual_build_recursors_record_metadata; eassumption. }
 intros [after|err|err] emitted; cbn [okQ] in *; try exact I.
 destruct emitted as [ordered [records [prior [output [covered headers]]]]].
 intros final raw checked grown declarations accepted r member.
 destruct (mutual_recursor_inventory_member _ _ _ _ headers (covered r member))
  as [key [decl [present metadata]]].
 eapply (mutual_completed_recursor_reference sprop raw checked after final mask r key decl);
 [exact grown| |exact metadata|exact declarations|exact accepted].
 rewrite output. apply in_or_app. left. now apply -> in_rev.
Qed.

Corollary mutual_completed_recursor_after_translation {tgc : TemplateGuardChecker}
 sprop raw checked
 syms groups before expression_env expression term final mask r key decl :
 graph (mutual_step syms groups) (CTranslate before expression_env expression) (IOk (term,final)) ->
 In (key,decl) (st_decls before) -> mutual_recursor_record_metadata mask r (key,decl) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 univ_arity (benv_of checked) false (kn_rec (xrec_name r) mask) mask =
 Some (List.length (xrec_univs r)).
Proof.
 intros executed present header output accepted. eapply (mutual_completed_recursor_reference sprop raw checked before final mask r key decl);
 [eapply mutual_translate_state_growth;exact executed|exact present|exact header|exact output|exact accepted].
Qed.

Lemma mutual_source_entry_lookup {A} (members : list A) j member :
 nth_error members j = Some member -> forall offset,
 nth_error (combine (seq offset (List.length members)) members) j = Some (offset+j,member).
Proof.
 induction members as [|head rest IH] in j |- *; destruct j; cbn; intro selected;
 try discriminate; intro offset.
 - inversion selected; subst. cbn. now rewrite Nat.add_0_r.
 - cbn. rewrite (IH _ selected (S offset)). now rewrite Nat.add_succ_r.
Qed.

Theorem mutual_completed_family_references {tgc : TemplateGuardChecker}
 sprop raw checked
 ds groups env uctx mask first members before final j i :
 universe_context (xi_univs first) mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length (xi_univs first))) = 0%N ->
 mutual_block_emitted ds groups env uctx mask first members before ->
 nth_error members j = Some i ->
 mutual_growth_from before (st_globals final) (st_decls final) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 let owner := kn (xi_name first) mask in
 univ_arity (benv_of checked) true owner mask = Some (List.length (xi_univs i)) /\
 mutual_ind_name (benv_of checked) (mkInd owner j) = Some (LeanNorm.canon_name (xi_name i)) /\
 (forall k c, nth_error (xi_ctors i) k = Some c ->
   mutual_ctor_name (benv_of checked) (mkInd owner j) k = Some (LeanNorm.canon_name (xk_name c))).
Proof.
 intros context bounded [params [bodies [tail [output [related approved]]]]]
  selected [_ [prefix extended]] declarations accepted. cbn zeta.
 pose proof (mutual_source_entry_lookup _ _ _ selected 0) as entry. cbn [Nat.add] in entry.
 destruct (Forall2_nth_error_Some j (j,i) related entry) as [body [body_at source]].
 assert (same_arity : List.length (xi_univs i) = List.length (xi_univs first)).
 { destruct source as [arity [ctors [arity_source rest]]].
   destruct arity_source as [parameters [universes rest']]. now apply forallb2_length in universes. }
 pose proof (mutual_accepted_keys_unique sprop raw checked accepted) as [unique checked_unique].
 assert (found : lookup (benv_of raw) (kn (xi_name first) mask) = Some
   (Env.InductiveDecl {| Env.ind_finite := Finite; Env.ind_npars := xi_nparams first;
     Env.ind_npars_rec := xi_nparams first; Env.ind_params := List.rev params;
     Env.ind_bodies := bodies; Env.ind_universes := uctx; Env.ind_variance := None |})).
 { apply In_lookup; [exact unique|]. rewrite declarations,extended,output.
   apply in_or_app. right. now left. }
 destruct (mutual_family_reference_metadata ds groups env first _ params j i body
   (benv_of raw) _ mask uctx source found body_at eq_refl context
   ltac:(now rewrite same_arity)) as [arity [name constructors]].
 pose proof (run_template_nested_kernel_environment_view sprop raw checked accepted) as [view constraints].
 rewrite view. pose proof (mutual_kernel_environment_metadata raw) as frame.
 split; [eapply mutual_metadata_univ_arity;eassumption|]. split.
 - eapply mutual_metadata_ind_name; eassumption.
 - intros k c at_ctor. eapply mutual_metadata_ctor_name; [exact frame|now apply constructors].
Qed.

Definition mutual_future_family_references {tgc : TemplateGuardChecker}
 sprop mask first members before : Prop :=
 forall final raw checked,
 mutual_growth_from before (st_globals final) (st_decls final) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 forall j i, nth_error members j = Some i ->
 let owner := kn (xi_name first) mask in
 univ_arity (benv_of checked) true owner mask = Some (List.length (xi_univs i)) /\
 mutual_ind_name (benv_of checked) (mkInd owner j) = Some (LeanNorm.canon_name (xi_name i)) /\
 (forall k c, nth_error (xi_ctors i) k = Some c ->
   mutual_ctor_name (benv_of checked) (mkInd owner j) k = Some (LeanNorm.canon_name (xk_name c))).

Theorem mutual_build_inductive_future_references {tgc : TemplateGuardChecker}
 sprop ds groups st env uctx mask first members :
 universe_context (xi_univs first) mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length (xi_univs first))) = 0%N ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups)) _
 (mutual_build_inductive st env uctx mask first members)
 (okQ (mutual_future_family_references sprop mask first members)).
Proof.
 intros context bounded. eapply owp_mono.
 2: { apply mutual_build_inductive_source. }
 intros [after|err|err] source; cbn [okQ] in *; try exact I.
 intros final raw checked grown output accepted j i selected.
 eapply (mutual_completed_family_references sprop raw checked);
 eassumption.
Qed.

Lemma mutual_future_recursor_frame {tgc : TemplateGuardChecker}
 sprop mask first before after :
 mutual_future_group_references sprop mask first before ->
 mutual_growth_from before (st_globals after) (st_decls after) ->
 mutual_future_group_references sprop mask first after.
Proof.
 intros ready advanced final raw checked future output accepted r member.
 apply (ready final raw checked); [eapply mutual_growth_trans;eassumption|exact output|exact accepted|exact member].
Qed.
Lemma mutual_future_family_frame {tgc : TemplateGuardChecker}
 sprop mask first members before after :
 mutual_future_family_references sprop mask first members before ->
 mutual_growth_from before (st_globals after) (st_decls after) ->
 mutual_future_family_references sprop mask first members after.
Proof.
 intros ready advanced final raw checked future output accepted j i member.
 apply (ready final raw checked); [eapply mutual_growth_trans;eassumption|exact output|exact accepted|exact member].
Qed.
Corollary mutual_future_recursor_after_translate {tgc : TemplateGuardChecker}
 sprop mask first
 syms groups before env expression term after :
 mutual_future_group_references sprop mask first before ->
 graph (mutual_step syms groups) (CTranslate before env expression) (IOk (term,after)) ->
 mutual_future_group_references sprop mask first after.
Proof.
 intros ready executed. eapply mutual_future_recursor_frame; [exact ready|].
 eapply mutual_translate_state_growth;exact executed.
Qed.
Corollary mutual_future_family_after_translate {tgc : TemplateGuardChecker}
 sprop mask first members
 syms groups before env expression term after :
 mutual_future_family_references sprop mask first members before ->
 graph (mutual_step syms groups) (CTranslate before env expression) (IOk (term,after)) ->
 mutual_future_family_references sprop mask first members after.
Proof.
 intros ready executed. eapply mutual_future_family_frame; [exact ready|].
 eapply mutual_translate_state_growth;exact executed.
Qed.

Corollary mutual_duplicate_emission_prevents_acceptance {tgc : TemplateGuardChecker}
 sprop raw checked key first second tail :
 Env.declarations raw = (key,first)::(key,second)::tail ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked -> False.
Proof.
 intros output accepted. destruct (mutual_accepted_keys_unique _ _ _ accepted) as [unique _].
 rewrite output in unique. inversion unique; subst. apply H1. now left.
Qed.
Corollary mutual_completed_record_unique {tgc : TemplateGuardChecker}
 sprop raw checked before final key original later :
 mutual_growth_from before (st_globals final) (st_decls final) ->
 In (key,original) (st_decls before) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 In (key,later) (Env.declarations raw) -> later = original.
Proof.
 intros [_ [prefix extended]] old output accepted present.
 destruct (mutual_accepted_keys_unique _ _ _ accepted) as [unique _].
 assert (old_present : In (key,original) (Env.declarations raw)).
 { rewrite output,extended. apply in_or_app. now right. }
 pose proof (In_lookup _ _ _ unique old_present) as original_lookup.
 pose proof (In_lookup _ _ _ unique present) as later_lookup. congruence.
Qed.

(** Fresh calls need no assumed completed-record or output-header witness. *)
Theorem mutual_fresh_ensure_accepted_reference {tgc : TemplateGuardChecker}
 sprop raw checked f resolved groups before after final name mask i r members first :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk (SymR i r) ->
 mutual_group_for groups (xi_name i) = Some members -> nth_i members 0 = IOk first ->
 KernameSet.mem (kn name mask) (st_done before) = false ->
 KernameSet.mem (kn name mask) (st_busy before) = false ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
  (CEnsure before name mask) (IOk after) ->
 mutual_growth_from after (st_globals final) (st_decls final) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 univ_arity (benv_of checked) false (kn_rec (xrec_name r) mask) mask =
 Some (List.length (xrec_univs r)).
Proof.
 intros source resolution symbol grouped headed fresh idle bounded ensured growth declarations accepted.
 destruct (mutual_fresh_requested_completed_graph _ _ _ _ _ _ _ _ _ _ _
   source resolution symbol grouped headed fresh idle bounded ensured)
  as [done [[key decl] [present metadata]]].
 eapply mutual_completed_recursor_reference; eassumption.
Qed.

(** Ordinary, ordered-nested and native mutual fresh recursor calls. *)
Theorem mutual_fresh_recursor_accepted_reference {tgc : TemplateGuardChecker}
 sprop raw checked f resolved groups before after final name mask first r :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk (SymR first r) ->
 KernameSet.mem (kn name mask) (st_done before) = false ->
 KernameSet.mem (kn name mask) (st_busy before) = false ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
  (CEnsure before name mask) (IOk after) ->
 mutual_growth_from after (st_globals final) (st_decls final) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 univ_arity (benv_of checked) false (kn_rec (xrec_name r) mask) mask =
 Some (List.length (xrec_univs r)).
Proof.
 intros source resolution symbol fresh idle bounded ensured growth declarations accepted.
 assert (completed : KernameSet.mem (kn name mask) (st_done after) = true /\
   exists record, In record (st_decls after) /\ mutual_recursor_record_metadata mask r record).
 { eapply (mutual_graph_owp _ (CEnsure before name mask) _ _ ensured
    (okQ (fun after => KernameSet.mem (kn name mask) (st_done after) = true /\
     exists record, In record (st_decls after) /\ mutual_recursor_record_metadata mask r record))).
   eapply mutual_fresh_recursor_completion; eassumption. }
 destruct completed as [done [[key decl] [present metadata]]].
 eapply mutual_completed_recursor_reference; eassumption.
Qed.

Theorem mutual_done_cache_accepted_references {tgc : TemplateGuardChecker} sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 raw.(Env.declarations) = st_decls final /\
 (forall owner r mask, rec_in (List.rev (rs_decls resolved)) owner r ->
  N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
  KernameSet.mem (kn (xrec_name r) mask) (st_done final) = true ->
  univ_arity (benv_of checked) false (kn_rec (xrec_name r) mask) mask =
    Some (List.length (xrec_univs r))).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_done_cache sprop input checked unique accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [trace [decls [checked_run completed]]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|].
 intros owner r mask observed bounded marked.
 destruct (completed owner r mask observed bounded marked) as [[key decl] [present metadata]].
 eapply (mutual_completed_recursor_reference sprop raw checked final final mask r key decl);
 [apply mutual_growth_seed|exact present|exact metadata|exact decls|exact checked_run].
Qed.

(** Freshness is derived by case analysis: a reachable idle cached request
    already has a completed record; otherwise the actual fresh producer emits it. *)
Theorem mutual_reachable_recursor_accepted_reference {tgc : TemplateGuardChecker}
 sprop raw checked f resolved groups before after final owner r mask :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) ->
 rec_in (List.rev (rs_decls resolved)) owner r ->
 N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
 mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CEnsure before (xrec_name r) mask) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
      (CImport st_init (List.rev (rs_decls resolved)))) ->
 mutual_idle before ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CEnsure before (xrec_name r) mask) (IOk after) ->
 mutual_growth_from after (st_globals final) (st_decls final) ->
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 univ_arity (benv_of checked) false (kn_rec (xrec_name r) mask) mask =
   Some (List.length (xrec_univs r)).
Proof.
 intros unique resolution observed bounded reached idle executed growth declarations accepted.
 destruct (mutual_reachable_idle_recursor_completed f resolved groups before owner r mask after
   unique resolution observed bounded reached idle executed) as [[key decl] [present metadata]].
 eapply (mutual_completed_recursor_reference sprop raw checked after final mask r key decl);
 [exact growth|exact present|exact metadata|exact declarations|exact accepted].
Qed.

(** Every original source recursor has a usable reference in accepted output.
    There is no supplied request/prefix/idle/cache/done/output-record premise. *)
Theorem run_mutual_import_source_recursor_references {tgc : TemplateGuardChecker} sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 (forall owner r, rec_in (List.rev (rs_decls resolved)) owner r ->
   univ_arity (benv_of checked) false (kn_rec (xrec_name r) 0) 0 =
     Some (List.length (xrec_univs r))).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_completed_source_recursors sprop input checked unique accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [decls [checked_run completed]]]]]]]]].
 exists f,resolved,groups. split;[exact parsed|]. split;[exact resolution|].
 intros owner r observed. destruct (completed owner r observed) as [[key decl] [present metadata]].
 eapply (mutual_completed_recursor_reference sprop raw checked final final 0 r key decl);
 [apply mutual_growth_seed|exact present|exact metadata|exact decls|exact checked_run].
Qed.

Lemma mutual_kernel_constant_body univs retro prefix key c body :
 Env.cst_body c = Some body ->
 exists viewed value, kernel_decl_view univs retro prefix key (Env.ConstantDecl c) = Env.ConstantDecl viewed /\
   Env.cst_body viewed = Some value.
Proof.
 intro original. unfold kernel_decl_view. destruct (direct_registered_tags retro key) as [|tag tags].
 - eexists. eexists. split;[reflexivity|].
   unfold kernel_constant_view,TemplateDirectDeclarationCheck.direct_constant_view.
   cbn [Env.cst_body]. now rewrite original.
 - exists c,body. split;[reflexivity|exact original].
Qed.
Lemma mutual_kernel_decls_constant_body univs retro declarations key c body :
 In (key,Env.ConstantDecl c) declarations -> Env.cst_body c = Some body ->
 exists viewed value, In (key,Env.ConstantDecl viewed) (kernel_decls_view univs retro declarations) /\
   Env.cst_body viewed = Some value.
Proof.
 induction declarations as [|[name decl] rest IH];intros present original;[contradiction|].
 cbn [kernel_decls_view]. destruct present as [same|present].
 - inversion same;subst name decl.
   destruct (mutual_kernel_constant_body univs retro (kernel_decls_view univs retro rest) key c body original)
    as [viewed [value [equation defined]]].
   exists viewed,value. split;[left;now rewrite equation|exact defined].
 - destruct (IH present original) as [viewed [value [included defined]]].
   exists viewed,value. split;[now right|exact defined].
Qed.

Theorem run_mutual_import_source_recursor_bodies {tgc : TemplateGuardChecker} sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 (forall owner r, rec_in (List.rev (rs_decls resolved)) owner r ->
   exists c body,
     lookup (benv_of checked) (kn_rec (xrec_name r) 0) = Some (Env.ConstantDecl c) /\
     Env.cst_body c = Some body /\
     univ_arity (benv_of checked) false (kn_rec (xrec_name r) 0) 0 =
       Some (List.length (xrec_univs r))).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_completed_source_recursors sprop input checked unique accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [decls [checked_run completed]]]]]]]]].
 exists f,resolved,groups. split;[exact parsed|]. split;[exact resolution|].
 intros owner r observed.
 destruct (completed owner r observed) as [[key decl] [present metadata]].
 pose proof (mutual_completed_recursor_reference sprop raw checked final final 0 r key decl
   (mutual_growth_seed _) present metadata decls checked_run) as arity.
 destruct metadata as [name [c [body [same [defined header]]]]]. cbn [fst snd] in same,name.
 subst key decl.
 destruct (mutual_kernel_decls_constant_body (Env.universes raw) (Env.retroknowledge raw)
    (Env.declarations raw) (kn_rec (xrec_name r) 0) c body)
  as [viewed [value [included value_defined]]];[now rewrite decls|exact defined|].
 pose proof (proj1 (run_template_nested_kernel_environment_view _ _ _ checked_run)) as checked_view.
 assert (member : In (kn_rec (xrec_name r) 0,Env.ConstantDecl viewed) (Env.declarations checked)).
 { now rewrite checked_view. }
 exists viewed,value. split.
 - exact (LeanBackInj.In_lookup checked _ _ (proj2 (mutual_accepted_keys_unique _ _ _ checked_run)) member).
 - now split.
Qed.

Lemma mutual_kernel_constant_presence univs retro prefix key c :
 exists viewed, kernel_decl_view univs retro prefix key (Env.ConstantDecl c) = Env.ConstantDecl viewed /\
 ConstantCache.body_present (Env.cst_body viewed) = ConstantCache.body_present (Env.cst_body c).
Proof.
 unfold kernel_decl_view. destruct (direct_registered_tags retro key) as [|tag tags].
 - eexists. split;[reflexivity|].
   unfold kernel_constant_view,TemplateDirectDeclarationCheck.direct_constant_view.
   cbn [Env.cst_body]. destruct (Env.cst_body c);reflexivity.
 - exists c. now split.
Qed.
Lemma mutual_kernel_decls_constant_presence univs retro declarations key c :
 In (key,Env.ConstantDecl c) declarations ->
 exists viewed, In (key,Env.ConstantDecl viewed) (kernel_decls_view univs retro declarations) /\
 ConstantCache.body_present (Env.cst_body viewed) = ConstantCache.body_present (Env.cst_body c).
Proof.
 induction declarations as [|[name decl] rest IH];intro present;[contradiction|].
 cbn [kernel_decls_view]. destruct present as [same|present].
 - inversion same;subst name decl.
   destruct (mutual_kernel_constant_presence univs retro (kernel_decls_view univs retro rest) key c)
    as [viewed [equation shape]]. exists viewed. split;[left;now rewrite equation|exact shape].
 - destruct (IH present) as [viewed [included shape]]. exists viewed. split;[now right|exact shape].
Qed.

Theorem run_mutual_import_source_constant_references {tgc : TemplateGuardChecker} sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 (forall source, In (XDConst source) (List.rev (rs_decls resolved)) ->
   exists c, lookup (benv_of checked) (kn (xc_name source) 0) = Some (Env.ConstantDecl c) /\
   ConstantCache.body_present (Env.cst_body c) = ConstantCache.body_present (xc_body source) /\
   univ_arity (benv_of checked) false (kn (xc_name source) 0) 0 = Some (List.length (xc_univs source))).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_completed_source_constants sprop input checked unique accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [decls [checked_run completed]]]]]]]]].
 exists f,resolved,groups. split;[exact parsed|]. split;[exact resolution|].
 intros source observed.
 destruct (completed source observed) as [[key decl] [present [name [c [same [shape header]]]]]].
 cbn [fst snd] in same,name. subst key decl.
 assert (raw_found : lookup (benv_of raw) (kn (xc_name source) 0) = Some (Env.ConstantDecl c)).
 { apply (LeanBackInj.In_lookup raw _ _ (proj1 (mutual_accepted_keys_unique _ _ _ checked_run))).
   now rewrite decls. }
 assert (arity : univ_arity (benv_of raw) false (kn (xc_name source) 0) 0 =
   Some (List.length (xc_univs source))).
 { unfold univ_arity. rewrite raw_found. cbn.
   rewrite (done_source_arity_bounded (xc_univs source) 0 (N.shiftr_0_l _)) in header.
   unfold mutual_universe_arity in header. destruct (Env.cst_universes c) as [|[names constraints]];cbn in *;now rewrite header. }
 destruct (mutual_kernel_decls_constant_presence (Env.universes raw) (Env.retroknowledge raw)
    (Env.declarations raw) (kn (xc_name source) 0) c) as [viewed [included viewed_shape]];
 [now rewrite decls|].
 pose proof (proj1 (run_template_nested_kernel_environment_view _ _ _ checked_run)) as checked_view.
 assert (member : In (kn (xc_name source) 0,Env.ConstantDecl viewed) (Env.declarations checked)).
 { now rewrite checked_view. }
 exists viewed. split.
 - exact (LeanBackInj.In_lookup checked _ _ (proj2 (mutual_accepted_keys_unique _ _ _ checked_run)) member).
 - split;[now rewrite viewed_shape|]. rewrite checked_view.
   eapply mutual_metadata_univ_arity;[apply mutual_kernel_environment_metadata|exact arity].
Qed.

(** Full source family/constructor inventories survive the checked view.
    Availability is established by the import execution, including cached
    families and every member of explicit or nested-generated mutual groups. *)
Lemma mutual_record_family_references {tgc : TemplateGuardChecker}
 sprop raw checked final source mask target record :
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 In record (st_decls final) ->
 family_record_metadata mask source target record ->
 N.shiftr mask (N.of_nat (List.length (xi_univs source))) = 0%N ->
 univ_arity (benv_of checked) true target.(inductive_mind) mask = Some (List.length (xi_univs source)) /\
 mutual_ind_name (benv_of checked) target = Some (LeanNorm.canon_name (xi_name source)) /\
 (forall k c, nth_error (xi_ctors source) k = Some c ->
   mutual_ctor_name (benv_of checked) target k = Some (LeanNorm.canon_name (xk_name c))).
Proof.
 intros declarations accepted present metadata bounded. destruct record as [key decl].
 assert (found : lookup (benv_of raw) key = Some decl).
 { apply (LeanBackInj.In_lookup raw _ _ (proj1 (mutual_accepted_keys_unique _ _ _ accepted))).
   now rewrite declarations. }
 destruct (family_record_reference _ _ _ _ _ _ metadata bounded found) as [arity [name ctors]].
 pose proof (run_template_nested_kernel_environment_view sprop raw checked accepted) as [view constraints].
 rewrite view. pose proof (mutual_kernel_environment_metadata raw) as frame.
 split;[eapply mutual_metadata_univ_arity;eassumption|]. split.
 - eapply mutual_metadata_ind_name;eassumption.
 - intros k c selected. eapply mutual_metadata_ctor_name;[exact frame|now apply ctors].
Qed.

Theorem run_mutual_import_source_family_references {tgc : TemplateGuardChecker} sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 (forall source, In (XDInd source) (List.rev (rs_decls resolved)) ->
   let target := family_reference_target groups source 0 in
   univ_arity (benv_of checked) true target.(inductive_mind) 0 = Some (List.length (xi_univs source)) /\
   mutual_ind_name (benv_of checked) target = Some (LeanNorm.canon_name (xi_name source)) /\
   (forall k c, nth_error (xi_ctors source) k = Some c ->
     mutual_ctor_name (benv_of checked) target k = Some (LeanNorm.canon_name (xk_name c)))).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_completed_source_families sprop input checked unique accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [decls [checked_run completed]]]]]]]]].
 exists f,resolved,groups. split;[exact parsed|]. split;[exact resolution|].
 intros source observed. destruct (completed source observed) as [record [present [metadata peers]]].
 eapply mutual_record_family_references;
 [exact decls|exact checked_run|exact present|exact metadata|apply N.shiftr_0_l].
Qed.

(** All completed family specializations from the actual accepted run.
    The final state is derived internally. This does not assert that every
    reference through an active temporary family has already been settled. *)
Theorem run_mutual_import_completed_family_specializations {tgc : TemplateGuardChecker}
 sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 Env.declarations raw = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall source mask, In (XDInd source) (List.rev (rs_decls resolved)) ->
   KernameSet.mem (kn (xi_name source) mask) (st_done final) = true ->
   N.shiftr mask (N.of_nat (List.length (xi_univs source))) = 0%N ->
   let target := family_reference_target groups source mask in
   univ_arity (benv_of checked) true target.(inductive_mind) mask = Some (List.length (xi_univs source)) /\
   mutual_ind_name (benv_of checked) target = Some (LeanNorm.canon_name (xi_name source)) /\
   (forall k c, nth_error (xi_ctors source) k = Some c ->
     mutual_ctor_name (benv_of checked) target k = Some (LeanNorm.canon_name (xk_name c)))).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_owned_trace sprop input checked accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [trace [decls [owned checked_run]]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros source mask observed marked bounded.
 destruct (source_family_done_completed f resolved groups source mask final
   (unique f parsed) resolution observed trace marked) as [record [present [metadata peers]]].
 eapply mutual_record_family_references;
 [exact decls|exact checked_run|exact present|exact metadata|exact bounded].
Qed.

(** Actual completed import execution supplies both the final records and
    their checked interpretation. No inactivity or final-cache premise is
    required for a reachable successful family request. *)
Theorem run_mutual_import_reachable_family_references {tgc : TemplateGuardChecker}
 sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 Env.declarations raw = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall source mask before after,
   In (XDInd source) (List.rev (rs_decls resolved)) ->
   LeanMutualDone.mutual_call_prefix (List.rev (rs_decls resolved)) groups
     (CEnsure before (xi_name source) mask) _
     (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
       (CImport st_init (List.rev (rs_decls resolved)))) ->
   graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
     (CEnsure before (xi_name source) mask) (IOk after) ->
   N.shiftr mask (N.of_nat (List.length (xi_univs source))) = 0%N ->
   let target := family_reference_target groups source mask in
   univ_arity (benv_of checked) true target.(inductive_mind) mask = Some (List.length (xi_univs source)) /\
   mutual_ind_name (benv_of checked) target = Some (LeanNorm.canon_name (xi_name source)) /\
   (forall k c, nth_error (xi_ctors source) k = Some c ->
     mutual_ctor_name (benv_of checked) target k = Some (LeanNorm.canon_name (xk_name c)))).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_owned_trace sprop input checked accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [trace [decls [owned checked_run]]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros source mask before after observed reached ensured bounded.
 destruct (source_family_reachable_import_completed _ _ _ _ _ _ _ _
   (unique f parsed) resolution observed trace reached ensured)
   as [record [present [metadata peers]]].
 eapply mutual_record_family_references;
 [exact decls|exact checked_run|exact present|exact metadata|exact bounded].
Qed.

Theorem run_mutual_import_reachable_specialization_records {tgc : TemplateGuardChecker}
 sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 Env.declarations raw = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall c mask before after,
   In (XDConst c) (List.rev (rs_decls resolved)) ->
   LeanMutualDone.mutual_call_prefix (List.rev (rs_decls resolved)) groups
     (CEnsure before (xc_name c) mask) _
     (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
       (CImport st_init (List.rev (rs_decls resolved)))) ->
   graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
     (CEnsure before (xc_name c) mask) (IOk after) ->
   ConstantCache.done_recorded (xc_name c) mask (List.length (xc_univs c))
     (ConstantCache.body_present (xc_body c)) final) /\
 (forall owner r mask before after,
   rec_in (List.rev (rs_decls resolved)) owner r ->
   N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
   LeanMutualDone.mutual_call_prefix (List.rev (rs_decls resolved)) groups
     (CEnsure before (xrec_name r) mask) _
     (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
       (CImport st_init (List.rev (rs_decls resolved)))) ->
   graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
     (CEnsure before (xrec_name r) mask) (IOk after) ->
   exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_owned_trace sprop input checked accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [trace [decls [owned checked_run]]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 split.
 - intros c mask before after observed reached ensured.
   eapply source_constant_reachable_import_completed;eassumption || exact (unique f parsed).
 - intros owner r mask before after observed bounded reached ensured.
   eapply source_recursor_reachable_import_completed;eassumption || exact (unique f parsed).
Qed.

(** Import-wide family and constructor references, including cached aliases
    and active temporary mutual members. Masks and exact addresses come from
    the actual reference translation, with no caller-supplied cache witness. *)
Theorem run_mutual_import_translated_family_references {tgc : TemplateGuardChecker}
 sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 Env.declarations raw = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall source constructor before env name us t after,
   In (XDInd source) (List.rev (rs_decls resolved)) ->
   symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk (family_symbol source constructor) ->
   mutual_call_prefix (List.rev (rs_decls resolved)) groups
     (CTranslate before env (XConst name us)) _
     (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
       (CImport st_init (List.rev (rs_decls resolved)))) ->
   graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
     (CTranslate before env (XConst name us)) (IOk (t,after)) ->
   exists sorts instance,
     imap (level env) us = IOk sorts /\
     let mask := sort_mask sorts in
     let target := family_reference_target groups source mask in
     t = family_reference_value target constructor instance /\
     univ_arity (benv_of checked) true target.(inductive_mind) mask = Some (List.length (xi_univs source)) /\
     mutual_ind_name (benv_of checked) target = Some (LeanNorm.canon_name (xi_name source)) /\
     (forall k c, nth_error (xi_ctors source) k = Some c ->
       mutual_ctor_name (benv_of checked) target k = Some (LeanNorm.canon_name (xk_name c)))).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_owned_trace sprop input checked accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [trace [decls [owned checked_run]]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros source constructor before env name us t after observed found reached translated.
 destruct (source_translated_family_reference_completed _ _ _ _ _ _ _ _ _ _ _ _
   (unique f parsed) resolution observed found trace reached translated)
   as [sorts [instance [record [levels [value [bounded [present metadata]]]]]]].
 exists sorts,instance. split;[exact levels|]. split;[exact value|].
 eapply mutual_record_family_references;
 [exact decls|exact checked_run|exact present|exact metadata|exact bounded].
Qed.

(** Constants and recursors use the same completed execution to retain their
    exact records for every universe specialization produced by references.
    Quotients retain their primitive implementation and signature certificate. *)
Theorem run_mutual_import_translated_specialization_records {tgc : TemplateGuardChecker}
 sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 Env.declarations raw = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall before env name us t after,
   mutual_call_prefix (List.rev (rs_decls resolved)) groups
     (CTranslate before env (XConst name us)) _
     (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
       (CImport st_init (List.rev (rs_decls resolved)))) ->
   graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
     (CTranslate before env (XConst name us)) (IOk (t,after)) ->
   exists symbol sorts,
     symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk symbol /\
     imap (level env) us = IOk sorts /\
     N.shiftr (sort_mask sorts) (N.of_nat (List.length (symbol_univs symbol))) = 0%N /\
     mutual_source_specialization_record (List.rev (rs_decls resolved)) groups symbol (sort_mask sorts) final).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_owned_trace sprop input checked accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [trace [decls [owned checked_run]]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros before env name us t after reached translated.
 eapply source_translated_reference_specialization_completed;
 [exact (unique f parsed)|exact resolution|exact trace|exact reached|exact translated].
Qed.

Lemma mutual_record_constant_reference {tgc : TemplateGuardChecker}
 sprop raw checked final source mask :
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ConstantCache.done_recorded (xc_name source) mask (List.length (xc_univs source))
   (ConstantCache.body_present (xc_body source)) final ->
 N.shiftr mask (N.of_nat (List.length (xc_univs source))) = 0%N ->
 exists c, lookup (benv_of checked) (kn (xc_name source) mask) = Some (Env.ConstantDecl c) /\
   ConstantCache.body_present (Env.cst_body c) = ConstantCache.body_present (xc_body source) /\
   univ_arity (benv_of checked) false (kn (xc_name source) mask) mask = Some (List.length (xc_univs source)).
Proof.
 intros decls checked_run [[key decl] [present [name [c [same [shape header]]]]]] bounded.
 cbn [fst snd] in same,name. subst key decl.
 assert (raw_found : lookup (benv_of raw) (kn (xc_name source) mask) = Some (Env.ConstantDecl c)).
 { apply (LeanBackInj.In_lookup raw _ _ (proj1 (mutual_accepted_keys_unique _ _ _ checked_run))).
   now rewrite decls. }
 assert (arity : univ_arity (benv_of raw) false (kn (xc_name source) mask) mask = Some (List.length (xc_univs source))).
 { unfold univ_arity. rewrite raw_found. cbn.
   rewrite (done_source_arity_bounded (xc_univs source) mask bounded) in header.
   unfold mutual_universe_arity in header. destruct (Env.cst_universes c) as [|[names constraints]];cbn in *;now rewrite header. }
 destruct (mutual_kernel_decls_constant_presence (Env.universes raw) (Env.retroknowledge raw)
   (Env.declarations raw) (kn (xc_name source) mask) c) as [viewed [included viewed_shape]];[now rewrite decls|].
 pose proof (proj1 (run_template_nested_kernel_environment_view _ _ _ checked_run)) as checked_view.
 exists viewed. split.
 - apply (LeanBackInj.In_lookup checked _ _ (proj2 (mutual_accepted_keys_unique _ _ _ checked_run))).
   now rewrite checked_view.
 - split;[now rewrite viewed_shape|]. rewrite checked_view.
   eapply mutual_metadata_univ_arity;[apply mutual_kernel_environment_metadata|exact arity].
Qed.


(** The kernel view preserves quotient tags and constant bodies that are
    certificate references, in addition to headers and body presence. *)
Definition mutual_quotient_fields (raw viewed : Env.constant_body) :=
 Env.cst_universes viewed = Env.cst_universes raw /\
 Env.cst_quot viewed = Env.cst_quot raw /\
 ConstantCache.body_present (Env.cst_body viewed) = ConstantCache.body_present (Env.cst_body raw) /\
 (forall key instance, Env.cst_body raw = Some (tConst key instance) ->
   Env.cst_body viewed = Some (tConst key instance)).
Lemma mutual_kernel_quotient_fields univs retro prefix key c :
 exists viewed, kernel_decl_view univs retro prefix key (Env.ConstantDecl c) = Env.ConstantDecl viewed /\
 mutual_quotient_fields c viewed.
Proof.
 unfold kernel_decl_view. destruct (direct_registered_tags retro key).
 - eexists. split;[reflexivity|]. unfold mutual_quotient_fields,kernel_constant_view,
     TemplateDirectDeclarationCheck.direct_constant_view. cbn.
   split;[reflexivity|]. split;[reflexivity|]. split.
   + destruct (Env.cst_body c);reflexivity.
   + intros target instance body. rewrite body. reflexivity.
 - exists c. split;[reflexivity|]. repeat split;auto.
Qed.
Lemma mutual_kernel_decls_quotient_fields univs retro declarations key c :
 In (key,Env.ConstantDecl c) declarations ->
 exists viewed, In (key,Env.ConstantDecl viewed) (kernel_decls_view univs retro declarations) /\
 mutual_quotient_fields c viewed.
Proof.
 induction declarations as [|[name decl] rest IH];intros present;[contradiction|].
 cbn [kernel_decls_view]. destruct present as [same|present].
 - inversion same;subst name decl.
   destruct (mutual_kernel_quotient_fields univs retro (kernel_decls_view univs retro rest) key c)
     as [viewed [equation fields]]. exists viewed. split;[left;now rewrite equation|exact fields].
 - destruct (IH present) as [viewed [included fields]]. exists viewed. split;[now right|exact fields].
Qed.

Definition mutual_checked_quotient_reference (G:benv) q mask :=
 exists pc cc own,
 lookup G (kn (xq_name q) mask) = Some (Env.ConstantDecl pc) /\
 lookup G (quot_cert_of (kn (xq_name q) mask)) = Some (Env.ConstantDecl cc) /\
 univ_arity G false (kn (xq_name q) mask) mask = Some (List.length (xq_univs q)) /\
 univ_arity G false (quot_cert_of (kn (xq_name q) mask)) mask = Some (List.length (xq_univs q)) /\
 ConstantCache.body_present (Env.cst_body pc) = negb (N.eqb mask 0) /\
 Env.cst_quot pc = (if N.eqb mask 0 then Some (env_quot_kind (xq_kind q)) else None) /\
 Env.cst_body cc = Some (tConst (kn (xq_name q) mask) own) /\ Env.cst_quot cc = None.

Lemma mutual_record_quotient_references {tgc:TemplateGuardChecker}
 sprop raw checked ds groups final q mask :
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 QuotientCache.done_recorded ds groups q mask final ->
 N.shiftr mask (N.of_nat (List.length (xq_univs q))) = 0%N ->
 mutual_checked_quotient_reference (benv_of checked) q mask.
Proof.
 intros decls checked_run [primitive [certificate [present [cert_present metadata]]]] bounded.
 destruct metadata as [key [cert [env [uctx [pc [cc [own [claimed [state metadata]]]]]]]]].
 destruct metadata as [context [prim_decl [cert_decl [header [shape [instance [annotated
   [claimed_type [cert_header [cert_body cert_quot]]]]]]]]]].
 assert (primary : primitive = (kn (xq_name q) mask,Env.ConstantDecl pc)) by (destruct primitive;cbn in *;congruence).
 assert (signature : certificate = (quot_cert_of (kn (xq_name q) mask),Env.ConstantDecl cc)) by (destruct certificate;cbn in *;congruence).
 subst primitive certificate.
 destruct (mutual_kernel_decls_quotient_fields (Env.universes raw) (Env.retroknowledge raw)
   (Env.declarations raw) (kn (xq_name q) mask) pc) as [viewpc [included fields]];[now rewrite decls|].
 destruct (mutual_kernel_decls_quotient_fields (Env.universes raw) (Env.retroknowledge raw)
   (Env.declarations raw) (quot_cert_of (kn (xq_name q) mask)) cc) as [viewcc [cert_included cert_fields]];[now rewrite decls|].
 pose proof (proj1 (run_template_nested_kernel_environment_view _ _ _ checked_run)) as view.
 assert (primary_lookup : lookup (benv_of checked) (kn (xq_name q) mask) = Some (Env.ConstantDecl viewpc)).
 { apply (LeanBackInj.In_lookup checked _ _ (proj2 (mutual_accepted_keys_unique _ _ _ checked_run))). now rewrite view. }
 assert (cert_lookup : lookup (benv_of checked) (quot_cert_of (kn (xq_name q) mask)) = Some (Env.ConstantDecl viewcc)).
 { apply (LeanBackInj.In_lookup checked _ _ (proj2 (mutual_accepted_keys_unique _ _ _ checked_run))). now rewrite view. }
 assert (count : mutual_universe_arity (quot_univs mask uctx) mask = List.length (xq_univs q)).
 { rewrite <- (done_source_arity_bounded (xq_univs q) mask bounded).
   unfold quot_univs. destruct (N.eqb mask 0);[rewrite recursor_plain_universe_arity|];
   eapply family_context_arity;exact context. }
 destruct fields as [view_header [view_quot [view_body view_reference]]].
 destruct cert_fields as [cert_view_header [cert_view_quot [cert_view_body cert_view_reference]]].
 exists viewpc,viewcc,own. split;[exact primary_lookup|]. split;[exact cert_lookup|].
 split.
 - unfold univ_arity. rewrite primary_lookup. cbn. rewrite view_header,header.
   unfold mutual_universe_arity in count. destruct (quot_univs mask uctx) as [|[names constraints]];cbn in *;now rewrite count.
 - split.
   + unfold univ_arity. rewrite cert_lookup. cbn. rewrite cert_view_header,cert_header.
     unfold mutual_universe_arity in count. destruct (quot_univs mask uctx) as [|[names constraints]];cbn in *;now rewrite count.
   + split.
     * rewrite view_body. unfold quotient_primitive_shape in shape.
       destruct (N.eqb mask 0);cbn;[destruct shape as [_ [-> _]];reflexivity|].
       destruct shape as [T [B0 [B [_ [_ [_ [-> _]]]]]]]. reflexivity.
     * split.
       -- rewrite view_quot. unfold quotient_primitive_shape in shape.
          destruct (N.eqb mask 0);[exact (proj1 (proj2 (proj2 shape)))|].
          destruct shape as (T & B0 & B & _ & _ & _ & _ & _ & _ & quotient). exact quotient.
       -- split;[now apply cert_view_reference|now rewrite cert_view_quot].
Qed.

Definition mutual_checked_source_specialization groups (G : benv) symbol mask :=
 match symbol with
 | SymC source => exists c, lookup G (kn (xc_name source) mask) = Some (Env.ConstantDecl c) /\
     ConstantCache.body_present (Env.cst_body c) = ConstantCache.body_present (xc_body source) /\
     univ_arity G false (kn (xc_name source) mask) mask = Some (List.length (xc_univs source))
 | SymI source | SymK source _ =>
     let target := family_reference_target groups source mask in
     univ_arity G true target.(inductive_mind) mask = Some (List.length (xi_univs source)) /\
     mutual_ind_name G target = Some (LeanNorm.canon_name (xi_name source)) /\
     (forall k c, nth_error (xi_ctors source) k = Some c ->
       mutual_ctor_name G target k = Some (LeanNorm.canon_name (xk_name c)))
 | SymR _ r => univ_arity G false (kn_rec (xrec_name r) mask) mask = Some (List.length (xrec_univs r))
 | SymQ q => mutual_checked_quotient_reference G q mask
 end.

Lemma mutual_record_checked_specialization {tgc : TemplateGuardChecker}
 sprop raw checked ds groups final symbol mask :
 Env.declarations raw = st_decls final ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 N.shiftr mask (N.of_nat (List.length (symbol_univs symbol))) = 0%N ->
 mutual_source_specialization_record ds groups symbol mask final ->
 mutual_checked_source_specialization groups (benv_of checked) symbol mask.
Proof.
 intros decls checked_run bounded recorded. destruct symbol as [c|i|i index|i r|q];
 cbn [mutual_source_specialization_record mutual_checked_source_specialization symbol_univs] in *.
 - eapply mutual_record_constant_reference;eassumption.
 - destruct recorded as [record [present [metadata peers]]]. eapply mutual_record_family_references;eassumption.
 - destruct recorded as [record [present [metadata peers]]]. eapply mutual_record_family_references;eassumption.
 - destruct recorded as [[key decl] [present metadata]].
   eapply (mutual_completed_recursor_reference sprop raw checked final final);
   [apply mutual_growth_seed|exact present|exact metadata|exact decls|exact checked_run].
 - eapply mutual_record_quotient_references;eassumption.
Qed.

Theorem run_mutual_import_translated_specialization_references {tgc : TemplateGuardChecker}
 sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 Env.declarations raw = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall before env name us t after,
   mutual_call_prefix (List.rev (rs_decls resolved)) groups
     (CTranslate before env (XConst name us)) _
     (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
       (CImport st_init (List.rev (rs_decls resolved)))) ->
   graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
     (CTranslate before env (XConst name us)) (IOk (t,after)) ->
   exists symbol sorts,
     symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk symbol /\
     imap (level env) us = IOk sorts /\
     N.shiftr (sort_mask sorts) (N.of_nat (List.length (symbol_univs symbol))) = 0%N /\
     mutual_checked_source_specialization groups (benv_of checked) symbol (sort_mask sorts)).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_translated_specialization_records sprop input checked unique accepted)
   as [f [resolved [groups [final [raw [parsed [resolution [decls [checked_run records]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros before env name us t after reached translated.
 destruct (records before env name us t after reached translated)
   as [symbol [sorts [found [levels [bounded completed]]]]].
 exists symbol,sorts. split;[exact found|]. split;[exact levels|]. split;[exact bounded|].
 eapply mutual_record_checked_specialization;
 [exact decls|exact checked_run|exact bounded|exact completed].
Qed.

(** Fixed quotient semantics and the source signature certificate are derived
    from accepted import execution, including cached and busy references. The
    fixed primitive reader is applied to normalized raw payloads; checked
    headers, tags, body presence and certificate targets are transported
    separately, without asserting full checked-body/source equality. *)
Theorem run_mutual_import_translated_quotient_semantics {tgc:TemplateGuardChecker}
 sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 Env.declarations raw = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall q before env name us t after,
   symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk (SymQ q) ->
   mutual_call_prefix (List.rev (rs_decls resolved)) groups
     (CTranslate before env (XConst name us)) _
     (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
       (CImport st_init (List.rev (rs_decls resolved)))) ->
   graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
     (CTranslate before env (XConst name us)) (IOk (t,after)) ->
   exists sorts primitive certificate pc,
     imap (level env) us = IOk sorts /\
     N.shiftr (sort_mask sorts) (N.of_nat (List.length (xq_univs q))) = 0%N /\
     In primitive (Env.declarations raw) /\ In certificate (Env.declarations raw) /\
     quotient_records_metadata (List.rev (rs_decls resolved)) groups (sort_mask sorts) q primitive certificate /\
     primitive = (kn (xq_name q) (sort_mask sorts),Env.ConstantDecl pc) /\
     quot_const_ok (kn (xq_name q) (sort_mask sorts))
       (ExportJsonEnv.canon_cst (map_cst_terms norm_term pc)) = true /\
     mutual_checked_quotient_reference (benv_of checked) q (sort_mask sorts)).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_translated_specialization_records sprop input checked unique accepted)
   as [f [resolved [groups [final [raw [parsed [resolution [decls [checked_run records]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros q before env name us t after found reached translated.
 destruct (records before env name us t after reached translated)
   as [symbol [sorts [actual [levels [bounded completed]]]]].
 rewrite found in actual. injection actual as <-.
 cbn [mutual_source_specialization_record symbol_univs] in completed,bounded.
 assert (named : LeanNormProps.quot_ok (XDQuot q)).
 { pose proof (mutual_resolved_quotient_shape _ _ _ resolution) as shapes.
   apply (proj1 (Forall_forall _ _) shapes). now apply (quotient_symbol_source _ _ _ found). }
 destruct completed as [primitive [certificate [present [cert_present metadata]]]].
 destruct (quotient_records_readable _ _ _ _ _ _ named metadata bounded) as [pc [primary readable]].
 exists sorts,primitive,certificate,pc. split;[exact levels|]. split;[exact bounded|].
 split;[now rewrite decls|]. split;[now rewrite decls|]. split;[exact metadata|].
 split;[exact primary|]. split;[exact readable|].
 eapply mutual_record_quotient_references;[exact decls|exact checked_run| |exact bounded].
 exists primitive,certificate. split;[exact present|]. split;[exact cert_present|exact metadata].
Qed.

(** Original quotient declarations are covered even when no expression in the
    file references them: accepted traversal requests each original mask-zero
    primitive and its source signature certificate. *)
Theorem run_mutual_import_source_quotient_semantics {tgc:TemplateGuardChecker}
 sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 Env.declarations raw = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall q, In (XDQuot q) (List.rev (rs_decls resolved)) ->
   exists primitive certificate pc,
     In primitive (Env.declarations raw) /\ In certificate (Env.declarations raw) /\
     quotient_records_metadata (List.rev (rs_decls resolved)) groups 0 q primitive certificate /\
     primitive = (kn (xq_name q) 0,Env.ConstantDecl pc) /\
     quot_const_ok (kn (xq_name q) 0) (ExportJsonEnv.canon_cst (map_cst_terms norm_term pc)) = true /\
     mutual_checked_quotient_reference (benv_of checked) q 0).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_owned_trace sprop input checked accepted)
   as [f [resolved [groups [final [raw [parsed [resolution [trace [decls [owned checked_run]]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros q observed.
 pose proof (source_quotient_import_completed f resolved groups (unique f parsed) resolution q observed final trace) as completed.
 destruct completed as [primitive [certificate [present [cert_present metadata]]]].
 assert (named : LeanNormProps.quot_ok (XDQuot q)).
 { pose proof (mutual_resolved_quotient_shape _ _ _ resolution) as shapes.
   exact (proj1 (Forall_forall _ _) shapes _ observed). }
 assert (bounded : N.shiftr 0 (N.of_nat (List.length (xq_univs q))) = 0%N) by apply N.shiftr_0_l.
 destruct (quotient_records_readable _ _ _ _ _ _ named metadata bounded) as [pc [primary readable]].
 exists primitive,certificate,pc. split;[now rewrite decls|]. split;[now rewrite decls|].
 split;[exact metadata|]. split;[exact primary|]. split;[exact readable|].
 eapply mutual_record_quotient_references;[exact decls|exact checked_run| |exact bounded].
 exists primitive,certificate. split;[exact present|]. split;[exact cert_present|exact metadata].
Qed.
