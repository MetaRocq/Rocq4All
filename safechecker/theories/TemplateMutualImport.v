(* Distributed under the terms of the MIT license. *)
(** Experimental Lean mutual-import entry point. Translation is not trusted:
    every successful import is submitted to the existing public checker.
    This proves acceptance soundness under its unchanged certificate, not a
    Lean source round trip or termination of the executable testing guard. *)
From Partial Require Import Partial Util PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICGuard PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Export Require Import LeanAst LeanFormat LeanQuotient LeanTranslate LeanMutualTranslate LeanMutualTranslateRun LeanMutualNativeFix LeanMutualAnnotation LeanTranslateRun LeanMutualNamespace LeanMutualResolve LeanMutualOrigins LeanMutualImportRequests LeanMutualBusy LeanMutualDone LeanMutualSourceConstants LeanMutualSourceFamilies LeanMutualSourceRecursors LeanMutualRecursorMetadata.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment TemplateNestedKernel TemplateKernelView.

Inductive mutual_checker_outcome :=
| MutualAccepted (checked : Ast.Env.global_env)
| MutualImportFailure (reason : import_result)
| MutualRejected.

Definition run_mutual_import {tgc : TemplateGuardChecker} sprop input : partial mutual_checker_outcome :=
 p_bind (import_mutual_file input) (fun r => match r with
 | ImportOk raw => p_bind (run_template_nested_kernel_environment sprop raw)
     (fun checked => p_ret (match checked with Some env => MutualAccepted env | None => MutualRejected end))
 | r => p_ret (MutualImportFailure r)
 end).

Theorem run_mutual_import_accepted {tgc : TemplateGuardChecker} sprop input checked :
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists raw, import_mutual_file input ↦ ImportOk raw /\
   run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 unfold run_mutual_import. intro h.
 apply kernel_bind_inv in h as [r [imported h]].
 destruct r; cbn in h; try (apply kernel_ret_inv in h; discriminate).
 apply kernel_bind_inv in h as [[env|] [accepted h]];
   apply kernel_ret_inv in h; [|discriminate].
 inversion h; subst. eexists; split; eassumption.
Qed.

Theorem run_mutual_import_sound {gc : GuardChecker} {tgc : TemplateGuardChecker}
 sprop (certificate : direct_kernel_environment_certificate sprop) input checked :
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 ∥ ∑ (cf : checker_flags) Σ, wf Σ * (trans_global_env Σ = Some checked) ∥.
Proof.
 intro accepted. destruct (run_mutual_import_accepted sprop input checked accepted) as [raw [_ checked_run]].
 exact (run_template_nested_kernel_environment_sound sprop raw certificate checked checked_run).
Qed.

(** The accepted output is linked to the parsed/resolved source and to the
    translator's actual execution graph. This trace permits application of the
    expression and local declaration correspondence theorems. The trace alone
    does not establish the full Lean recursor computation or read-back laws. *)
Theorem run_mutual_import_source_trace {tgc : TemplateGuardChecker} sprop input checked :
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists raw source resolved groups st,
   parse_lean input = Some source /\
   mutual_resolve_lines rs_init nil (lf_lines source) = IOk (resolved,groups) /\
   graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
     (CImport st_init (List.rev (rs_decls resolved))) (IOk st) /\
   raw.(Ast.Env.declarations) = st_decls st /\
   run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 intro accepted. destruct (run_mutual_import_accepted sprop input checked accepted)
   as [raw [imported checked_run]].
 destruct (mutual_file_execution input raw imported) as [source [parsed executed]].
 destruct (mutual_import_execution source raw executed)
   as [resolved [groups [st [retro [resolution [trace raw_shape]]]]]].
 exists raw, source, resolved, groups, st.
 split; [exact parsed|]. split; [exact resolution|]. split; [exact trace|].
 split; [now rewrite raw_shape|exact checked_run].
Qed.

Lemma mutual_native_recursive_substitution definitions :
 TemplateConversion.template_recursive_subst false definitions = native_mutual_values definitions.
Proof.
 unfold TemplateConversion.template_recursive_subst, native_mutual_values.
 generalize (List.length definitions) as n. induction n; cbn [native_mutual_walk]; congruence.
Qed.

(** Exact unfolding equation of the native recursor block, for every source
    body. Reference expansion inserts the corresponding native recursive
    value under the right number of local binders. *)
Theorem mutual_native_unfold_source group j key definition :
 nth_error group j = Some (key,definition) ->
 TemplateConversion.template_unfold false (mutual_fix_defs group) j =
 Some (rarg definition,
   mutual_expand_refs (native_mutual_refs group)
     (native_mutual_values (mutual_fix_defs group)) 0 (dbody definition)).
Proof.
 intro selected. unfold TemplateConversion.template_unfold.
 rewrite mutual_native_recursive_substitution.
 exact (native_mutual_unfold_source group j key definition selected).
Qed.

(** The checker's unfolding operation is the native simultaneous substitution. *)
Lemma mutual_native_runtime_unfold definitions j :
 TemplateConversion.template_unfold false definitions j = native_mutual_unfold definitions j.
Proof.
 unfold TemplateConversion.template_unfold, native_mutual_unfold.
 rewrite mutual_native_recursive_substitution. destruct nth_error; reflexivity.
Qed.

(** Annotating the native block preserves its unfolding modulo the relevances
    and case predicates recomputed by annotation. Source support is explicit:
    arbitrary source projection placeholders require the stronger ann relation. *)
Theorem mutual_annotated_runtime_unfold ds groups g ctx group j key definition annotated :
 nth_error group j = Some (key,definition) ->
 Forall (fun entry => rshb (dtype (snd entry)) = true /\ rshb (dbody (snd entry)) = true) group ->
 graph (mutual_step (symbol_table ds) groups)
   (CAnnotate g ctx (tFix (mutual_fix_defs group) j)) (IOk annotated) ->
 exists definitions body,
   annotated = tFix definitions j /\
   TemplateConversion.template_unfold false definitions j = Some (rarg definition,body) /\
   erd body = erd (mutual_expand_refs (native_mutual_refs group)
     (native_mutual_values (mutual_fix_defs group)) 0 (dbody definition)).
Proof.
 intros selected supported annotation.
 pose proof (mutual_annotation_source ds groups g ctx _ _ annotation) as preserved.
 destruct (mutual_annotated_native_unfold g group j key definition annotated selected
   preserved (native_mutual_rshb group j supported))
   as [definitions [body [shape [unfolded erased]]]].
 exists definitions,body. split; [exact shape|]. split; [|exact erased].
 now rewrite mutual_native_runtime_unfold.
Qed.


(** The namespace component of the import-wide state invariant, under the
    ordinary source naming restriction. Other declaration/read-back invariants
    are separate from this statement. *)
Theorem run_mutual_import_namespaced_source {tgc : TemplateGuardChecker}
 sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_namespace_file f) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups st raw R,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) /\
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk st) /\
 raw = {| Env.universes := ContextSet.empty; Env.declarations := st_decls st;
          Env.retroknowledge := R |} /\
 mutual_namespace st /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 intros named accepted.
 destruct (run_mutual_import_accepted sprop input checked accepted) as [raw [imported checked_run]].
 destruct (mutual_file_execution input raw imported) as [f [parsed translated]].
 destruct (mutual_import_namespace f raw (named f parsed) translated) as
   [resolved [groups [st [R [resolution [executed [output valid]]]]]]].
 exists f,resolved,groups,st,raw,R. split; [exact parsed|].
 split; [exact resolution|]. split; [exact executed|]. split; [exact output|].
 split; assumption.
Qed.

(** The registry is owned by the resolved input; it is not independent metadata
    postulated for the generated program. Only the source naming check remains. *)
Theorem run_mutual_import_owned_source {tgc : TemplateGuardChecker} sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_resolved_source_check f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups st raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk st) /\
 raw.(Ast.Env.declarations) = st_decls st /\ mutual_namespace st /\
 (forall group, In group groups -> forall member, In member group ->
    In (XDInd member) (List.rev (rs_decls resolved))) /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 intros named accepted.
 destruct (run_mutual_import_namespaced_source sprop input checked
   (fun f parsed => mutual_resolved_source_check_sound f (named f parsed)) accepted)
   as [f [resolved [groups [st [raw [R [parsed [resolution [trace [output [valid checked_run]]]]]]]]]]].
 exists f,resolved,groups,st,raw.
 split; [exact parsed|]. split; [exact resolution|]. split; [exact trace|].
 split; [now rewrite output|]. split; [exact valid|]. split; [|exact checked_run].
 intros group present member selected. apply -> List.in_rev.
 exact (mutual_resolved_group_member _ _ _ _ _ resolution present selected).
Qed.

(** Registry ownership itself needs no source naming/admissibility premise. *)
Theorem run_mutual_import_owned_trace {tgc : TemplateGuardChecker} sprop input checked :
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups st raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk st) /\
 raw.(Ast.Env.declarations) = st_decls st /\
 (forall group, In group groups -> forall member, In member group ->
    In (XDInd member) (List.rev (rs_decls resolved))) /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 intro accepted.
 destruct (run_mutual_import_source_trace sprop input checked accepted)
   as [raw [f [resolved [groups [st [parsed [resolution [trace [output checked_run]]]]]]]]].
 exists f,resolved,groups,st,raw.
 split; [exact parsed|]. split; [exact resolution|]. split; [exact trace|].
 split; [exact output|]. split; [|exact checked_run].
 intros group present member selected. apply -> List.in_rev.
 exact (mutual_resolved_group_member _ _ _ _ _ resolution present selected).
Qed.

(** The ordinary source-name uniqueness condition also discharges registry
    address consistency: references to every member recover its own group. *)
Theorem run_mutual_import_coherent_trace {tgc : TemplateGuardChecker} sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups st raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk st) /\
 raw.(Ast.Env.declarations) = st_decls st /\
 mutual_registry_coherent groups /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 intros unique accepted.
 destruct (run_mutual_import_owned_trace sprop input checked accepted)
   as [f [resolved [groups [st [raw [parsed [resolution [trace [decls [owned checked_run]]]]]]]]]].
 exists f,resolved,groups,st,raw.
 split; [exact parsed|]. split; [exact resolution|]. split; [exact trace|].
 split; [exact decls|]. split; [|exact checked_run].
 eapply mutual_resolved_registry_coherent; [exact (unique f parsed)|exact resolution].
Qed.

(** Kernel elaboration changes declaration payloads but preserves their names
    and kinds, so source-origin classification survives into accepted output.
    This does not identify the elaborated payload with its source meaning. *)
Lemma mutual_kernel_decl_origin ds univs retro prefix key decl :
 mutual_source_origin ds key decl ->
 mutual_source_origin ds key (kernel_decl_view univs retro prefix key decl).
Proof.
 destruct decl as [cb|mb]; cbn [kernel_decl_view].
 - destruct (TemplateDirectEnvCheck.direct_registered_tags retro key);
     apply mutual_constant_origin_rebuild.
 - apply mutual_inductive_origin_rebuild.
Qed.

Lemma mutual_kernel_decls_origin ds univs retro declarations :
 Forall (fun kd => mutual_source_origin ds (fst kd) (snd kd)) declarations ->
 Forall (fun kd => mutual_source_origin ds (fst kd) (snd kd))
   (kernel_decls_view univs retro declarations).
Proof.
 intro origins. induction origins as [|[key decl] tail source rest IH];
   cbn [kernel_decls_view]; constructor; auto.
 now apply mutual_kernel_decl_origin.
Qed.

Theorem run_mutual_import_source_origins {tgc : TemplateGuardChecker} sprop input checked :
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists source resolved groups st raw,
 parse_lean input = Some source /\
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) /\
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk st) /\
 raw.(Ast.Env.declarations) = st_decls st /\
 (forall key decl, KernameMap.find key (st_globals st) = Some decl ->
    mutual_source_origin (List.rev (rs_decls resolved)) key decl) /\
 Forall (fun kd => mutual_source_origin (List.rev (rs_decls resolved)) (fst kd) (snd kd))
   checked.(Ast.Env.declarations) /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 intro accepted. destruct (run_mutual_import_accepted sprop input checked accepted)
   as [raw [imported checked_run]].
 destruct (mutual_file_execution _ _ imported) as [source [parsed executed]].
 destruct (mutual_import_source_origins _ _ executed)
   as [resolved [groups [st [resolution [trace [output [globals emitted]]]]]]].
 exists source,resolved,groups,st,raw.
 split; [exact parsed|]. split; [exact resolution|]. split; [exact trace|].
 split; [exact output|]. split; [exact globals|]. split; [|exact checked_run].
 pose proof (run_template_nested_kernel_environment_view sprop raw checked checked_run) as [view _].
 rewrite view. cbn [kernel_env_view Ast.Env.declarations].
 now apply mutual_kernel_decls_origin.
Qed.

Corollary run_mutual_import_no_foreign_inductives {tgc : TemplateGuardChecker} sprop input checked :
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists source resolved groups,
 parse_lean input = Some source /\
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) /\
 (forall key mb, In (key,Ast.Env.InductiveDecl mb) checked.(Ast.Env.declarations) ->
   exists i mask, In (XDInd i) (List.rev (rs_decls resolved)) /\
     key = kn (xi_name i) mask).
Proof.
 intro accepted. destruct (run_mutual_import_source_origins sprop input checked accepted)
   as [source [resolved [groups [st [raw
     [parsed [resolution [trace [output [globals [emitted checked_run]]]]]]]]]]].
 exists source,resolved,groups. split; [exact parsed|]. split; [exact resolution|].
 intros key mb present. apply (mutual_inductive_origin _ key mb).
 exact (proj1 (Forall_forall _ _) emitted (key,Ast.Env.InductiveDecl mb) present).
Qed.

(** All original families and their exported recursors are actually visited.
    A recorded successful ensure may still be a cached/busy return; its graph
    is retained precisely so completion can be proved separately. *)
Theorem run_mutual_import_source_requests {tgc : TemplateGuardChecker} sprop input checked :
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists raw source resolved groups st,
 parse_lean input = Some source /\
 mutual_resolve_lines rs_init nil (lf_lines source) = IOk (resolved,groups) /\
 raw.(Ast.Env.declarations) = st_decls st /\
 Forall (mutual_request_recorded
   (symbol_table (List.rev (rs_decls resolved))) groups st)
   (mutual_source_requests (List.rev (rs_decls resolved))) /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 intro accepted. destruct (run_mutual_import_source_trace sprop input checked accepted)
  as [raw [source [resolved [groups [st [parsed [resolution [trace [emitted checked_run]]]]]]]]].
 exists raw,source,resolved,groups,st. split; [exact parsed|].
 split; [exact resolution|]. split; [exact emitted|]. split; [|exact checked_run].
 eapply mutual_import_requests. exact trace.
Qed.

(** Every top-level source request is made outside recursive construction.
    This excludes successful busy shortcuts for these requests, but does not
    establish the emitted-record invariant required by cached done returns. *)
Theorem run_mutual_import_idle_source_requests {tgc : TemplateGuardChecker} sprop input checked :
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists raw source resolved groups st,
 parse_lean input = Some source /\
 mutual_resolve_lines rs_init nil (lf_lines source) = IOk (resolved,groups) /\
 raw.(Ast.Env.declarations) = st_decls st /\ mutual_idle st /\
 Forall (mutual_idle_request_recorded
   (symbol_table (List.rev (rs_decls resolved))) groups st)
   (mutual_source_requests (List.rev (rs_decls resolved))) /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 intro accepted. destruct (run_mutual_import_source_trace sprop input checked accepted)
  as [raw [source [resolved [groups [st [parsed [resolution [trace [emitted checked_run]]]]]]]]].
 pose proof (mutual_idle_import_requests _ _ _ _ _ trace mutual_init_idle) as [idle requests].
 exists raw,source,resolved,groups,st. split;[exact parsed|]. split;[exact resolution|].
 split;[exact emitted|]. split;[exact idle|]. split;[exact requests|exact checked_run].
Qed.

(** Actual accepted execution supplies the cache witness. A source-only name
    check is retained; no done/header/output-record invariant is assumed. *)
Theorem run_mutual_import_done_cache {tgc : TemplateGuardChecker} sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) /\
 raw.(Ast.Env.declarations) = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall owner r mask, rec_in (List.rev (rs_decls resolved)) owner r ->
   N.shiftr mask (N.of_nat (List.length (xrec_univs r))) = 0%N ->
   Kernames.KernameSet.mem (kn (xrec_name r) mask) (st_done final) = true ->
   exists record, List.In record (st_decls final) /\ mutual_recursor_record_metadata mask r record).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_owned_trace sprop input checked accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [trace [decls [owned checked_run]]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact trace|].
 split;[exact decls|]. split;[exact checked_run|].
 eapply mutual_resolved_done_records;[exact resolution| |exact trace].
 eapply mutual_source_names_unique_sound;[exact (unique f parsed)|exact resolution].
Qed.

Theorem run_mutual_import_completed_source_recursors {tgc : TemplateGuardChecker} sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 raw.(Ast.Env.declarations) = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall owner r, rec_in (List.rev (rs_decls resolved)) owner r ->
   exists record, List.In record (st_decls final) /\ mutual_recursor_record_metadata 0 r record).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_owned_trace sprop input checked accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [trace [decls [owned checked_run]]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros owner r observed.
 exact (source_recursor_import_completed f resolved groups (unique f parsed) resolution owner r observed final trace).
Qed.

(** Original source constants are actually emitted. Their body presence and
    universe count follow from the real producer and reachable cache proof. *)
Theorem run_mutual_import_completed_source_constants {tgc : TemplateGuardChecker} sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 raw.(Ast.Env.declarations) = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall c, List.In (XDConst c) (List.rev (rs_decls resolved)) -> source_constant_record c final).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_owned_trace sprop input checked accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [trace [decls [owned checked_run]]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros c observed.
 exact (source_constant_import_completed f resolved groups (unique f parsed) resolution c observed final trace).
Qed.

(** Original families, including all their source constructors, are completed
    by the actual import traversal. No output/cache certificate is supplied. *)
Theorem run_mutual_import_completed_source_families {tgc : TemplateGuardChecker} sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 raw.(Ast.Env.declarations) = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall i, List.In (XDInd i) (List.rev (rs_decls resolved)) -> source_family_record groups i final).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_owned_trace sprop input checked accepted)
  as [f [resolved [groups [final [raw [parsed [resolution [trace [decls [owned checked_run]]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros i observed.
 exact (source_family_import_completed f resolved groups (unique f parsed) resolution i observed final trace).
Qed.
