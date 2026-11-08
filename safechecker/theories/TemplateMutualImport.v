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
From MetaRocq.Export Require Import LeanAst LeanFormat LeanQuotient LeanTranslate LeanMutualTranslate LeanMutualTranslateRun LeanMutualNativeFix LeanMutualAnnotation LeanTranslateRun LeanMutualNamespace LeanMutualResolve.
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
