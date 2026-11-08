(* Distributed under the terms of the MIT license. *)
(** Experimental Lean mutual-import entry point. Translation is not trusted:
    every successful import is submitted to the existing public checker.
    This proves acceptance soundness under its unchanged certificate, not a
    Lean source round trip or termination of the executable testing guard. *)
From Partial Require Import Partial Util PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICGuard PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Export Require Import LeanAst LeanFormat LeanQuotient LeanTranslate LeanMutualTranslate LeanMutualTranslateRun LeanMutualNativeFix.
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
    expression and local declaration correspondence theorems; it does not yet
    establish the computation equations of the closed recursor group. *)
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
