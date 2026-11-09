(* Distributed under the terms of the MIT license. *)
(** Kernel elaboration preserves the global reference observations used by
    indexed mutual read-back. This is separate from declaration-body/source
    equality and from proving source metadata for all imported declarations. *)
From Stdlib Require Import List.
From Partial Require Import Partial Util.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanBack LeanMutualBack LeanMutualMetadata.
From MetaRocq.SafeChecker Require Import TemplateDirectArityCheck TemplateDirectInductive TemplateStaged
 TemplateKernelView TemplateNestedKernel TemplateGuardSpecification TemplateMutualImport.
Import ListNotations.

Lemma mutual_kernel_constructor_name ds valid key count params u c :
 Env.cstr_name (kernel_constructor_view ds valid key count params u c) = Env.cstr_name c.
Proof. reflexivity. Qed.

Lemma mutual_kernel_body_metadata ds valid key count params u context nparams finite index signature raw :
 signature_name signature = Env.ind_name raw ->
 mutual_body_metadata raw (kernel_body_view ds valid key count params u context nparams finite index signature raw).
Proof.
 intro named. split; [now symmetry|]. intros j c selected.
 exists (kernel_constructor_view ds valid key count params u c). split.
 - cbn [kernel_body_view Env.ind_ctors]. now rewrite nth_error_map,selected.
 - symmetry. apply mutual_kernel_constructor_name.
Qed.

Lemma mutual_kernel_bodies_metadata ds valid key count params u context nparams finite signatures raws :
 Forall2 (fun raw signature => signature_name signature = Env.ind_name raw) raws signatures ->
 forall index, Forall2 mutual_body_metadata raws
  (kernel_bodies_view ds valid key count params u context nparams finite index signatures raws).
Proof.
 intro named. induction named; intro index; cbn [kernel_bodies_view]; constructor; auto.
 now apply mutual_kernel_body_metadata.
Qed.

Lemma mutual_kernel_decl_metadata univs retro prefix key d :
 mutual_decl_metadata d (kernel_decl_view univs retro prefix key d).
Proof.
 destruct d as [c|mb]; cbn [kernel_decl_view].
 - destruct (TemplateDirectEnvCheck.direct_registered_tags retro key); reflexivity.
 - unfold kernel_inductive_view. cbn [direct_finished_block mutual_decl_metadata].
   split; [reflexivity|]. apply mutual_kernel_bodies_metadata.
   unfold kernel_signature_view. cbn [direct_arity_block].
   induction (Env.ind_bodies mb); cbn; constructor; auto.
Qed.

Lemma mutual_kernel_decls_metadata univs retro declarations :
 Forall2 mutual_named_metadata declarations (kernel_decls_view univs retro declarations).
Proof.
 induction declarations as [|[key d] rest IH]; cbn [kernel_decls_view]; constructor; auto.
 split; [reflexivity|apply mutual_kernel_decl_metadata].
Qed.

Theorem mutual_kernel_environment_metadata raw :
 mutual_back_metadata (benv_of raw) (benv_of (kernel_env_view raw)).
Proof.
 apply mutual_benv_metadata. cbn [kernel_env_view Env.declarations].
 apply mutual_kernel_decls_metadata.
Qed.

Corollary mutual_kernel_view_preserves_read raw be t source :
 mutual_lean_of_term (benv_of raw) be t = Some source ->
 mutual_lean_of_term (benv_of (kernel_env_view raw)) be t = Some source.
Proof. apply mutual_metadata_read,mutual_kernel_environment_metadata. Qed.

Theorem mutual_checked_environment_preserves_read {tgc : TemplateGuardChecker} sprop raw checked be t source :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 mutual_lean_of_term (benv_of raw) be t = Some source ->
 mutual_lean_of_term (benv_of checked) be t = Some source.
Proof.
 intros accepted read.
 pose proof (run_template_nested_kernel_environment_view sprop raw checked accepted) as [view constraints].
 rewrite view. now apply mutual_kernel_view_preserves_read.
Qed.

(** Every accepted experimental import has this reference frame, independently
    of source admissibility or any assumed output-metadata certificate. *)
Theorem run_mutual_import_reference_frame {tgc : TemplateGuardChecker} sprop input checked :
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists raw, LeanMutualTranslate.import_mutual_file input ↦ LeanTranslate.ImportOk raw /\
 mutual_back_metadata (benv_of raw) (benv_of checked) /\
 (forall be t source, mutual_lean_of_term (benv_of raw) be t = Some source ->
    mutual_lean_of_term (benv_of checked) be t = Some source).
Proof.
 intro accepted. destruct (run_mutual_import_accepted sprop input checked accepted)
  as [raw [imported checked_run]].
 exists raw. split; [exact imported|]. split.
 - pose proof (run_template_nested_kernel_environment_view sprop raw checked checked_run) as [view constraints].
   rewrite view. apply mutual_kernel_environment_metadata.
 - intros be t source read. eapply mutual_checked_environment_preserves_read; eassumption.
Qed.
