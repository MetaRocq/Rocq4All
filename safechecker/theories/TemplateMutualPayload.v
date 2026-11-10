(* Distributed under the terms of the MIT license. *)
(** Accepted mutual imports retain declaration payloads in the round-trip
    normal form. This is a syntactic normal form; no evaluation of SProp
    proofs or new source/environment typing premise is used. *)
From Stdlib Require Import List NArith.
From Partial Require Import Partial Util PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanFormat LeanQuotient LeanTranslate LeanTranslateRun LeanBack LeanBackInj
 LeanNorm LeanNormProps TemplateContract LeanMutualTranslate LeanMutualTranslateRun LeanMutualResolve
 LeanMutualDone LeanMutualSourceQuotients LeanMutualQuotientMetadata LeanMutualQuotientReadback.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateNestedKernel TemplateKernelView
 TemplateKernelViewErase TemplateDirectEnvCheck TemplateMutualImport TemplateMutualRecursorPersistence.
Import ListNotations.

Lemma mutual_kernel_constant_payload univs retro prefix key c :
 exists viewed,
 kernel_decl_view univs retro prefix key (Env.ConstantDecl c) = Env.ConstantDecl viewed /\
 map_cst_terms norm_term viewed = map_cst_terms norm_term c /\
 mutual_quotient_fields c viewed.
Proof.
 destruct (mutual_kernel_quotient_fields univs retro prefix key c) as [viewed [equation fields]].
 exists viewed. split;[exact equation|]. split;[|exact fields].
 unfold kernel_decl_view in equation. destruct (direct_registered_tags retro key);
 injection equation as <-;[apply kv_constant_norm|reflexivity].
Qed.

Lemma mutual_kernel_decls_constant_payload univs retro declarations key c :
 In (key,Env.ConstantDecl c) declarations ->
 exists viewed,
 In (key,Env.ConstantDecl viewed) (kernel_decls_view univs retro declarations) /\
 map_cst_terms norm_term viewed = map_cst_terms norm_term c /\
 mutual_quotient_fields c viewed.
Proof.
 induction declarations as [|[name decl] rest IH];intros present;[contradiction|].
 cbn [kernel_decls_view]. destruct present as [same|present].
 - inversion same;subst name decl.
   destruct (mutual_kernel_constant_payload univs retro (kernel_decls_view univs retro rest) key c)
     as [viewed [equation fields]]. exists viewed. split;[left;now rewrite equation|exact fields].
 - destruct (IH present) as [viewed [included fields]]. exists viewed. split;[now right|exact fields].
Qed.

Theorem mutual_checked_constant_payload {tgc:TemplateGuardChecker} sprop raw checked key c :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 In (key,Env.ConstantDecl c) (Env.declarations raw) ->
 exists viewed,
 lookup (benv_of checked) key = Some (Env.ConstantDecl viewed) /\
 map_cst_terms norm_term viewed = map_cst_terms norm_term c /\
 mutual_quotient_fields c viewed.
Proof.
 intros accepted present.
 destruct (mutual_kernel_decls_constant_payload (Env.universes raw) (Env.retroknowledge raw)
   (Env.declarations raw) key c present) as [viewed [included fields]].
 exists viewed. split;[|exact fields].
 apply (LeanBackInj.In_lookup checked _ _ (proj2 (mutual_accepted_keys_unique _ _ _ accepted))).
 now rewrite (proj1 (run_template_nested_kernel_environment_view _ _ _ accepted)).
Qed.

Theorem mutual_checked_named_payload_normal_form {tgc:TemplateGuardChecker} sprop raw checked :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 norm_env (kernel_name_env checked) = norm_env (kernel_name_env raw).
Proof.
 intros accepted. destruct (run_template_nested_kernel_environment_view _ _ _ accepted) as [-> shape].
 now apply kernel_view_named_norm.
Qed.

Theorem run_mutual_import_payload_normal_form {tgc:TemplateGuardChecker} sprop input checked :
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists raw,
 LeanMutualTranslate.import_mutual_file input ↦ ImportOk raw /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 norm_env (kernel_name_env checked) = norm_env (kernel_name_env raw) /\
 (forall key c, In (key,Env.ConstantDecl c) (Env.declarations raw) ->
   exists viewed, lookup (benv_of checked) key = Some (Env.ConstantDecl viewed) /\
   map_cst_terms norm_term viewed = map_cst_terms norm_term c).
Proof.
 intros accepted. destruct (run_mutual_import_accepted _ _ _ accepted) as [raw [imported checked_run]].
 exists raw. split;[exact imported|]. split;[exact checked_run|].
 split;[eapply mutual_checked_named_payload_normal_form;exact checked_run|].
 intros key c present.
 destruct (mutual_checked_constant_payload _ _ _ _ _ checked_run present) as [viewed [found [payload fields]]].
 exists viewed. now split.
Qed.

(** The certificate's type retains the operational source translation in the
    same normal form, and its body remains the exact primitive reference. *)
Definition mutual_checked_quotient_payload G ds groups q mask :=
 exists pc cc env uctx own claimed state,
 universe_context (xq_univs q) mask = IOk (env,uctx) /\
 instance_of (map snd env) = IOk own /\
 mutual_annotated_source ds groups env (xq_type q) claimed state /\
 lookup G (kn (xq_name q) mask) = Some (Env.ConstantDecl pc) /\
 lookup G (quot_cert_of (kn (xq_name q) mask)) = Some (Env.ConstantDecl cc) /\
 norm_term (Env.cst_type cc) = norm_term claimed /\
 Env.cst_body cc = Some (tConst (kn (xq_name q) mask) own) /\
 quot_const_ok (kn (xq_name q) mask)
   (ExportJsonEnv.canon_cst (map_cst_terms norm_term pc)) = true.

Lemma mutual_record_checked_quotient_payload {tgc:TemplateGuardChecker}
 sprop raw checked ds groups q mask primitive certificate :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 In primitive (Env.declarations raw) -> In certificate (Env.declarations raw) ->
 quotient_records_metadata ds groups mask q primitive certificate ->
 LeanNormProps.quot_ok (XDQuot q) ->
 N.shiftr mask (N.of_nat (List.length (xq_univs q))) = 0%N ->
 mutual_checked_quotient_payload (benv_of checked) ds groups q mask.
Proof.
 intros accepted present cert_present metadata named bounded.
 destruct (quotient_records_readable _ _ _ _ _ _ named metadata bounded) as [pc [primary readable]].
 destruct metadata as [key [cert [env [uctx [rawpc [cc [own [claimed [state metadata]]]]]]]]].
 destruct metadata as [context [prim_decl [cert_decl [header [shape [instance [annotated
   [claimed_type [cert_header [cert_body cert_quot]]]]]]]]]].
 subst primitive. cbn in prim_decl. injection prim_decl as <-.
 assert (signature : certificate = (quot_cert_of (kn (xq_name q) mask),Env.ConstantDecl cc))
   by (destruct certificate;cbn in *;congruence).
 subst certificate.
 destruct (mutual_checked_constant_payload _ _ _ _ _ accepted present)
   as [viewpc [primary_lookup [primary_payload primary_fields]]].
 destruct (mutual_checked_constant_payload _ _ _ _ _ accepted cert_present)
   as [viewcc [cert_lookup [cert_payload cert_fields]]].
 exists viewpc,viewcc,env,uctx,own,claimed,state.
 split;[exact context|]. split;[exact instance|]. split;[exact annotated|].
 split;[exact primary_lookup|]. split;[exact cert_lookup|].
 split.
 - pose proof (f_equal Env.cst_type cert_payload) as same_type.
   cbn [map_cst_terms Env.cst_type] in same_type. now rewrite same_type,claimed_type.
 - split;[exact (proj2 (proj2 (proj2 cert_fields)) _ _ cert_body)|].
   now rewrite primary_payload.
Qed.

Theorem run_mutual_import_source_quotient_readback {tgc:TemplateGuardChecker}
 sprop input checked :
 (forall f, parse_lean input = Some f -> mutual_source_names_unique f = true) ->
 run_mutual_import sprop input ↦ MutualAccepted checked ->
 exists f resolved groups final raw,
 parse_lean input = Some f /\
 mutual_resolve_lines rs_init nil (lf_lines f) = IOk (resolved,groups) /\
 Env.declarations raw = st_decls final /\
 run_template_nested_kernel_environment sprop raw ↦ Some checked /\
 (forall q, In (XDQuot q) (List.rev (rs_decls resolved)) ->
   mutual_checked_quotient_payload (benv_of checked) (List.rev (rs_decls resolved)) groups q 0).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_source_quotient_semantics _ _ _ unique accepted)
   as [f [resolved [groups [final [raw [parsed [resolution [decls [checked_run complete]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros q observed. destruct (complete q observed)
   as [primitive [certificate [pc [present [cert_present [metadata rest]]]]]].
 eapply mutual_record_checked_quotient_payload;
 [exact checked_run|exact present|exact cert_present|exact metadata| |apply N.shiftr_0_l].
 pose proof (mutual_resolved_quotient_shape _ _ _ resolution) as shapes.
 exact (proj1 (Forall_forall _ _) shapes _ observed).
Qed.

Theorem run_mutual_import_translated_quotient_readback {tgc:TemplateGuardChecker}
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
   exists sorts,
     imap (level env) us = IOk sorts /\
     N.shiftr (sort_mask sorts) (N.of_nat (List.length (xq_univs q))) = 0%N /\
     mutual_checked_quotient_payload (benv_of checked) (List.rev (rs_decls resolved)) groups q (sort_mask sorts)).
Proof.
 intros unique accepted.
 destruct (run_mutual_import_translated_quotient_semantics _ _ _ unique accepted)
   as [f [resolved [groups [final [raw [parsed [resolution [decls [checked_run complete]]]]]]]]].
 exists f,resolved,groups,final,raw.
 split;[exact parsed|]. split;[exact resolution|]. split;[exact decls|]. split;[exact checked_run|].
 intros q before env name us t after found reached translated.
 destruct (complete q before env name us t after found reached translated)
   as [sorts [primitive [certificate [pc [levels [bounded [present [cert_present [metadata rest]]]]]]]]].
 exists sorts. split;[exact levels|]. split;[exact bounded|].
 eapply mutual_record_checked_quotient_payload;
 [exact checked_run|exact present|exact cert_present|exact metadata| |exact bounded].
 pose proof (mutual_resolved_quotient_shape _ _ _ resolution) as shapes.
 exact (proj1 (Forall_forall _ _) shapes _ (quotient_symbol_source _ _ _ found)).
Qed.
