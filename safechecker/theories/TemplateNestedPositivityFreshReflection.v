(* Distributed under the terms of the MIT license. *)
(** A marker absent from a completely translated prefix is also absent from
    every well-typed source term and declared constant body in that prefix. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
 TemplateNestedPositivity TemplateNestedPositivityFresh PCUICNestedPositivityFreshness.
From Partial Require Import Util Partial PFix.
Import TemplateConversionEnvironment.

Lemma nested_translated_fresh ds raw name
 (translated : trans_global_decls ds = Some raw)
 (missing : template_lookup raw name = None) : lookup_global ds name = None.
Proof.
 destruct (lookup_global ds name) as [decl|] eqn:selected; [|reflexivity].
 destruct (template_lookup_translated_some _ _ _ _ translated selected) as [other [_ present]].
 rewrite missing in present. discriminate.
Qed.

