(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity.

(** The selected recursive prefix covers exactly the parameters which can
    contain the current block. Its length is metadata, not execution fuel. *)
Lemma nested_template_prefix_bound kn args :
 nested_template_prefix kn args <= #|args|.
Proof.
 induction args as [|a args ih]; cbn; [lia|].
 destruct (nested_template_prefix kn args); [destruct (template_no_ind_occ kn a)|]; lia.
Qed.

Lemma nested_template_prefix_suffix kn args :
 forallb (template_no_ind_occ kn) (skipn (nested_template_prefix kn args) args) = true.
Proof.
 induction args as [|a args ih]; [reflexivity|].
 cbn [nested_template_prefix].
 destruct (nested_template_prefix kn args) eqn:prefix.
 - destruct (template_no_ind_occ kn a) eqn:absent; cbn; cbn in ih;
   rewrite ?absent, ?ih; reflexivity.
 - cbn. exact ih.
Qed.

Lemma nested_template_prefix_minimal kn args n :
 forallb (template_no_ind_occ kn) (skipn n args) = true ->
 nested_template_prefix kn args <= n.
Proof.
 revert n. induction args as [|a args ih]; intros n absent; [cbn; lia|].
 destruct n as [|n].
 - cbn in absent. apply andb_prop in absent as [head tail].
   specialize (ih 0 tail). cbn [nested_template_prefix].
   assert (nested_template_prefix kn args = 0) by lia. rewrite H, head. lia.
 - cbn in absent. specialize (ih n absent). cbn [nested_template_prefix].
   destruct (nested_template_prefix kn args); [destruct (template_no_ind_occ kn a)|]; lia.
Qed.
