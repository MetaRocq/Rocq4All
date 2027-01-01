(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Export Require TemplateContract.

Lemma translated_term_cast_free t : TemplateContract.cast_free (trans t) = true.
Proof.
  unfold TemplateContract.cast_free.
  revert t.
  fix IH 1.
  intros t. destruct t; cbn [trans trans_prim]; try reflexivity;
    try (rewrite TemplateContract.term_forall_mkApps by reflexivity);
    cbn [TemplateContract.term_forall Ast.pparams Ast.preturn Ast.pinvert];
    repeat (apply andb_true_intro; split); try apply IH; try reflexivity.
  all: try match goal with
  | |- forallb _ (map _ ?xs) = true =>
    induction xs; cbn [map forallb]; [reflexivity|];
    apply andb_true_intro; split; [cbn [Ast.bbody TemplateBasicAst.dtype TemplateBasicAst.dbody]
      ; repeat (apply andb_true_intro; split); apply IH|assumption]
  end.
  destruct prim as [tag payload]. destruct payload; cbn [trans_prim projT2 TemplateContract.term_forall];
    try reflexivity.
  repeat (apply andb_true_intro; split); try apply IH; try reflexivity.
  induction a.(array_value); cbn [map forallb]; [reflexivity|].
  apply andb_true_intro. split; [apply IH|assumption].
Qed.
