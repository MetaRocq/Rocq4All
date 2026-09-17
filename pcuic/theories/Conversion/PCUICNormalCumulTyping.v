(* Distributed under the terms of the MIT license. *)
(** Typing obligations discharged by deep normalization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICOpenStatementsCore PCUICValidityFull PCUICIotaTyping PCUICCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalSound PCUICNormalSpine.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.

Set Default Goal Selector "!".

(** Remaining obligations for the deep-normalization assembly. *)
Record deep_cumul_typing_gaps {cf : checker_flags} (Σ : global_env_ext) : Type := {
  deep_gaps_branch_spine : branch_spine_subst_stmt Σ ;
  deep_gaps_iota_irrel_spine : iota_irrel_rhs_stmt Σ ;
  deep_gaps_proj_arg : proj_arg_typing_stmt Σ ;
  deep_gaps_Case_right : CaseRightStatement Σ
}.

Arguments deep_gaps_branch_spine {cf Σ} _.
Arguments deep_gaps_iota_irrel_spine {cf Σ} _.
Arguments deep_gaps_proj_arg {cf Σ} _.
Arguments deep_gaps_Case_right {cf Σ} _.

Section DeepTyping.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.

(** Binary normalization supplies the right typing from a typed left side. *)
Lemma deep_conv_right_typing {Γ t u A} :
  typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u A -> typing Σ Γ u A.
Proof using wfΣ norm.
  intros ht hc.
  destruct (validity_sort_full ht) as [s hs].
  destruct (deep_conv_normalization_in Γ t u A s hc hs)
    as [nA [n [m [hnt [hnu heq]]]]].
  exact (deep_normal_typing Γ u m A nA s hnu).2.
Qed.

Lemma deep_fix_rhs : FixRhsStatement Σ.
Proof using wfΣ norm.
  intros Γ mfix idx args narg fn arg Targ T ht hu hc hn ha hr.
  eapply deep_conv_right_typing; [exact ht|].
  eapply cumul_fix; eassumption.
Qed.

Lemma deep_cofix_case_rhs : CoFixCaseRhsStatement Σ.
Proof using wfΣ norm.
  intros Γ ip p mfix idx args narg fn brs T ht hu.
  eapply deep_conv_right_typing; [exact ht|].
  eapply cumul_cofix_case; eassumption.
Qed.

Lemma deep_cofix_proj_rhs : CoFixProjRhsStatement Σ.
Proof using wfΣ norm.
  intros Γ p mfix idx args narg fn T ht hu.
  eapply deep_conv_right_typing; [exact ht|].
  eapply cumul_cofix_proj; eassumption.
Qed.

Lemma deep_conv_subst_proj : ConvSubstProjStatement Σ.
Proof using wfΣ norm.
  exact (conv_subst_proj_of_ind_params (deep_ind_params_subslet (Σ := Σ))).
Qed.

(** Supply the generic typing boundary from the four remaining obligations. *)
Definition cumul_typing_gaps_of_deep (gaps : deep_cumul_typing_gaps Σ) :
    cumul_typing_gaps Σ :=
  {| gaps_branch_spine := deep_gaps_branch_spine gaps ;
     gaps_iota_irrel_spine := deep_gaps_iota_irrel_spine gaps ;
     gaps_fix_rhs := deep_fix_rhs ;
     gaps_cofix_case_rhs := deep_cofix_case_rhs ;
     gaps_cofix_proj_rhs := deep_cofix_proj_rhs ;
     gaps_proj_arg := deep_gaps_proj_arg gaps ;
     gaps_conv_subst_proj := deep_conv_subst_proj ;
     gaps_Case_right := deep_gaps_Case_right gaps |}.

End DeepTyping.
