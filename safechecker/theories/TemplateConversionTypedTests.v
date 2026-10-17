(* Distributed under the terms of the MIT license. *)
(** Comparisons with constructed source typing derivations. Unlike the
    synthetic family fixtures, these tests assume no typing of the inputs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICWfUniverses PCUICAnnotatedCumulTyping PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete
  TemplateConversion TemplateConversionCorrectness TemplateConversionVariables
  TemplateConversionInference TemplateConversionInferenceSoundness TemplateConversionReduction TemplateConversionHeadReduction TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition typed_test_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition typed_test_decl := vass typed_test_name (Sort.super Sort.type0) (tSort Sort.type0).
Definition typed_test_context := [typed_test_decl;typed_test_decl].

Section Typings.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma typed_test_domain Γ (wfΓ : wf_local Σ Γ) :
  lift_typing typing Σ Γ (j_vass_s typed_test_name (tSort Sort.type0) (Sort.super Sort.type0)).
Proof.
  split; [exact tt|]. exists (Sort.super Sort.type0). split.
  - exact (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)).
  - now split.
Qed.

Lemma typed_test_extend Γ : wf_local Σ Γ -> wf_local Σ (typed_test_decl :: Γ).
Proof. intro wfΓ. exact (localenv_cons_abs wfΓ (typed_test_domain Γ wfΓ)). Qed.

Lemma typed_test_context_wf : wf_local Σ typed_test_context.
Proof. apply typed_test_extend. apply typed_test_extend. constructor. Qed.

Definition typed_test_left : typing Σ typed_test_context (tRel 0) (tSort Sort.type0) :=
  type_Rel Σ typed_test_context 0 typed_test_decl typed_test_context_wf eq_refl.
Definition typed_test_right : typing Σ typed_test_context (tRel 1) (tSort Sort.type0) :=
  type_Rel Σ typed_test_context 1 typed_test_decl typed_test_context_wf eq_refl.
Definition typed_test_sorted : typing Σ typed_test_context (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ typed_test_context Sort.type0 typed_test_context_wf (wf_sort_type0 Σ).

Definition typed_test_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0)
    (tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0) (tRel 0))
    (tRel 0).

Definition typed_test_beta_codomain :
  typing Σ (typed_test_decl :: typed_test_context) (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ _ Sort.type0 (typed_test_extend _ typed_test_context_wf) (wf_sort_type0 Σ).
Definition typed_test_beta_body :
  typing Σ (typed_test_decl :: typed_test_context) (tRel 0) (tSort Sort.type0) :=
  type_Rel Σ _ 0 typed_test_decl (typed_test_extend _ typed_test_context_wf) eq_refl.

Definition typed_test_beta_conversion :
  cumulSpec0 typing Σ typed_test_context Conv typed_test_beta (tRel 0) (tSort Sort.type0) :=
  cumul_beta typing Σ typed_test_context Conv typed_test_name (tSort Sort.type0) (tRel 0) (tRel 0)
    (tSort Sort.type0) (Sort.super Sort.type0) (Sort.super Sort.type0)
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain typed_test_beta_body typed_test_left.

Context (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Definition typed_test_beta_typed : typing Σ typed_test_context typed_test_beta (tSort Sort.type0) :=
  (cumul_typing wfΣ _ _ _ _ _ typed_test_beta_conversion).1.

Example established_type_variables_agree_with_certified :
  isconv_template_direct [] (template_constraint_universes Σ) 2
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans (tRel 0)) (trans (tRel 1)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted))).
Proof.
  apply (template_assumptions_agree (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    [] (template_constraint_universes Σ) 0 (di := typed_test_decl) (dj := typed_test_decl)); reflexivity.
Qed.

Example established_type_variables_are_rejected :
  isconv_template_direct [] (template_constraint_universes Σ) 2
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans (tRel 0)) (trans (tRel 1)) = Some false.
Proof. reflexivity. Qed.

Example established_beta_agrees_with_certified :
  isconv_template_direct [] (template_constraint_universes Σ) 1
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_beta) (trans (tRel 0)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_beta_typed) (sq typed_test_left) (sq typed_test_sorted))).
Proof.
  exact (template_beta_agrees (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    [] (template_constraint_universes Σ) 0
    (sq typed_test_beta_typed) (sq typed_test_left) (sq typed_test_sorted)).
Qed.

Example established_beta_is_accepted :
  isconv_template_direct [] (template_constraint_universes Σ) 1
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_beta) (trans (tRel 0)) = Some true.
Proof. reflexivity. Qed.

(** A genuine cache change: the source lambda records a let-expression as
    its codomain; the bare reader infers the let's reduct from the body. *)
Definition typed_test_cached_codomain :=
  tLetIn typed_test_name (Sort.super (Sort.super Sort.type0))
    (tSort Sort.type0) (tSort (Sort.super Sort.type0)) (tRel 0) (tSort (Sort.super Sort.type0)).

Lemma typed_test_cached_codomain_conversion Γ (wfΓ : wf_local Σ Γ) :
  cumulSpec0 typing Σ Γ Conv typed_test_cached_codomain (tSort Sort.type0)
    (tSort (Sort.super Sort.type0)).
Proof.
  assert (definition : lift_typing typing Σ Γ
    (Judge (Some (tSort Sort.type0)) (tSort (Sort.super Sort.type0))
      (Some (Sort.super (Sort.super Sort.type0))) (Some Relevant))).
  { split.
    - exact (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)).
    - exists (Sort.super (Sort.super Sort.type0)). split.
      + exact (type_Sort Σ Γ _ wfΓ (wf_sort_super (wf_sort_type0 Σ))).
      + now split. }
  pose proof (extended := localenv_cons_def (na := typed_test_name) wfΓ definition).
  apply cumul_zeta with (sB := Sort.super (Sort.super Sort.type0)); [exact definition| |].
  - exact (type_Rel Σ _ 0 _ extended eq_refl).
  - exact (type_Sort Σ _ _ extended (wf_sort_super (wf_sort_type0 Σ))).
Qed.

Definition typed_test_cached_lambda :=
  tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) typed_test_cached_codomain (tRel 0).

Lemma typed_test_cached_body :
  typing Σ (typed_test_decl :: typed_test_context) (tRel 0) typed_test_cached_codomain.
Proof.
  pose proof (conversion := typed_test_cached_codomain_conversion _
    (typed_test_extend _ typed_test_context_wf)).
  eapply type_Cumul.
  - exact typed_test_beta_body.
  - exact (cumul_typing wfΣ _ Conv _ _ _ conversion).1.
  - now apply cumul_Sym.
Qed.

Example established_lambda_reader_changes_the_cache :
  (template_infer [] (template_constraint_universes Σ) 2 (trans_local typed_test_context)
    (trans typed_test_cached_lambda) =
    Some (trans (tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0)))) *
  typing Σ typed_test_context typed_test_cached_lambda
    (tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0)).
Proof.
  exact (template_lambda_reader_sound_step wfΣ hInj hNorm [] (template_constraint_universes Σ) 1
    (na := typed_test_name)
    typed_test_sorted eq_refl
    (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ (typed_test_extend _ typed_test_context_wf))).1
    typed_test_cached_body typed_test_beta_codomain typed_test_beta_body eq_refl).
Qed.

(** The application records the reduct as its codomain, while its lambda
    records the let-expression. Both typings below are constructed. *)
Definition typed_test_mixed_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0) typed_test_cached_lambda (tRel 0).

Definition typed_test_mixed_beta_typed :
  typing Σ typed_test_context typed_test_mixed_beta (tSort Sort.type0) :=
  type_App Σ typed_test_context typed_test_cached_lambda typed_test_name
    (tSort Sort.type0) (tSort Sort.type0) (Sort.super Sort.type0) (Sort.super Sort.type0) (tRel 0)
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain
    established_lambda_reader_changes_the_cache.2 typed_test_left.

Example established_beta_with_distinct_annotations_agrees :
  isconv_template_direct [] (template_constraint_universes Σ) 1
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_mixed_beta) (trans (tRel 0)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_mixed_beta_typed) (sq typed_test_left) (sq typed_test_sorted))).
Proof.
  exact (template_beta_agrees (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    [] (template_constraint_universes Σ) 0
    (sq typed_test_mixed_beta_typed) (sq typed_test_left) (sq typed_test_sorted)).
Qed.

Example established_cached_lambda_reader_eventually :
  eventually (template_reader_success Σ [] (template_constraint_universes Σ)
    typed_test_context typed_test_cached_lambda).
Proof.
  apply (template_lambda_reader_eventually wfΣ hInj hNorm [] (template_constraint_universes Σ)
    (na := typed_test_name) typed_test_sorted eq_refl
    (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ (typed_test_extend _ typed_test_context_wf))).1
    typed_test_cached_body).
  exact (template_rel_reader_eventually wfΣ [] (template_constraint_universes Σ) typed_test_cached_body).
Qed.

Example established_application_reader_changes_the_cache :
  (template_infer [] (template_constraint_universes Σ) 3 (trans_local typed_test_context)
    (trans typed_test_mixed_beta) = Some (trans (tSort Sort.type0))) *
  typing Σ typed_test_context typed_test_mixed_beta (tSort Sort.type0).
Proof.
  exact (template_application_reader_sound_step wfΣ hInj [] (template_constraint_universes Σ) 2
    (C := tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0))
    established_lambda_reader_changes_the_cache.2 typed_test_left
    established_lambda_reader_changes_the_cache.2 eq_refl eq_refl).
Qed.

Example established_cached_lambda_has_fixed_reader_type :
  template_reader_complete Σ [] (template_constraint_universes Σ)
    typed_test_context typed_test_cached_lambda.
Proof.
  apply (template_lambda_reader_complete wfΣ hInj hNorm [] (template_constraint_universes Σ)
    (na := typed_test_name) typed_test_sorted eq_refl
    (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ (typed_test_extend _ typed_test_context_wf))).1
    typed_test_cached_body).
  exact (template_rel_reader_complete wfΣ [] (template_constraint_universes Σ) typed_test_cached_body).
Qed.

(** Two successive head contractions exercise the general surface trace
    theorem on a source whose typing is constructed from the kernel rules. *)
Definition typed_test_two_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0)
    (tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0) (tRel 0)) typed_test_beta.

Definition typed_test_two_beta_typed :
  typing Σ typed_test_context typed_test_two_beta (tSort Sort.type0) :=
  type_App Σ typed_test_context _ typed_test_name (tSort Sort.type0) (tSort Sort.type0)
    (Sort.super Sort.type0) (Sort.super Sort.type0) typed_test_beta
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain
    (annotated_app_head typed_test_beta_typed) typed_test_beta_typed.

Definition typed_test_two_beta_steps :
  template_surface_steps (trans typed_test_two_beta) (trans (tRel 0)) :=
  template_surface_cons (trans typed_test_two_beta) (trans typed_test_beta) (trans (tRel 0)) eq_refl
    (template_surface_cons (trans typed_test_beta) (trans (tRel 0)) (trans (tRel 0))
      eq_refl (template_surface_refl (trans (tRel 0)))).

Example established_two_beta_steps_preserve_typing_and_conversion :
  {u : term & (trans u = trans (tRel 0)) *
    cumulSpec0 typing Σ typed_test_context Conv typed_test_two_beta u (tSort Sort.type0)}.
Proof.
  exact (template_surface_steps_sound wfΣ hInj _ _ typed_test_two_beta_steps
    _ _ _ typed_test_two_beta_typed eq_refl).
Qed.

Example established_two_beta_steps_are_accepted :
  isconv_template_direct [] (template_constraint_universes Σ) 2
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_two_beta) (trans (tRel 0)) = Some true.
Proof. reflexivity. Qed.

Definition typed_test_alias_decl :=
  vass typed_test_name (Sort.super Sort.type0) typed_test_cached_codomain.
Definition typed_test_alias_context := typed_test_alias_decl :: typed_test_context.

Lemma typed_test_alias_context_wf : wf_local Σ typed_test_alias_context.
Proof.
  constructor; [exact typed_test_context_wf|].
  split; [exact tt|]. exists (Sort.super Sort.type0). split.
  - exact (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ typed_test_context_wf)).1.
  - now split.
Qed.

Definition typed_test_alias_variable :
  typing Σ typed_test_alias_context (tRel 0) typed_test_cached_codomain :=
  type_Rel Σ typed_test_alias_context 0 typed_test_alias_decl typed_test_alias_context_wf eq_refl.

Definition typed_test_alias_head_steps :
  template_head_contractions Σ typed_test_alias_context typed_test_cached_codomain (tSort Sort.type0).
Proof. econstructor; [apply template_head_zeta|constructor]. Defined.

(** The reader actually returns a let-expression as the variable's type.
    Its sort is obtained by reducing that type, with a bound for every
    larger budget and no assumed sort-reader completeness. *)
Example established_alias_sort_reader_complete declarations
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) :
  template_sort_complete Σ declarations (template_constraint_universes Σ)
    typed_test_alias_context (tRel 0).
Proof.
  apply (template_sort_reader_from_head_contractions wfΣ hInj translated
    (template_constraint_universes Σ) typed_test_alias_variable typed_test_alias_head_steps).
  exists 1. intros [|fuel] enough; [lia|]. reflexivity.
Qed.

Definition typed_test_two_beta_head_steps :
  template_head_contractions Σ typed_test_context typed_test_two_beta (tRel 0).
Proof.
  econstructor; [apply template_head_beta|].
  econstructor; [apply template_head_beta|constructor].
Defined.

Example established_two_beta_head_steps_preserve_type :
  cumulSpec0 typing Σ typed_test_context Conv typed_test_two_beta (tRel 0) (tSort Sort.type0).
Proof.
  exact (template_head_contractions_sound wfΣ hInj typed_test_two_beta_head_steps
    _ typed_test_two_beta_typed).
Qed.

End Typings.
