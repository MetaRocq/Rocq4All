(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Export Require TemplateContract.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateConversion
  TemplateConversionTwoContexts TemplateDirectConversionModel TemplateDirectCheck
  TemplateDirectCheckEliminations TemplateDirectCheckTrace TemplateDirectReconstruction.
From Partial Require Import Util Partial.
Import DirectReconstruction.
Local Open Scope type_scope.

Section SuccessfulRuns.
Context (cumulative : bool).
Local Instance reconstruction_flags : checker_flags :=
  {| use_cumulativity := cumulative; use_sprop := false |}.
Context {gc : GuardChecker} {Σ : global_env_ext} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {retro : PCUICPrimitiveFree.RetroknowledgeWellformed Σ}
  {declarations : Ast.Env.global_declarations}
  {signatures : direct_signature_backend declarations}
  {backend : template_split_backend declarations (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend)
  (head_reduction : direct_head_reduction_contract Σ declarations backend)
  (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
  (valid_instance_spec : forall univs u, valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation run :=
  (template_direct_infer_terms declarations (template_universes Σ) valid_sort valid_instance guard).
Local Abbreviation reconstruct :=
  (@annotation_derivation reconstruction_flags gc Σ declarations signatures backend valid_sort valid_instance guard).
Local Abbreviation castfree :=
  (@cast_free_guard_spec reconstruction_flags gc Σ declarations signatures backend valid_sort valid_instance guard).

(** Both corollaries apply under either value of [cumulative]. The same
    annotated term and type witness typing, both erasure equalities, and
    reconstruction of the original source. *)
Example cast_free_reconstruction Γ raw A :
  castfree ->
  TemplateContract.cast_free raw = true ->
  wf_local Σ Γ ->
  run raw (trans_local Γ) ↦ Some A ->
  ∥ ∑ t T, ((Σ ⨾ Γ ⊢ t : T) * (trans t = view raw) * (trans T = A)) *
    reconstruct (ej_infer Γ raw t T) ∥.
Proof.
  intros sound free local accepted.
  eapply cast_free_infer_success; eassumption.
Qed.

Example translated_term_reconstruction Γ x A :
  castfree ->
  wf_local Σ Γ ->
  run (trans x) (trans_local Γ) ↦ Some A ->
  ∥ ∑ t T, ((Σ ⨾ Γ ⊢ t : T) * (trans t = view (trans x)) * (trans T = A)) *
    reconstruct (ej_infer Γ (trans x) t T) ∥.
Proof.
  intros sound local accepted.
  eapply translated_infer_success; eassumption.
Qed.

Example cumulative_checking_retains_lifts Γ raw t T A P s :
  cumulative = true ->
  reconstruct (ej_infer Γ raw t T) ->
  Σ ⨾ Γ ⊢ up_at P s t : A ->
  reconstruct (ej_check Γ raw (up_at P s t) A).
Proof.
  intros _ traced typed.
  eapply checking; [exact traced|right; now exists P, s|exact typed].
Qed.

(** The residual sort must be valid for the signature that carries the
    reconstruction derivation. A separate well-typed witness is insufficient. *)
Example residual_sort_on_reconstructed_signature Γ raw ty pos depth residual :
  cumulative = false ->
  @traced_signature_callbacks reconstruction_flags gc Σ declarations signatures backend
    valid_sort valid_instance guard raw ->
  wf_local Σ Γ ->
  direct_infer_recursive_signature declarations (template_universes Σ)
    (fun _ => view) (fun _ => run) true raw (trans_local Γ) pos depth
    ↦ Some (ty, Some residual) ->
  ∥ ∑ t T, (Σ ⨾ Γ ⊢ t : T) * (trans t = view raw) * (trans T = ty) *
    (fix_result_sort pos t = Some residual) * reconstruct (ej_infer Γ raw t T) ∥.
Proof.
  intros disabled callbacks local accepted.
  assert (mode : true = true -> use_cumulativity = false) by (intros _; exact disabled).
  assert (correct : signature_correct valid_sort valid_instance guard Γ raw pos true
    (direct_infer_recursive_signature declarations (template_universes Σ)
      (fun _ => view) (fun _ => run) true raw (trans_local Γ) pos depth)).
  { eapply traced_infer_recursive_signature_correct; eassumption. }
  destruct correct as [result [computed traced]].
  pose proof (same := direct_hasdef_unique _ _ _ computed accepted).
  subst result.
  destruct traced as [[t [T [[[[typed erased] returned] [r [same sorted]]] trace]]]].
  injection same as <-.
  apply sq. exists t, T. repeat split; assumption.
Qed.
End SuccessfulRuns.
