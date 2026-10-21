(* Distributed under the terms of the MIT license. *)
(** * Checked outer casts for direct Template inference

    Each cast type is checked by the structural core, and the recursively
    checked operand is compared with that type. Annotated witnesses and cast
    erasure live only in the soundness proof. The type returned at this
    boundary remains an exact erasure, so existing typed comparison totality
    applies unchanged. Casts inside core constructors or their types still
    require the general adaptation bridge. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateBidirectional TemplateDirectCheck.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition direct_cast declarations universes Γ A
    (declared_type : partial (option Ast.term))
    (operand : unit -> partial (option Ast.term)) : partial (option Ast.term) :=
  direct_bind (direct_sort declarations universes Γ declared_type) (fun _ =>
    direct_bind (direct_check declarations universes Γ (operand tt) A) (fun _ =>
      p_ret (Some A))).

Fixpoint template_direct_infer_casts declarations universes valid_sort valid_instance
    (raw : Ast.term) (Γ : Ast.Env.context) : partial (option Ast.term) :=
  match raw with
  | Ast.tCast t _ A =>
      direct_cast declarations universes Γ A
        (template_direct_infer declarations universes valid_sort valid_instance A Γ)
        (fun _ => template_direct_infer_casts declarations universes valid_sort valid_instance t Γ)
  | _ => template_direct_infer declarations universes valid_sort valid_instance raw Γ
  end.

Section Correctness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    {declarations : Ast.Env.global_declarations}
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition direct_adapted_spec Γ raw result : Prop :=
  match result with
  | None => True
  | Some A => ∥ ∑ t T, typing Σ Γ t T * template_adaptation raw (trans t) * (trans T = A) ∥
  end.
Definition direct_adapted_correct Γ raw (inferred : partial (option Ast.term)) : Prop :=
  exists result, inferred ↦ result /\ direct_adapted_spec Γ raw result.

Lemma direct_exact_adapted Γ raw inferred :
  direct_inference_correct (Σ := Σ) Γ raw inferred -> direct_adapted_correct Γ raw inferred.
Proof.
  intros [[A|] [computed sound]]; eexists; split; [exact computed| |exact computed|exact I].
  destruct sound as [[t [T [[typed erased] erasedT]]]]. apply sq.
  exists t, T. split; [split; [exact typed|]|exact erasedT]. rw erased. constructor.
Qed.

Lemma direct_check_adapted_correct Γ raw inferred A s
    (sorted : typing Σ Γ A (tSort s))
    (correct : direct_adapted_correct Γ raw inferred) :
  exists result, direct_check declarations universes (trans_local Γ) inferred (trans A) ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ t, typing Σ Γ t A * template_adaptation raw (trans t) ∥
    end.
Proof.
  destruct correct as [[B|] [computed sound]].
  - destruct sound as [[t [X [[typed adapted] erasedX]]]].
    assert (exact_origin : direct_inference_correct (Σ := Σ) Γ (trans t) inferred).
    { exists (Some B). split; [exact computed|]. apply sq. exists t, X.
      split; [split; [exact typed|reflexivity]|exact erasedX]. }
    destruct (direct_check_correct wfΣ hInj hNorm hComparison translated
      _ _ _ _ _ sorted exact_origin) as [[[]|] [checked sound]].
    + exists (Some tt). split; [exact checked|].
      destruct sound as [[u [typedu erasedu]]]. apply sq. exists u.
      split; [exact typedu|]. now rw erasedu.
    + exists None. split; [exact checked|exact I].
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_cast_correct Γ kind rawt rawA declared_type operand
    (type_correct : direct_inference_correct (Σ := Σ) Γ rawA declared_type)
    (operand_correct : direct_adapted_correct Γ rawt (operand tt)) :
  direct_adapted_correct Γ (Ast.tCast rawt kind rawA)
    (direct_cast declarations universes (trans_local Γ) rawA declared_type operand).
Proof.
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated _ _ _ type_correct)
    as [[s|] [sorted soundA]].
  - destruct soundA as [[A [typedA erasedA]]].
    destruct (direct_check_adapted_correct _ _ _ _ _ typedA operand_correct)
      as [[[]|] [checked soundt]].
    + exists (Some rawA). split.
      * unfold direct_cast. eapply direct_bind_some; [exact sorted|].
        rw -erasedA. eapply direct_bind_some; [exact checked|apply hasdef_ret].
      * destruct soundt as [[t [typed adapted]]]. apply sq. exists t, A.
        split; [split; [exact typed|now apply adapt_cast]|exact erasedA].
    + exists None. split; [|exact I]. unfold direct_cast.
      eapply direct_bind_some; [exact sorted|]. rw -erasedA. now apply direct_bind_none.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Theorem template_direct_infer_casts_correct raw Γ (wfΓ : wf_local Σ Γ) :
  direct_adapted_correct Γ raw
    (template_direct_infer_casts declarations universes valid_sort valid_instance raw (trans_local Γ)).
Proof.
  revert raw. fix ih 1. intro raw. destruct raw;
    try solve [apply direct_exact_adapted;
      exact (template_direct_infer_correct wfΣ hInj hNorm hComparison translated
        valid_sort valid_instance valid_sort_spec valid_instance_spec _ Γ wfΓ)].
  cbn [template_direct_infer_casts]. apply direct_cast_correct; [|apply ih].
  exact (template_direct_infer_correct wfΣ hInj hNorm hComparison translated
    valid_sort valid_instance valid_sort_spec valid_instance_spec _ Γ wfΓ).
Qed.

Corollary template_direct_infer_casts_total raw Γ (wfΓ : wf_local Σ Γ) :
  defined (template_direct_infer_casts declarations universes valid_sort valid_instance raw (trans_local Γ)).
Proof.
  destruct (template_direct_infer_casts_correct raw Γ wfΓ) as [answer [[domain computed] sound]].
  exact domain.
Qed.

Corollary template_direct_infer_casts_sound raw Γ A (wfΓ : wf_local Σ Γ) :
  template_direct_infer_casts declarations universes valid_sort valid_instance raw (trans_local Γ) ↦ Some A ->
  ∥ ∑ t T, typing Σ Γ t T * template_adaptation raw (trans t) * (trans T = A) ∥.
Proof.
  intro accepted. destruct (template_direct_infer_casts_correct raw Γ wfΓ) as [answer [computed sound]].
  pose proof (same := direct_hasdef_unique _ _ _ computed accepted). subst answer. exact sound.
Qed.
End Correctness.

Definition direct_casts_domain declarations levels constraints valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints valid_sort Γ) :
    defined (template_direct_infer_casts declarations (template_constraint_universes constraints)
      valid_sort (direct_instanceb levels constraints) raw Γ).
Proof.
  destruct certificate as [cf Σ [wfΣ] [hInj] [hNorm] [hComparison] [translated]
    lvs agrees sorts [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints.
  exact (template_direct_infer_casts_total wfΣ hInj hNorm hComparison translated
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) raw Δ wfΔ).
Qed.

Definition infer_template_direct_with_casts declarations levels constraints valid_sort raw Γ
    (certificate : direct_checking_certificate declarations levels constraints valid_sort Γ) : option Ast.term :=
  value (template_direct_infer_casts declarations (template_constraint_universes constraints)
    valid_sort (direct_instanceb levels constraints) raw Γ)
    (direct_casts_domain declarations levels constraints valid_sort raw Γ certificate).

Theorem infer_template_direct_with_casts_sound declarations levels constraints valid_sort raw Γ certificate A :
  infer_template_direct_with_casts declarations levels constraints valid_sort raw Γ certificate = Some A ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) Δ t T,
      All_local_env (lift_typing1 (@typing cf Σ)) Δ * (trans_local Δ = Γ) * @typing cf Σ Δ t T *
      template_adaptation raw (trans t) * (trans T = A) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf Σ [wfΣ] [hInj] [hNorm] [hComparison] [translated]
    lvs agrees sorts [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints.
  destruct (template_direct_infer_casts_sound wfΣ hInj hNorm hComparison translated
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) raw Δ A wfΔ computed) as [[t [T [[typed adapted] erasedT]]]].
  apply sq. exists cf, Σ, Δ, t, T. repeat split; assumption || reflexivity.
Qed.
