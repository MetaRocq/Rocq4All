From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes Reflect.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateBidirectional TemplateRecursiveTyping TemplateDirectCheck TemplateDirectCheckEliminations.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
From Partial Require Util Partial.
From Stdlib Require ssreflect ssrbool.

Module ReplayWitness.
Import utils config BasicAst Universes PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICToTemplate
  TemplateConversion TemplateConversionFoundations TemplateBidirectional TemplateRecursiveTyping
  TemplateDirectCheck TemplateDirectCheckEliminations Util Partial ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).


(** The result of direct inference mentions only the erased term and
    its erased type. All members can use one common annotated block. *)
Definition representative Γ (co : bool) ds : Prop :=
  ∥ ∑ chosen : mfixpoint, ProofProduct
    (map template_erased_definition chosen = map template_erased_definition ds)
    (forall n d, nth_error chosen n = Some d ->
       Σ ⨾ Γ ⊢ (if co then tCoFix chosen n else tFix chosen n) : d.(dtype)) ∥.

Definition witness_spec
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) : Prop :=
  forall co Γ ds, wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ->
    guard co (trans_local Γ) (map template_erased_definition ds) = true ->
    representative Γ co ds.

Lemma keep_annotations guard :
  direct_recursive_guard_spec (Σ := Σ) guard -> witness_spec guard.
Proof.
  intros spec co Γ ds local types bodies accepted.
  pose proof (spec co Γ ds local types bodies accepted) as cert.
  destruct co.
  - destruct cert as [gd shape]. apply sq. exists ds. split; [reflexivity|].
    intros n d sel. eapply type_CoFix; first [eassumption|eauto].
  - destruct cert as [gd [shape [obs]]]. apply sq. exists ds. split; [reflexivity|].
    intros n d sel. eapply type_Fix; first [eassumption|eauto].
Qed.

(** A single invocation needs a witness only for the actual erased
    block. It need not certify unrelated blocks in the same environment. *)
Definition witness_at (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) Γ co raw : Prop :=
  forall ds, map template_erased_definition ds = raw ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ->
    guard co (trans_local Γ) raw = true -> representative Γ co ds.

(** The recursive inference proof of TemplateDirectCheckEliminations,
    with witness selection before member lookup. *)
Lemma direct_recursive_correct_at guard Γ is_cofix inputs n
    (guard_sound : witness_at guard Γ is_cofix (direct_recursive_definitions inputs))
    (wfΓ : wf_local Σ Γ)
    (types_correct : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs)
    (bodies_correct : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i => direct_check_contract (Σ := Σ) (Γ ,,, Ξ)
        i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  direct_inference_correct (Σ := Σ) Γ
    (if is_cofix then Ast.tCoFix (direct_recursive_definitions inputs) n
     else Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_recursive declarations universes guard (trans_local Γ) is_cofix inputs n).
Proof.
  unfold direct_recursive.
  destruct (direct_recursive_types_correct wfΣ hInj hNorm hComparison translated conversion _ _ types_correct) as [[accepted|] [computed sound]].
  - destruct sound as [[ds [same types]]].
    pose proof (wfΞ := recursive_context_certificate wfΣ Γ ds types wfΓ).
    pose proof (ctx := direct_recursive_context _ _ same). rw ctx.
    destruct (direct_recursive_bodies_correct wfΣ _ _ _ _ wfΞ same types (bodies_correct _ wfΞ))
      as [[checked|] [executed spec]].
    + destruct spec as [[out [erased [signature [outTypes outBodies]]]]].
      assert (body_types : All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
      { now rw -(recursive_signature_context _ _ signature). }
      destruct (guard is_cofix (trans_local Γ) (direct_recursive_definitions inputs)) eqn:guarded.
      * exists (option_map TemplateBasicAst.dtype (nth_error (direct_recursive_definitions inputs) n)).
        split.
        -- eapply direct_bind_some; [exact computed|].
           eapply direct_bind_some; [exact executed|]. try rw guarded; apply hasdef_ret.
        -- destruct (guard_sound out erased wfΓ outTypes body_types guarded)
             as [[chosen [same_raw ready]]].
           rw -erased -same_raw nth_error_map.
           destruct (nth_error chosen n) as [d|] eqn:selected; [|exact I].
           apply sq. eexists. exists d.(dtype).
           split; [split; [exact (ready n d selected)|destruct is_cofix; reflexivity]|reflexivity].
      * exists None. split; [|exact I].
        eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact executed|]. try rw guarded; apply hasdef_ret.
    + exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
      now apply direct_bind_none.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma direct_recursive_correct_witness guard
    (guard_sound : witness_spec guard) Γ is_cofix inputs n
    (wfΓ : wf_local Σ Γ)
    (types_correct : All (fun i => direct_inference_correct (Σ := Σ) Γ
      i.1.(TemplateBasicAst.dtype) (i.2.1 tt)) inputs)
    (bodies_correct : forall Ξ, wf_local Σ (Γ ,,, Ξ) ->
      All (fun i => direct_check_contract (Σ := Σ) (Γ ,,, Ξ)
        i.1.(TemplateBasicAst.dbody) (i.2.2 (trans_local (Γ ,,, Ξ)))) inputs) :
  direct_inference_correct (Σ := Σ) Γ
    (if is_cofix then Ast.tCoFix (direct_recursive_definitions inputs) n
     else Ast.tFix (direct_recursive_definitions inputs) n)
    (direct_recursive declarations universes guard (trans_local Γ) is_cofix inputs n).
Proof.
  apply direct_recursive_correct_at; [|exact wfΓ|exact types_correct|exact bodies_correct].
  intros ds erased local types bodies accepted.
  rw -erased in accepted. exact (guard_sound _ _ _ local types bodies accepted).
Qed.

End Correctness.
End ReplayWitness.
