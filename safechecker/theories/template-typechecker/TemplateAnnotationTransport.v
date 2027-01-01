(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateDirectConversionModel
  TemplateDirectCheckApplication TemplateDirectCheckEliminations
  TemplateAnnotationDerivation TemplateBidirectional TemplateDirectCheckApplicationTrace.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma direct_saturated_environment_ext declarations declarations'
    (signatures : direct_signature_backend declarations)
    (signatures' : direct_signature_backend declarations')
    (same : declarations = declarations')
    (lookup : forall ind, @direct_signature_lookup declarations signatures ind =
      @direct_signature_lookup declarations' signatures' ind) raw count :
  @direct_saturated declarations signatures raw count =
  @direct_saturated declarations' signatures' raw count.
Proof.
  destruct same. destruct raw; cbn [direct_saturated]; try reflexivity.
  now rewrite lookup.
Qed.

Lemma direct_saturated_completed declarations raw count :
  @direct_saturated (staged_completed_view (stage_completed declarations))
    (staged_direct_signatures (stage_completed declarations)) raw count =
  @direct_saturated declarations (completed_direct_signatures declarations) raw count.
Proof.
  apply direct_saturated_environment_ext.
  - apply staged_completed_view_completed.
  - intro ind. symmetry. apply completed_direct_signature_lookup.
Qed.

Section Transport.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.
Context {source target : Ast.Env.global_declarations}
  {source_signature : direct_signature_backend source}
  {target_signature : direct_signature_backend target}
  (source_instance target_instance : universes_decl -> Instance.t -> bool).

Local Abbreviation derives_source :=
  (@TemplateAnnotationDerivation.annotation_derivation cf gc Σ source source_signature source_instance).
Local Abbreviation derives_target :=
  (@TemplateAnnotationDerivation.annotation_derivation cf gc Σ target target_signature target_instance).

Local Ltac transport_arguments gamma descend :=
  lazymatch goal with tr : direct_argument_trace _ ?rs ?xs ?ctx |- _ =>
    let go := fresh "telescope_transport" in
    let evidence := fresh "arguments" in
    refine ((fix go raw values telescope
      (evidence : direct_argument_trace (fun r a A => derives_source (ej_check gamma r a A)) raw values telescope) {struct evidence} :
        direct_argument_trace (fun r a A => derives_target (ej_check gamma r a A)) raw values telescope :=
        _) rs xs ctx tr);
    destruct evidence;
      [apply direct_trace_nil
      |eapply direct_trace_ass; [now apply descend|now apply go]
      |eapply direct_trace_def; now apply go]
  end.

Lemma annotation_derivation_ext
    (views : forall raw, @direct_cast_view source source_signature source_instance raw =
      @direct_cast_view target target_signature target_instance raw)
    (saturation : forall raw count, @direct_saturated source source_signature raw count =
      @direct_saturated target target_signature raw count) :
  forall j, derives_source j -> derives_target j.
Proof.
  fix convert 2. intros j evidence.
  destruct evidence.
  - eapply global; try eassumption. rewrite <- views. assumption.
  - now apply leaf.
  - now apply relative.
  - apply universe.
  - eapply projection; try eassumption. now apply convert.
  - eapply array; try eassumption; try now apply convert.
    lazymatch goal with H : All2 _ ?rs ?xs |- _ =>
      exact ((fix go raw values
        (tr : All2 (fun r x => derives_source (ej_check Γ r x A)) raw values) :
          All2 (fun r x => derives_target (ej_check Γ r x A)) raw values :=
          match tr with
          | All2_nil => All2_nil
          | All2_cons _ _ _ _ h tl => All2_cons (convert _ h) (go _ _ tl)
          end) rs xs H)
    end.
  - eapply string; try eassumption; try now apply convert.
    rewrite <- views. assumption.
  - eapply product; now apply convert.
  - eapply abstraction; now apply convert.
  - eapply binding; now apply convert.
  - eapply cast; try now apply convert. rewrite <- views. assumption.
  - eapply application; try eassumption; now apply convert.
  - eapply saturated.
    + rewrite <- saturation. eassumption.
    + lazymatch goal with H : direct_global_application_trace _ _ _ _ _ |- _ =>
        destruct H;
          [eapply direct_global_trace_ind; [eassumption|transport_arguments Γ convert]
          |eapply direct_global_trace_cstr; [eassumption|transport_arguments Γ convert]]
      end.
  - apply branches_nil.
  - eapply branches_cons; try eassumption; now apply convert.
  - eapply elimination; try eassumption; try now apply convert.
    transport_arguments Γ convert.
  - eapply sorting; try eassumption. now apply convert.
  - eapply checking; try eassumption. now apply convert.
  - apply block_nil.
  - eapply block_cons; try eassumption; now apply convert.
  - eapply recursive; try eassumption. now apply convert.
Qed.
End Transport.

Lemma annotation_cast_view_environment_ext declarations declarations'
    (signatures : direct_signature_backend declarations)
    (signatures' : direct_signature_backend declarations') valid_instance raw :
  declarations = declarations' ->
  (forall ind, @direct_signature_lookup declarations signatures ind =
    @direct_signature_lookup declarations' signatures' ind) ->
  @direct_cast_view declarations signatures valid_instance raw =
  @direct_cast_view declarations' signatures' valid_instance raw.
Proof.
  intros <- lookups. apply direct_cast_view_ext; [exact lookups|intros; reflexivity].
Qed.

Lemma annotation_derivation_completed
    {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    declarations valid_instance j :
  @TemplateAnnotationDerivation.annotation_derivation cf gc Σ
    declarations (completed_direct_signatures declarations) valid_instance j ->
  @TemplateAnnotationDerivation.annotation_derivation cf gc Σ
    (staged_completed_view (stage_completed declarations))
    (staged_direct_signatures (stage_completed declarations)) valid_instance j.
Proof.
  eapply annotation_derivation_ext.
  - intro raw. symmetry.
    apply annotation_cast_view_environment_ext.
    + apply staged_completed_view_completed.
    + intro ind. symmetry. apply completed_direct_signature_lookup.
  - intros. symmetry. apply direct_saturated_completed.
Qed.
