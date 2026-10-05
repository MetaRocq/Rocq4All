(* Distributed under the terms of the MIT license. *)
(** * Uniform integration of declaration-certified case branch recovery *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICCtxInst
  PCUICConversionBoundary PCUICGlobalEnv PCUICContextSubst PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICContextConversionTyp PCUICWeakeningTyp PCUICSubstCongr PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICSubslet PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch
  TemplateCaseTyping TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateGlobalHeadCompleteness TemplateGlobalApplicationCompleteness TemplateCaseCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section UniformBranchRecovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : Property2App Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** The recursive bound is uniform over both converted ambient contexts and
    reconstructed predicates. The expected-type transport is derived from
    declaration typing and the return comparison. *)
Theorem uniform_reconstructed_branch_body {Γ ci md id p i cd br raw}
    (hwΓ : wf_local Σ Γ)
    (declared : declared_constructor Σ (ci.(ci_ind), i) md id cd)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (cached : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
    (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort))) :
  let ptm := case_motive (case_predicate_context ci.(ci_ind) md id p) p in
  let source := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  typing Σ (Γ ,,, source.1) source.2 (tSort p.(psort)) ->
  uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards
    (Γ ,,, source.1) raw br.(bbody) source.2 ->
  eventually (fun fuel => forall Γ' (contexts : conv_ctx Σ Γ' Γ) (hwΓ' : wf_local Σ Γ')
    params' ret' ps'
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params'
      (List.rev (subst_instance p.(puinst) md.(ind_params)))),
    let p' := {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
      preturn := ret'; psort := ps'; pindices := p.(pindices) |} in
    let target := case_branch_type ci.(ci_ind) md id p' br
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i cd in
    typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p') ret' (tSort ps') ->
    cumulSpec0 typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) ret' (tSort p.(psort)) ->
    forall hwTarget,
    {result & (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards
      fuel (Γ' ,,, target.1) hwTarget raw = Some result) *
      cumulSpec0 typing Σ (Γ' ,,, target.1) Conv br.(bbody) result.π1 target.2}).
Proof.
  intros ptm source sorted [bound complete].
  exists bound. intros fuel enough Γ' contexts hwΓ' params' ret' ps' parameters p' target hret' returns hwTarget.
  destruct (context_conversion_extension wfΣ contexts hwΓ' (typing_wf_local hret))
    as [hwPredicate predicateContexts].
  pose proof (hretΓ' := context_conversion_typing (wfΣ := wfΣ) predicateContexts hwPredicate hret).
  destruct (context_conversion_extension wfΣ contexts hwΓ' (typing_wf_local sorted))
    as [hwSource sourceContexts].
  pose proof (sortedΓ' := context_conversion_typing (wfΣ := wfΣ) sourceContexts hwSource sorted).
  pose proof (oldConstructor := canonical_branch_constructor_from_sorted_branch wfΣ hwΓ' declared shape
    instance (cumul_ctx_inst_left parameters) cache cached hwPredicate sortedΓ').
  cbn zeta in oldConstructor. rw (case_branch_context_eq cached) in oldConstructor.
  destruct (reconstructed_branch_constructor wfΣ hwΓ' declared instance cached parameters oldConstructor)
    as [[newConstructor constructorComparison] [branchContexts heads]].
  assert (branchContexts' : conv_ctx Σ (Γ' ,,, source.1) (Γ' ,,, target.1)).
  { unfold source, target. rw !case_branch_type_fst
      (case_branch_context_eq (p := p) cached) (case_branch_context_eq (p := p') cached).
    exact branchContexts. }
  assert (targetContexts : conv_ctx Σ (Γ' ,,, target.1) (Γ ,,, source.1)).
  { eapply conv_ctx_trans; [exact hwTarget|exact hwSource| |exact sourceContexts].
    apply conv_ctx_sym; [exact hwSource|exact hwTarget|exact branchContexts']. }
  destruct (complete fuel enough (Γ' ,,, target.1) targetContexts hwTarget)
    as [result [found compared]].
  exists result. split; [exact found|].
  pose proof (types := reconstructed_branch_type_conversion wfΣ hInj hNorm hwΓ' declared shape instance
    cache cached parameters hretΓ' returns hret' sortedΓ').
  eapply cumul_Cumul; [exact compared|exact (cumul_typing wfΣ _ Conv _ _ _ types).2|exact types].
Qed.
End UniformBranchRecovery.

Section DeclarationBranchRecovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : Property2App Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall (fuel : nat) Γ, wf_local Σ Γ -> forall raw, option (inferred_term (Σ := Σ) Γ raw)).

Definition declaration_branch_input Γ ci md id p reference ptm i input : Type :=
  let cd := input.(input_constructor) in
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let source := case_branch_type ci.(ci_ind) md id reference br ptm i cd in
  let target := case_branch_type ci.(ci_ind) md id p br
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd in
  (declared_constructor Σ (ci.(ci_ind), i) md id cd *
    ((raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
      eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))) *
  (typing Σ (Γ ,,, source.1) source.2 (tSort reference.(psort)) *
    eventually (fun fuel => forall hwΔ,
      {result & (infer fuel (Γ ,,, target.1) hwΔ raw.(Ast.bbody) = Some result) *
        cumulSpec0 typing Σ (Γ ,,, target.1) Conv br.(bbody) result.π1 target.2})).

(** This is the branch walk used by case recovery. Its sorting callback is
    the declaration certificate builder, and its uniform bound depends only
    on the recursive branch body bounds. *)
Theorem recover_declared_branches_eventual Γ (hwΓ : wf_local Σ Γ) ci md id p
    reference_params reference_sort ptm inputs i
    (shape : wf_predicate md id p)
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (compared : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ reference_params p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (returns : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort))) :
  let reference := {| puinst := p.(puinst); pparams := reference_params;
    pcontext := p.(pcontext); preturn := p.(preturn); psort := reference_sort; pindices := p.(pindices) |} in
  wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id reference) ->
  Alli (declaration_branch_input Γ ci md id p reference ptm) i inputs ->
  eventually (fun fuel => forall context_certificates,
    {result & (recover_typed_branches wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        (infer fuel) Γ hwΓ ci md id p (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i
        (map input_constructor inputs) (map input_raw_branch inputs) context_certificates
        (declared_branch_type_checker wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
          Γ hwΓ ci.(ci_ind) md id p parameters instance returns) = Some result) *
      All2i (branch_reconstruction_agreement (Σ := Σ) Γ ci.(ci_ind) md id p
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) i inputs result.π1}).
Proof.
  intros reference hwReference source.
  pose (sorter := declared_branch_type_checker wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    Γ hwΓ ci.(ci_ind) md id p parameters instance returns).
  assert (ready : Alli (fun n input => eventually (fun fuel =>
    certified_branch_inference_ready (Σ := Σ) (infer fuel) Γ ci md id p
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) sorter n input)) i inputs).
  { eapply Alli_impl; [exact source|]. intros n input [[declared names] [sorted [bound bodies]]].
    exists bound. intros fuel enough. split; [|exact (bodies fuel enough)].
    split; [exact names|]. intros cached hwΔ.
    unfold sorter. apply declared_branch_type_checker_complete; [exact declared|].
    intro declaration.
    eapply certify_reconstructed_case_branch_type; eassumption. }
  destruct (eventually_alli _ _ _ ready) as [bound complete].
  exists bound. intros fuel enough context_certificates.
  exact (recover_certified_branches_complete wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
    (infer fuel) Γ ci md id p (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
    inputs i sorter (complete fuel enough) context_certificates hwΓ).
Qed.
End DeclarationBranchRecovery.

Section UniformDeclarationBranchRecovery.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : Property2App Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Definition reconstructed_branch_body_ready Γ ci md id p i input fuel : Type :=
  forall Γ' (contexts : conv_ctx Σ Γ' Γ) (hwΓ' : wf_local Σ Γ') params' ret' ps'
    (compared : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params'
      (List.rev (subst_instance p.(puinst) md.(ind_params)))),
  let p' := {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
    preturn := ret'; psort := ps'; pindices := p.(pindices) |} in
  let target := case_branch_type ci.(ci_ind) md id p' input.(input_reference_branch)
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i input.(input_constructor) in
  typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p') ret' (tSort ps') ->
  cumulSpec0 typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p)
    Conv p.(preturn) ret' (tSort p.(psort)) ->
  forall hwTarget,
  {result & (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards
    fuel (Γ' ,,, target.1) hwTarget input.(input_raw_branch).(Ast.bbody) = Some result) *
    cumulSpec0 typing Σ (Γ' ,,, target.1) Conv input.(input_reference_branch).(bbody) result.π1 target.2}.

Definition uniform_case_branch_input Γ ci md id p i input : Type :=
  let cd := input.(input_constructor) in
  let raw := input.(input_raw_branch) in
  let br := input.(input_reference_branch) in
  let source := case_branch_type ci.(ci_ind) md id p br
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd in
  (declared_constructor Σ (ci.(ci_ind), i) md id cd *
    ((raw.(Ast.bcontext) = map decl_name br.(bcontext)) *
      eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))) *
  (typing Σ (Γ ,,, source.1) source.2 (tSort p.(psort)) *
    uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards
      (Γ ,,, source.1) raw.(Ast.bbody) br.(bbody) source.2).

(** Uniform branch induction hypotheses suffice for the concrete declaration
    callback used by [infer_case]. There is one bound for every reconstructed
    ambient context, parameter list, return term and return sort. *)
Theorem recover_uniform_declared_branches Γ (hwΓ : wf_local Σ Γ) ci md id p inputs i
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)))
    (source : Alli (uniform_case_branch_input Γ ci md id p) i inputs) :
  eventually (fun fuel => forall Γ' (contexts : conv_ctx Σ Γ' Γ) (hwΓ' : wf_local Σ Γ')
    params' ret' ps'
    (parameters : ctx_inst (typing Σ) Γ' params' (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (compared : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params'
      (List.rev (subst_instance p.(puinst) md.(ind_params)))),
    let p' := {| puinst := p.(puinst); pparams := params'; pcontext := p.(pcontext);
      preturn := ret'; psort := ps'; pindices := p.(pindices) |} in
    forall (hret' : typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p') ret' (tSort ps')),
    cumulSpec0 typing Σ (Γ' ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) ret' (tSort p.(psort)) ->
    forall context_certificates,
    {result & (recover_typed_branches wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
        (infer_template wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards fuel)
        Γ' hwΓ' ci md id p' (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i
        (map input_constructor inputs) (map input_raw_branch inputs) context_certificates
        (declared_branch_type_checker wfΣ hInj hNorm hApp normalize conversion_budget head_fuel
          Γ' hwΓ' ci.(ci_ind) md id p' parameters instance hret') = Some result) *
      All2i (branch_reconstruction_agreement (Σ := Σ) Γ' ci.(ci_ind) md id p'
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) i inputs result.π1}).
Proof.
  assert (bodies : Alli (fun n input => eventually
    (reconstructed_branch_body_ready Γ ci md id p n input)) i inputs).
  { eapply Alli_impl; [exact source|]. intros n input [[declared [names cached]] [sorted complete]].
    exact (uniform_reconstructed_branch_body wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards
      hwΓ declared shape instance cache cached hret sorted complete). }
  destruct (eventually_alli _ _ _ bodies) as [bound bodiesReady].
  exists bound. intros fuel enough Γ' contexts hwΓ' params' ret' ps' parameters compared p' hret' returns
    context_certificates.
  destruct (context_conversion_extension wfΣ contexts hwΓ' (typing_wf_local hret))
    as [hwPredicate predicateContexts].
  assert (shape' : wf_predicate md id p').
  { destruct shape as [count names]. split; [|exact names]. cbn.
    pose proof (length := All2_length (cumul_ctx_inst_All2 compared)). cbn in count. lia. }
  apply recover_certified_branches_complete.
  pose proof (combined := Alli_mix source (bodiesReady fuel enough)).
  eapply Alli_impl; [exact combined|].
  intros n input [[[declared names] [sorted recursive]] body].
  split; [|exact (body Γ' contexts hwΓ' params' ret' ps' compared hret' returns)].
  split; [exact names|]. intros cached hwTarget.
  apply declared_branch_type_checker_complete; [exact declared|]. intro declaration.
  destruct (context_conversion_extension wfΣ contexts hwΓ' (typing_wf_local sorted))
    as [hwSource sourceContexts].
  pose proof (sortedΓ' := context_conversion_typing (wfΣ := wfΣ) sourceContexts hwSource sorted).
  eapply certify_reconstructed_case_branch_type; try eassumption.
Qed.
End UniformDeclarationBranchRecovery.

