(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List ssreflect.
From MetaRocq.Common Require Import BasicAst Kernames Universes config.
From MetaRocq.Utils Require Import MRSquash MRProd.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible PCUICConversionBoundary PCUICAst
  PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec PCUICPrimitiveFree
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICArityRaise PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateAnnotationSearch
  TemplateBidirectional TemplateDirectCheckEliminations TemplateDirectConversionModel
  TemplateConversionLazyDeltaCorrectness TemplateConversionSimulations
  TemplateConversionBackend TemplateConversionFoundations TemplateDirectCheckEliminationsTrace.
From MetaRocq.SafeChecker Require TemplateLNReferenceLeaves TemplateLNKernelSubstitution
  TemplateLNKernelReadback PCUICRaiseLift TemplateLNKernelTyping TemplateAnnotationDerivation
  TemplateLNHeadReduction.
From Partial Require Import Util Partial.
Import ListNotations.
Import TemplateLazyDeltaCorrectness.
Import TemplateConversionSimulation.
Import TemplateConversionReduction.

Module LN := TemplateLNKernelTyping.TemplateLNKernelTyping.
Module R := TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.
Module K := TemplateLNKernelReadback.TemplateLNKernelReadback.
Module H := TemplateLNKernelSubstitution.TemplateLNKernelSubstitution.
Module AD := TemplateAnnotationDerivation.
Module Head := TemplateLNHeadReduction.TemplateLNHeadReduction.

Local Open Scope type_scope.
Section HeadTrace.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.conversion_policy)
  (unfolds_valid : forall valid_instance,
    (forall univs inst, valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst) ->
    TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.policy_valid
      (Σ := Σ) (declarations := declarations) valid_instance unfolds).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation encoded_context Γ := (K.read_context (trans_local Γ)).
Local Abbreviation quoted Γ t := (K.read (length (trans_local Γ)) (trans t)).


Context `{signatures : direct_signature_backend declarations}.

(** The policy-specific proof supplies reduction evidence for the actual head
    observed by LN. Conversion alone cannot describe annotation provenance. *)
Definition head_with_reduction :=
  forall Γ source s result,
    Σ ⨾ Γ ⊢ source : tSort s ->
    R.head declarations universes unfolds (encoded_context Γ) Relevant
      (K.read (length Γ) (trans source)) ↦ result ->
    Head.exposed_type_head (K.close (length Γ) result) ->
    ∥ { endpoint : term &
      (result = K.read (length Γ) (trans endpoint)) ×
      (Σ ⨾ Γ ⊢ source ≡ endpoint : tSort s) ×
      TypingCertificates.whred Σ Γ source endpoint } ∥.

Context (exposed_head : head_with_reduction).

Definition positive_reconstruction valid_instance Γ raw erased inferred :=
  forall encoded, inferred ↦ Some encoded ->
  ∥ { t : term & { A : term &
      (Σ ⨾ Γ ⊢ t : A) × (trans t = erased) × (encoded = quoted Γ A) ×
      @AD.annotation_derivation cf gc Σ declarations signatures valid_instance (ej_infer Γ raw t A) } } ∥.

Lemma expose_product_with_reduction Γ source s result :
  Σ ⨾ Γ ⊢ source : tSort s ->
  LN.expose_product declarations universes unfolds (K.read_context (trans_local Γ))
    (K.read (length Γ) (trans source)) ↦ result ->
  Head.exposed_type_head (K.close (length Γ) result) ->
  ∥ { head : term & (result = K.read (length Γ) (trans head)) ×
    (Σ ⨾ Γ ⊢ source ≡ head : tSort s) × TypingCertificates.whred Σ Γ source head } ∥.
Proof.
  intros typed observed headed. unfold LN.expose_product in observed.
  destruct (K.syntax (K.read (length Γ) (trans source)));
    try exact (exposed_head Γ source s result typed observed headed).
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. subst result.
  apply sq. exists source. split; [reflexivity|]. split; [now apply conv_Refl|constructor].
Qed.

Lemma check_with_trace_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ raw erased inferred A s :
  positive_reconstruction valid_instance Γ raw erased inferred ->
  Σ ⨾ Γ ⊢ A : tSort s ->
  LN.check declarations universes unfolds valid_sort valid_instance (encoded_context Γ) inferred (quoted Γ A) ↦ Some tt ->
  ∥ { t : term & (Σ ⨾ Γ ⊢ t : A) × (trans t = erased) × @AD.annotation_derivation cf gc Σ declarations signatures valid_instance (ej_check Γ raw t A) } ∥.
Proof.
  intros inference sorted observation.
  unfold LN.check in observation.
  destruct (LN.bind_some_observation _ _ _ observation) as [encoded [computed compared]].
  destruct (inference _ computed) as [[t [B [typed [erased_t [-> trace]]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sB sortedB].
  assert (lifted : ∥ PCUICArityRaise.Raise Σ Γ B A ∥).
  { eapply (LN.check_returned_type_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds unfolds_valid); [exact valid_instance_spec|exact valid_sort_spec|exact sortedB|exact sorted|].
    unfold LN.check. eapply LN.bind_some_join; [apply hasdef_ret|exact compared]. }
  destruct lifted as [raised].
  destruct (PCUICRaiseLift.raise_lift wfΣ hNorm hInj hComparison typed sorted raised)
    as [t' [typed' same]].
  apply sq. exists t'. split; [exact typed'|]. split.
  2: { eapply AD.checking; eassumption. }
  rewrite <- erased_t. destruct same as [->|[P [b ->]]]; [reflexivity|].
  apply TemplateConversionSimulations.TemplateConversionReduction.trans_up_at.
Qed.


Lemma apply_argument_with_trace_sound valid_sort valid_instance
    (valid_instance_spec : forall univs inst,
       valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    Γ rawf rawa viewf viewa function_type argument_type :
  positive_reconstruction valid_instance Γ rawf viewf function_type ->
  positive_reconstruction valid_instance Γ rawa viewa argument_type ->
  forall result,
  LN.apply_argument declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
      (K.read (length (trans_local Γ)) viewa) argument_type function_type ↦ Some result ->
  (exists a, trans a = viewa) /\
  positive_reconstruction valid_instance Γ (Ast.mkApps rawf [rawa])
    (Ast.mkApps viewf [viewa]) (p_ret (Some result)).
Proof.
  intros function_sound argument_sound result observation.
  unfold LN.apply_argument in observation.
  destruct (LN.bind_some_observation _ _ _ observation) as [ty [inferred exposed]].
  destruct (function_sound _ inferred) as [[f [X [typed [erased [-> trace_f]]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sX sorted].
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ exposed)
    as [residual [observed continued]].
  have headed : Head.exposed_type_head (K.close (length Γ) residual).
  { unfold K.close, K.close_at.
    destruct (K.syntax residual);
      try solve [apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued; discriminate].
    constructor. }
  rw trans_local_length in observed.
  destruct (expose_product_with_reduction Γ X sX residual sorted observed headed)
    as [[head [encoded_head [converted reduced]]]].
  rewrite encoded_head in continued.
  destruct (trans head) eqn:shape; try solve [
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued; discriminate].
  destruct (TemplateConversionSimulation.template_trans_product_inv _ _ _ _ shape)
    as [sa [sb [A [B [[shapeH erasedA] erasedB]]]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as typedH.
  assert (typedf : Σ ⨾ Γ ⊢ f : tProd na sa sb A B).
  { rewrite <- shapeH. eapply (TemplateConversionSimulation.typing_source_surface_core wfΣ hInj hNorm).
    - eapply type_Conv; eassumption.
    - exact typedH. }
  destruct (TemplateConversionSimulation.source_surface_core_typing_sort wfΣ hInj hNorm typedH)
    as [sc typedC].
  rewrite shapeH in typedC.
  destruct (inversion_tProd typedC) as [domain sortedB].
  destruct (LN.bind_some_observation _ _ _ continued) as [[] [checked returned]].
  change (LN.check declarations universes unfolds valid_sort valid_instance (encoded_context Γ) argument_type
    (K.read (length Γ) t1) ↦ Some tt) in checked.
  rw -trans_local_length -erasedA in checked.
  destruct (check_with_trace_sound _ _ valid_instance_spec valid_sort_spec _ _ _ _ _ _ argument_sound
    (unlift_TypUniv domain) checked) as [[a [typeda [eraseda trace_a]]]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  split; [now exists a|].
  intros encoded returned.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  apply sq. exists (tApp na sa sb A B f a), (subst0 [a] B).
  split; [|split; [|split]].
  4: { eapply AD.application; [exact trace_f|exact trace_a|]. exists head. now split. }
  - eapply type_App; eassumption.
  - cbn [trans]. now rw erased eraseda.
  - change (H.instantiate [K.read (length (trans_local Γ)) viewa]
        (K.read_at (length Γ) 1 t2) = quoted Γ (subst0 [a] B)).
      rw trans_local_length -eraseda -erasedB.
      etransitivity; [exact (H.instantiate_read _ [trans a] (trans B))|].
      rewrite trans_subst.
      reflexivity.
Qed.

Section ApplicationSpine.
Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (valid_instance_spec : forall univs inst,
    valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst)
  (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
  (Γ : context).

Definition aligned_spine_argument
    (input : Ast.term * Ast.term) (computation : K.term * partial (option K.term)) :=
  computation.1 = K.read (length (trans_local Γ)) input.2 /\
  positive_reconstruction valid_instance Γ input.1 input.2 computation.2.

Local Lemma apply_spine_from_with_trace_sound inputs computed :
  Forall2 aligned_spine_argument inputs computed ->
  forall source erased values body,
    Forall (LN.is_read (length (trans_local Γ))) values ->
    positive_reconstruction valid_instance Γ source erased
      (p_ret (Some (LN.pending_at 0 values body))) ->
    positive_reconstruction valid_instance Γ (Ast.mkApps source (map fst inputs))
      (Ast.mkApps erased (map snd inputs))
      (LN.apply_spine_from declarations universes unfolds (encoded_context Γ)
        (LN.check declarations universes unfolds valid_sort valid_instance (encoded_context Γ))
        computed values body).
Proof.
  intros aligned.
  induction aligned as [|[raw raw_view] [encoded inferred] inputs rest [same argument] _ IH];
    intros source erased values body stable sound result ran.
  - exact (sound result ran).
  - cbn [map fst snd] in *. subst encoded.
    destruct (LN.apply_spine_step _ _ _ _ _ (length (trans_local Γ))
      _ _ _ _ _ _ _ ran) as [stepped [values' [body' [step [continued [shape agrees]]]]]].
    destruct (apply_argument_with_trace_sound valid_sort valid_instance valid_instance_spec valid_sort_spec
      Γ source raw erased raw_view _ _ sound argument stepped step)
      as [[b erased_argument] sound_step].
    have read_arg : LN.is_read (length (trans_local Γ))
        (K.read (length (trans_local Γ)) raw_view).
    { exists b. now rw erased_argument. }
    replace (Ast.mkApps source (raw :: map fst inputs)) with
      (Ast.mkApps (Ast.mkApps source [raw]) (map fst inputs)) by now rw AstUtils.mkApps_app.
    replace (Ast.mkApps erased (raw_view :: map snd inputs)) with
      (Ast.mkApps (Ast.mkApps erased [raw_view]) (map snd inputs)) by now rw AstUtils.mkApps_app.
    apply (IH (Ast.mkApps source [raw]) (Ast.mkApps erased [raw_view]) values' body');
      [| |exact continued].
    + destruct shape as [-> | ->]; repeat constructor; assumption.
    + rw -(agrees read_arg stable). exact sound_step.
Qed.

Lemma apply_spine_with_trace_sound source erased inputs computed function_type :
  positive_reconstruction valid_instance Γ source erased function_type ->
  Forall2 aligned_spine_argument inputs computed ->
  positive_reconstruction valid_instance Γ (Ast.mkApps source (map fst inputs))
    (Ast.mkApps erased (map snd inputs))
    (LN.apply_spine declarations universes unfolds (encoded_context Γ)
      (LN.check declarations universes unfolds valid_sort valid_instance (encoded_context Γ))
      computed function_type).
Proof.
  intros sound arguments result ran. unfold LN.apply_spine in ran.
  destruct (LN.bind_some_observation _ _ _ ran) as [ty [observed continued]].
  refine (apply_spine_from_with_trace_sound inputs computed arguments
    source erased [] ty (Forall_nil _) _ result continued).
  intros returned_type returned.
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  exact (sound _ observed).
Qed.

Lemma apply_arguments_with_trace_sound source erased inputs computed function_type :
  positive_reconstruction valid_instance Γ source erased function_type ->
  Forall2 aligned_spine_argument inputs computed ->
  positive_reconstruction valid_instance Γ (Ast.mkApps source (map fst inputs))
    (Ast.mkApps erased (map snd inputs))
    (LN.apply_arguments declarations universes unfolds valid_sort valid_instance (encoded_context Γ)
      computed function_type).
Proof.
  intros sound arguments. revert source erased function_type sound.
  induction arguments as [|[raw raw_view] [encoded inferred] inputs rest [same argument] _ IH];
    intros source erased function_type sound.
  - exact sound.
  - cbn [map fst snd LN.apply_arguments] in *. subst encoded.
    replace (Ast.mkApps source (raw :: map fst inputs)) with
      (Ast.mkApps (Ast.mkApps source [raw]) (map fst inputs)) by now rw AstUtils.mkApps_app.
    replace (Ast.mkApps erased (raw_view :: map snd inputs)) with
      (Ast.mkApps (Ast.mkApps erased [raw_view]) (map snd inputs)) by now rw AstUtils.mkApps_app.
    apply IH. intros result observed.
    destruct (apply_argument_with_trace_sound valid_sort valid_instance valid_instance_spec valid_sort_spec
      Γ source raw erased raw_view _ _ sound argument result observed) as [_ stepped].
    apply stepped, hasdef_ret.
Qed.

End ApplicationSpine.

Lemma infer_projection_with_trace_sound valid_instance Γ p raw erased_raw inferred :
  positive_reconstruction valid_instance Γ raw erased_raw inferred ->
  positive_reconstruction valid_instance Γ (Ast.tProj p raw) (Ast.tProj p erased_raw)
    (LN.infer_projection declarations universes unfolds (encoded_context Γ)
      p (K.read (length (trans_local Γ)) erased_raw) inferred).
Proof.
  intros source_sound result observation.
  unfold LN.infer_projection in observation.
  destruct (LN.bind_some_observation _ _ _ observation) as [ty [computed next]].
  destruct (source_sound _ computed) as [[c [A [typed [erased [-> trace_c]]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ next)
    as [residual [head_observed returned]].
  pose proof (type_Sort Σ Γ s (typing_wf_local sorted)
    (PCUICWfUniverses.typing_wf_sort wfΣ sorted)) as sort_sorted.
  assert (relevant : Sort.is_sprop (Sort.super s) = false)
    by (destruct s; reflexivity).
  rewrite trans_local_length in head_observed.
  have headed : Head.exposed_type_head (K.close (length Γ) residual).
  { destruct (R.head_sound wfΣ hInj hHeads hNorm hComparison translated unfolds
      Γ A (tSort s) (Sort.super s) residual sorted sort_sorted relevant head_observed)
      as [[head [encoded converted]]].
    pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as sorted_head.
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
    rw encoded K.read_context_length trans_local_length -erased
      LN.projection_result_read in returned.
    unfold direct_projection_result in returned.
    destruct (AstUtils.decompose_app (trans head)) as [phead args] eqn:decomposed.
    destruct phead as [| | | | | | | | | |ind inst| | | | | | | | | | | names payload expansion]; try discriminate.
    destruct (template_trans_inductive_inv wfΣ hInj hNorm sorted_head decomposed)
      as [params [shape erased_params]].
    rw encoded K.close_read -source_surface_core_trans shape.
    change (Head.exposed_type_head (Ast.mkApps (Ast.tInd ind inst) (map trans params))).
    constructor. }
  destruct (exposed_head Γ A s residual sorted head_observed headed)
    as [[H0 [read_head [converted reduced]]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as sorted_head.
  assert (typed_head : Σ ⨾ Γ ⊢ c : H0) by (eapply type_Conv; eassumption).
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  rw read_head K.read_context_length trans_local_length -erased
    LN.projection_result_read in returned.
  destruct (direct_projection_result declarations p (trans c) (trans H0))
    as [T|] eqn:computed_type; [|discriminate].
  cbn [option_map] in returned. injection returned as <-.
  destruct (direct_projection_result_with_trace_sound wfΣ hInj hNorm
    (completed_direct_environment_contract wfΣ declarations translated)
    Γ p c H0 s T typed_head sorted_head computed_type)
    as [[u [pars [sP [B [[shape projection_typed] returned_shape]]]]]].
  destruct (inversion_tProj projection_typed)
    as (md & id & cd & pd & declared & instance_ok & subject & count & parameters & sorted_type & sort_eq).
  set (exact_type := subst0 (c :: List.rev pars) pd.(proj_type)@[u]).
  have typed_exact : Σ ⨾ Γ ⊢ tProj p u pars sP c : exact_type.
  { eapply type_Proj; eassumption. }
  have type_origin : TemplateAnnotationSearch.principal_type Σ Γ (tProj p u pars sP c) = Some exact_type.
  { pose proof (declared_projection_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
    apply declared_projection_lookup_gen in found.
    change (PCUICAst.PCUICLookup.lookup_projection Σ p = Some (md, id, cd, pd)) in found.
    cbn [TemplateAnnotationSearch.principal_type]. now rw found. }
  have exact_result : direct_projection_result declarations p (trans c)
      (trans (tInd p.(proj_ind) u pars)) = Some (trans exact_type).
  { unfold exact_type. eapply (direct_projection_result_complete (signatures := completed_direct_signatures declarations)); try eassumption; exact (completed_direct_environment_contract wfΣ declarations translated). }
  have exact_returned : trans exact_type = T.
  { rw -shape source_surface_core_trans in exact_result.
    rw computed_type in exact_result. now inversion exact_result. }
  apply sq. exists (tProj p u pars sP c), exact_type.
  split; [|split; [|split]].
  - exact typed_exact.
  - cbn [trans]. now rewrite erased.
  - now rw trans_local_length exact_returned.
  - eapply AD.projection; [exact trace_c| |exact typed_exact|exact type_origin].
    exists H0. now split.
Qed.
End HeadTrace.

Section TransparentHeadTrace.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).

Lemma transparent_head_with_reduction guard :
  head_with_reduction (Σ := Σ) declarations (R.ln_only guard).
Proof.
  intros Γ source s result typed observed headed.
  destruct (Head.ln_only_type_head_reduction wfΣ hInj hHeads hNorm hComparison
    translated guard Γ source s result typed observed headed)
    as [[endpoint [[read_endpoint converted] reduced]]].
  apply sq. exists endpoint. repeat split; assumption.
Qed.
End TransparentHeadTrace.
