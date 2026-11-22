(* Distributed under the terms of the MIT license. *)
(** Guarded positive proposals inherit soundness and termination from the
    existing comparators. Only the final, unrestricted machine decides false. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralComparison.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From MetaRocq.SafeChecker Require Import TemplateConversion
  TemplateConversionRequestGuard TemplateConversionLazyDeltaCorrectness
  TemplateConversionLazyDeltaSoundness TemplateConversionTwoContexts
  TemplateConversionStructuralArguments.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedEnvironment UntypedEnvironmentRecursive
  UntypedOpaqueConversion UntypedSource UntypedConversionSoundness
  UntypedLocalSoundness UntypedCompleteness UntypedLazyDeltaCompleteness UntypedRecursiveCompleteness
  UntypedStructuralArguments.
From Partial Require Import Util Partial PFix.
Import TemplateLazyDeltaCorrectness.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma opaque_probe_replays declarations body Γ t u :
  opaque_positive_probe declarations body Γ t u ↦ Some true ->
  computational_pfix body (untyped_conv Γ t u) ↦ Some true.
Proof.
  unfold opaque_positive_probe. intro computed.
  destruct (hasdef_bind_inv _ _ _ computed) as [observed [prefix returned]].
  apply hasdef_ret_inv in returned.
  destruct observed as [[[]|]|]; try discriminate.
  now apply RequestGuard.run_replays in prefix.
Qed.

Lemma opaque_probe_ready declarations body Γ t u answer :
  computational_pfix body (untyped_conv Γ t u) ↦ Some answer ->
  exists result : bool, opaque_positive_probe declarations body Γ t u ↦ Some result.
Proof.
  intro computed.
  destruct (RequestGuard.run_progress body (opaque_request_allowed declarations)
    (untyped_conv Γ t u) (Some answer) computed) as [observed [prefix _]].
  unfold opaque_positive_probe.
  destruct observed as [[[]|]|].
  all: eexists; eapply hasdef_bind; [exact prefix|apply hasdef_ret].
Qed.

Lemma opaque_reference_run_reference declarations universes
    `{backend : template_split_backend declarations universes} q answer :
 computational_pfix (opaque_reference_body declarations universes) q ↦ answer <->
 graph (Untyped.step declarations universes) q answer.
Proof. symmetry;apply computational_pfix_graph_iff. Qed.

Lemma completed_unique {A}(p:partial A)a b:p↦a->p↦b->a=b.
Proof.
 intros first second. transitivity(value p(proj1 second));
 [symmetry;apply(proj2 first)|apply(proj2 second)].
Qed.

Lemma opaque_environment_reference declarations universes
 `{backend:template_split_backend declarations universes}Γ t u:
 opaque_environment_attempt declarations universes Γ t u=Some true->
 untyped_reference_conversion declarations universes Γ t u↦Some true.
Proof.
 intro accepted. apply untyped_graph_value.
 eapply UntypedEnvironmentRecursive.attempt_sound;exact accepted.
Qed.

Lemma opaque_mode_ready declarations universes
 `{backend:template_split_backend declarations universes} enabled Γ t u answer
 (retained:opaque_conversion_reference declarations universes Γ t u↦Some answer)
 (reference:untyped_reference_conversion declarations universes Γ t u↦Some answer)
 (ready:exists observed,@template_backend_conversion_probe declarations universes backend Γ t u↦observed)
 (sound:forall proposed,@template_backend_conversion_probe declarations universes backend Γ t u↦Some proposed->
   untyped_reference_conversion declarations universes Γ t u↦Some proposed):
 opaque_conversion_mode declarations universes enabled Γ t u↦Some answer.
Proof.
 unfold opaque_conversion_mode. destruct enabled;[|exact retained].
 destruct(template_native_disjoint t u);[exact retained|].
 destruct ready as[[proposed|]computed].
 - pose proof(completed_unique _ _ _ reference(sound proposed computed))as same.
   assert(answer=proposed)as -> by congruence.
   eapply hasdef_bind;[exact computed|apply hasdef_ret].
 - eapply hasdef_bind;[exact computed|].
   destruct(opaque_environment_attempt declarations universes Γ t u)as[[|]|]eqn:accepted;
   try exact retained.
   pose proof(opaque_environment_reference _ _ _ _ _ accepted)as yes.
   pose proof(completed_unique _ _ _ reference yes)as same.
   assert(answer=true)as -> by congruence. apply hasdef_ret.
Qed.

Lemma boolean_verdict_unique (first second:bool)(P:Prop):
 (first=true<->P)->(second=true<->P)->first=second.
Proof.
 intros a b;destruct first,second;try reflexivity.
 - pose proof(proj2 b(proj1 a eq_refl));discriminate.
 - pose proof(proj2 a(proj1 b eq_refl));discriminate.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}.
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}
  (translated : untyped_source_contract Σ declarations backend).

Local Definition oracle_ready
    (compare : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool)) :=
  forall Γ t u A B s r,
    typing Σ Γ t A -> typing Σ Γ u B ->
    typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
    lazy_delta_base_types Σ Γ A B ->
    exists answer : bool, compare (trans_local Γ) (trans t) (trans u) ↦ Some answer.

Lemma opaque_reference_sound Γ t u :
  opaque_reference_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro computed. apply opaque_probe_replays in computed.
  apply opaque_reference_run_reference in computed.
  apply untyped_graph_value in computed.
  intros _ Δ a b context_eq left_eq right_eq. subst Γ t u.
  exact (untyped_reference_checker_sound wfΣ hInj hHeads hNorm hComparison
    translated Δ a b computed).
Qed.

Lemma opaque_reference_ready : oracle_ready (opaque_reference_probe declarations universes).
Proof.
  intros Γ t u A B s r left right sortedL sortedR related.
  destruct (untyped_lazy_delta_reference_defined wfΣ hInj hHeads hNorm hComparison
    translated Γ t u A B s r left right sortedL sortedR related) as [answer computed].
  assert (computational_pfix (opaque_reference_body declarations universes)
    (untyped_conv (trans_local Γ) (trans t) (trans u)) ↦ Some answer) as optimized.
  { apply opaque_reference_run_reference.
    apply(proj2(computational_pfix_graph_iff _ _ _));exact computed. }
  exact (opaque_probe_ready declarations _ _ _ _ answer optimized).
Qed.

Lemma opaque_frontend_sound Γ t u :
  opaque_frontend_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  exact (structural_arguments_sound wfΣ hInj hHeads hNorm hComparison
    (opaque_reference_probe declarations universes) opaque_reference_sound Γ t u).
Qed.

Lemma opaque_frontend_lazy_sound Γ t u :
  opaque_frontend_probe declarations universes Γ t u ↦ Some true ->
  lazy_delta_comparison_sound (Σ := Σ) Γ t u.
Proof.
  intro computed. apply (structural_comparison_lazy wfΣ hInj hHeads hNorm hComparison).
  exact (opaque_frontend_sound Γ t u computed).
Qed.

Lemma opaque_frontend_ready : oracle_ready (opaque_frontend_probe declarations universes).
Proof.
  exact (structural_arguments_defined wfΣ hInj hHeads hNorm hComparison
    (opaque_reference_probe declarations universes) opaque_reference_sound opaque_reference_ready).
Qed.

Lemma opaque_base_sound Γ t u :
  opaque_base_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro computed. apply opaque_probe_replays in computed.
  apply computational_pfix_graph_iff in computed.
  exact (recursive_request_sound_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_frontend_probe declarations universes) opaque_frontend_lazy_sound
    (untyped_conv Γ t u) (Some true) computed).
Qed.

Lemma opaque_base_ready : oracle_ready (opaque_base_probe declarations universes).
Proof.
  intros Γ t u A B s r left right sortedL sortedR related.
  destruct (recursive_defined_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_frontend_probe declarations universes) opaque_frontend_lazy_sound opaque_frontend_ready
    Γ t u A B s r left right sortedL sortedR related) as [answer computed].
  exact (opaque_probe_ready declarations _ _ _ _ answer computed).
Qed.

Lemma opaque_structural_sound Γ t u :
  opaque_structural_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  exact (structural_arguments_sound wfΣ hInj hHeads hNorm hComparison
    (opaque_base_probe declarations universes) opaque_base_sound Γ t u).
Qed.

Lemma opaque_structural_lazy_sound Γ t u :
  opaque_structural_probe declarations universes Γ t u ↦ Some true ->
  lazy_delta_comparison_sound (Σ := Σ) Γ t u.
Proof.
  intro computed. apply (structural_comparison_lazy wfΣ hInj hHeads hNorm hComparison).
  exact (opaque_structural_sound Γ t u computed).
Qed.

Lemma opaque_structural_ready : oracle_ready (opaque_structural_probe declarations universes).
Proof.
  exact (structural_arguments_defined wfΣ hInj hHeads hNorm hComparison
    (opaque_base_probe declarations universes) opaque_base_sound opaque_base_ready).
Qed.

Lemma opaque_nested_sound Γ t u :
  opaque_nested_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  intro computed. apply opaque_probe_replays in computed.
  apply computational_pfix_graph_iff in computed.
  exact (recursive_request_sound_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_structural_probe declarations universes) opaque_structural_lazy_sound
    (untyped_conv Γ t u) (Some true) computed).
Qed.

Lemma opaque_nested_ready : oracle_ready (opaque_nested_probe declarations universes).
Proof.
  intros Γ t u A B s r left right sortedL sortedR related.
  destruct (recursive_defined_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_structural_probe declarations universes) opaque_structural_lazy_sound opaque_structural_ready
    Γ t u A B s r left right sortedL sortedR related) as [answer computed].
  exact (opaque_probe_ready declarations _ _ _ _ answer computed).
Qed.

Lemma opaque_argument_sound Γ t u :
  opaque_argument_probe declarations universes Γ t u ↦ Some true ->
  comparison_sound (Σ := Σ) Γ t u (Some true).
Proof.
  exact (structural_arguments_sound wfΣ hInj hHeads hNorm hComparison
    (opaque_nested_probe declarations universes) opaque_nested_sound Γ t u).
Qed.

Lemma opaque_argument_lazy_sound Γ t u :
  opaque_argument_probe declarations universes Γ t u ↦ Some true ->
  lazy_delta_comparison_sound (Σ := Σ) Γ t u.
Proof.
  intro computed. apply (structural_comparison_lazy wfΣ hInj hHeads hNorm hComparison).
  exact (opaque_argument_sound Γ t u computed).
Qed.

Lemma opaque_argument_ready : oracle_ready (opaque_argument_probe declarations universes).
Proof.
  exact (structural_arguments_defined wfΣ hInj hHeads hNorm hComparison
    (opaque_nested_probe declarations universes) opaque_nested_sound opaque_nested_ready).
Qed.

Theorem opaque_complete_mode enabled Γ t u A s
  (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer, opaque_conversion_mode declarations universes enabled
    (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
 destruct(untyped_complete_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_argument_probe declarations universes) opaque_argument_lazy_sound opaque_argument_ready
    Γ t u A s left right sorted)as[answer[computed correct]].
 destruct(UntypedGlobalCompleteness.untyped_reference_complete wfΣ hInj hHeads hNorm
    hComparison translated Γ t u A s left right sorted)as[original[reference correct_reference]].
 assert(answer=original)as same by(eapply boolean_verdict_unique;[exact correct|exact correct_reference]).
 subst original. exists answer;split;[|exact correct].
 eapply opaque_mode_ready;[exact computed|exact reference| |].
 - exact(source_probe_common_defined _ _ _ translated Γ t u A s left right sorted).
 - intros proposed run. exact(source_probe_reference _ _ _ translated _ _ _ _ run).
Qed.

Theorem opaque_complete Γ t u A s
  (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer, opaque_conversion declarations universes
    (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof. exact(opaque_complete_mode(TemplateClosureOptions.closure_execution_enabled tt)Γ t u A s left right sorted). Qed.

Lemma opaque_retained_types_complete Γ t u s r
 (left:typing Σ Γ t(tSort s))(right:typing Σ Γ u(tSort r)):
 exists answer,untyped_reference_conversion declarations universes
  (trans_local Γ)(trans t)(trans u)↦Some answer /\
  (answer=true<->∥Chain Σ Γ t u∥).
Proof.
 pose proof(sortedL:=type_Sort Σ Γ s(typing_wf_local left)(typing_wf_sort wfΣ left)).
 pose proof(sortedR:=type_Sort Σ Γ r(typing_wf_local right)(typing_wf_sort wfΣ right)).
 assert(lazy_delta_base_types Σ Γ(tSort s)(tSort r))as related.
 {right;exists s,r;split;reflexivity. }
 destruct(untyped_lazy_delta_reference_defined wfΣ hInj hHeads hNorm hComparison translated
  Γ t u(tSort s)(tSort r)(Sort.super s)(Sort.super r)left right sortedL sortedR related)
  as[answer[defined values]].
 exists answer;split;[split;assumption|].
 assert(untyped_reference_conversion declarations universes(trans_local Γ)(trans t)(trans u)↦Some answer)as run.
 {split;assumption. }
 split.
 - intro yes;subst answer.
   pose proof(untyped_reference_checker_sound wfΣ hInj hHeads hNorm hComparison translated Γ t u run)as sound.
   exact(sound(tSort s)(tSort r)left right(inl(inr(s;r;(eq_refl,eq_refl))))).
 - intro chain.
   assert(untyped_related(Σ:=Σ)Γ t u)as joined.
   {right;exists s,r;split;[exact left|];split;assumption. }
   pose proof(reference_accepts_related wfΣ hInj hHeads hNorm hComparison translated
    Γ t u(tSort s)(tSort r)(Sort.super s)(Sort.super r)left right sortedL sortedR related joined)as accepted.
   pose proof(completed_unique _ _ _ run accepted);congruence.
Qed.

Theorem opaque_types_complete_mode enabled Γ t u s r
  (left : typing Σ Γ t (tSort s)) (right : typing Σ Γ u (tSort r)) :
  exists answer, opaque_conversion_mode declarations universes enabled
    (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ t u ∥).
Proof.
 destruct(untyped_types_complete_with wfΣ hInj hHeads hNorm hComparison translated
    (opaque_argument_probe declarations universes) opaque_argument_lazy_sound opaque_argument_ready
    Γ t u s r left right)as[answer[computed correct]].
 destruct(opaque_retained_types_complete Γ t u s r left right)as[original[reference correct_reference]].
 assert(answer=original)as same by(eapply boolean_verdict_unique;[exact correct|exact correct_reference]).
 subst original. exists answer;split;[|exact correct].
 eapply opaque_mode_ready;[exact computed|exact reference| |].
 - exact(source_probe_types_defined _ _ _ translated Γ t u s r left right).
 - intros proposed run. exact(source_probe_reference _ _ _ translated _ _ _ _ run).
Qed.

Theorem opaque_types_complete Γ t u s r
  (left : typing Σ Γ t (tSort s)) (right : typing Σ Γ u (tSort r)) :
  exists answer, opaque_conversion declarations universes
    (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ t u ∥).
Proof. exact(opaque_types_complete_mode(TemplateClosureOptions.closure_execution_enabled tt)Γ t u s r left right). Qed.
End Correctness.
