(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Lia Arith.Wf_nat.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateLNKernelConversion TemplateLNKernelReadback
  TemplateLNKernelSubstitution TemplateLNReferenceLeaves TemplateConversion TemplateConversionPartial
  TemplateConversionSplitTotality TemplateConversionTwoContexts TemplateConversionEnvironmentModel
  TemplateConversionFoundations
  TemplateConversionDeltaFreeWork TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeFusion.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaCorrectness.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource UntypedConversionSoundness
  OracleWhnfAtoms OracleWhnfStatement.
From Partial Require Import Util Partial PFix.

Module TemplateLNHeadReduction.
Module C := TemplateLNKernelConversion.TemplateLNKernelConversion.
Module H := TemplateLNKernelSubstitution.
Module K := TemplateLNKernelReadback.
Import C ListNotations.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Exposure.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  (locals : K.context).
Local Abbreviation transparent := (fun _ : kername => true).
Local Abbreviation step := (kernel_step declarations universes transparent).
Local Abbreviation ordinary := (H.reduce_head declarations universes transparent locals Relevant).
Local Abbreviation compare := (run_coupled_sorted declarations universes transparent).
Local Abbreviation expose := (expose_coupled declarations universes transparent locals Relevant).
Local Abbreviation contract := (H.contract_singleton_in_head declarations universes compare locals Relevant).

(** Invert just the exposure request. A successfully contracted singleton
    uses the comparison recorded by the LN execution. *)
Lemma exposure_observation input result :
  expose input ↦ result ->
  exists exposed, ordinary input ↦ exposed /\
    (result = exposed \/ exists next, contract exposed ↦ Some next /\ expose next ↦ result).
Proof.
  intros seen.
  unfold expose_coupled in seen.
  apply (proj2 (computational_pfix_graph_iff step (exposure_request locals Relevant input) result)) in seen.
  unfold graph in seen. apply orec_graph_returns in seen.
  change (orec_returns step
    (orec_bind (o_lift (ordinary input)) (fun exposed =>
      match H.prepare_singleton_request declarations universes locals Relevant exposed with
      | None => o_ret exposed
      | Some plan =>
          @o_rec kernel_request kernel_response K.term
            (sorted_comparison_request plan.(H.singleton_locals)
              plan.(H.singleton_left) plan.(H.singleton_right)) (fun answer =>
              match answer with
              | Some true => match plan.(H.singleton_finish) tt with
                | Some next => o_rec (exposure_request locals Relevant next) o_ret
                | None => o_ret exposed end
              | _ => o_ret exposed
              end)
      end)) result) in seen.
  apply orec_returns_bind_inv in seen as [exposed [head tail]].
  exists exposed. split.
  { unfold o_lift in head. depelim head.
    apply orec_returns_ret_inv in head.
    exact (proj2 (hasdef_equiv (ordinary input) exposed h) head). }
  destruct (H.prepare_singleton_request declarations universes locals Relevant exposed)
    as [plan|] eqn:planned in tail.
  2: { left. symmetry. now apply orec_returns_ret_inv in tail. }
  apply orec_returns_call_inv in tail as [answer [answer_graph continued]].
  destruct answer as [[|]|]; try (left; symmetry; now apply orec_returns_ret_inv in continued).
  destruct (plan.(H.singleton_finish) tt) as [next|] eqn:finished in continued.
  2: { left. symmetry. now apply orec_returns_ret_inv in continued. }
  right. exists next. split.
  - apply H.prepare_singleton_request_observes. rewrite planned.
    cbn [H.execute_singleton_request]. eapply hasdef_bind with (w := Some true).
    + unfold run_coupled_sorted.
      exact (proj1 (computational_pfix_graph_iff step _ _) answer_graph).
    + rewrite finished. apply hasdef_ret.
  - apply orec_returns_call_inv in continued as [answer [next_graph returned]].
    apply orec_returns_ret_inv in returned. subst answer.
    unfold expose_coupled.
    exact (proj1 (computational_pfix_graph_iff step _ _) next_graph).
Qed.
End Exposure.

Section Replay.
Import TemplateDeltaFreeTotality TemplateDeltaFreeWork TemplateDeltaFreeFusion.
Import TemplateConversionTwoContextsReaderTotal.
Import TemplateConversionEnvironment.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation transparent := (fun _ : kername => true).
Local Abbreviation backend := (template_completed_backend declarations universes).
Local Abbreviation work Γ := (@head_work declarations universes backend (trans_local Γ)).
Local Abbreviation compare := (run_coupled_sorted declarations universes transparent).
Local Abbreviation quote Γ t := (K.read (length Γ) (trans t)).
Local Abbreviation locals Γ := (K.read_context (trans_local Γ)).
Local Abbreviation expose Γ := (expose_coupled declarations universes transparent (locals Γ) Relevant).

Local Lemma accepted_sorted_guard Γ X Y s :
  Σ ⨾ Γ ⊢ X : tSort s -> Σ ⨾ Γ ⊢ Y : tSort s ->
  compare (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some true ->
  ∥ Chain Σ Γ X Y ∥.
Proof.
  intros hX hY compared.
  refine (run_coupled_sorted_sound wfΣ hInj hHeads hNorm hComparison
    translated transparent (trans_local Γ) (trans X) (trans Y)
    (Some true) _ eq_refl Γ X Y eq_refl eq_refl eq_refl
    (tSort s) (tSort s) hX hY (inl (inr _))).
  - now rewrite trans_local_length.
  - exists s, s. split; reflexivity.
Qed.

Local Lemma accepted_sorted_guard_conversion Γ X Y s :
  Σ ⨾ Γ ⊢ X : tSort s -> Σ ⨾ Γ ⊢ Y : tSort s ->
  compare (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some true ->
  ∥ Σ ⨾ Γ ⊢ X ≡ Y : tSort s ∥.
Proof.
  intros hX hY compared.
  destruct (accepted_sorted_guard Γ X Y s hX hY compared) as [chain].
  constructor. eapply (chain_conversion_at_sort wfΣ hNorm hInj hComparison);
    eauto using PCUICNormalForms.normal_sort_eqb_refl.
Qed.

(** Track the retained reference reduction through the observed LN path.
    An ordinary replay preserves its endpoint. Every successful singleton
    contraction, including one in a receiver, decreases the work. *)
Lemma exposure_preserves_reference Γ A s :
  Σ ⨾ Γ ⊢ A : tSort s -> Sort.is_sprop s = false ->
  forall cost source result residual,
    Σ ⨾ Γ ⊢ source : A ->
    work Γ (trans source) residual cost ->
    expose Γ (quote Γ source) ↦ result ->
    exists remaining, work Γ (K.close (length Γ) result) residual remaining.
Proof.
  intros sorted relevant cost.
  induction cost as [cost IH] using lt_wf_ind.
  intros source result residual typed measured observed.
  destruct (exposure_observation declarations universes (locals Γ) _ _ observed)
    as [raw [ordinary [->|[next [contracted continued]]]]].
  - destruct (H.reduce_head_typed_replays wfΣ translated transparent Γ
      source A raw residual cost typed measured ordinary) as [remaining [replayed _]].
    now exists remaining.
  - destruct (H.reduce_head_typed_result wfΣ hInj hHeads hNorm declarations universes
      transparent Γ source A s raw
      (template_constants_of_translation wfΣ translated)
      (template_completed_environment_view wfΣ declarations translated)
      typed sorted relevant ordinary) as [[exposed [encoding converted]]].
    pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as exposed_typed.
    destruct (H.reduce_head_typed_replays wfΣ translated transparent Γ
      source A raw residual cost typed measured ordinary) as [remaining [replayed bounded]].
    rewrite encoding, K.close_read in replayed.
    rewrite encoding in contracted.
    assert (exposed_relevant : OracleWhnfAtoms.typed_relevant (Σ := Σ) Γ exposed)
      by (exists A, s; exact (exposed_typed, (sorted, relevant))).
    destruct (H.contract_singleton_in_head_reaches wfΣ hInj hNorm declarations universes compare
      Γ exposed next (template_completed_environment_view wfΣ declarations translated)
      accepted_sorted_guard_conversion exposed_relevant contracted) as [read_next reached].
    destruct (reached A exposed_typed) as [[reduct [closed_reduct contraction]]].
    pose proof (snd (conv_typing wfΣ _ _ _ _ contraction)) as reduct_typed.
    destruct (H.contract_singleton_in_head_typed_work_decreases wfΣ hInj hHeads hNorm
      hComparison translated compare Γ exposed next residual remaining
      exposed_relevant accepted_sorted_guard contracted replayed) as [smaller [remaining_work decreased]].
    rewrite <- closed_reduct in read_next, remaining_work.
    rewrite read_next in continued.
    exact (IH smaller ltac:(lia) reduct result residual reduct_typed remaining_work continued).
Qed.

(** These are the only head shapes consumed by application and projection.
    The reference reducer returns them without inspecting their fields. *)
Inductive exposed_type_head : Ast.term -> Prop :=
| exposed_product name A B : exposed_type_head (Ast.tProd name A B)
| exposed_inductive i u args : exposed_type_head (Ast.mkApps (Ast.tInd i u) args).

Local Lemma exposed_type_head_work Γ raw :
  exposed_type_head raw -> exists cost, work Γ raw raw cost.
Proof.
  intros [name A B|i u args].
  - exists 1. apply weighted_head. constructor.
  - destruct args as [|a args].
    + exists 1. apply weighted_head. constructor.
    + exists 3. apply weighted_head.
      cbn [Ast.mkApps TemplatePartial.whnf_step TemplatePartial.call_whnf TemplatePartial.action_bind
        TemplatePartial.lift_option orec_bind].
      refine (@weighted_call template_request template_response _ _
        (request_whnf (trans_local Γ) (Ast.tInd i u)) _ (Some (Ast.tInd i u)) _ 1 1 _ _).
      * change (work Γ (Ast.tInd i u) (Ast.tInd i u) 1).
        apply weighted_head. constructor.
      * constructor.
Qed.

Local Lemma same_exposed_type_head Γ raw residual cost :
  exposed_type_head raw -> work Γ raw residual cost -> raw = residual.
Proof.
  intros exposed replayed.
  destruct (exposed_type_head_work Γ raw exposed) as [immediate stopped].
  pose proof (local_work_functional declarations universes backend _ _ _ _ _
    (head_weighted declarations universes backend _ _ _ _ stopped)
    (head_weighted declarations universes backend _ _ _ _ replayed)) as same.
  now injection same.
Qed.

(** The LN observation and the canonical PCUIC head reduction yield the
    same encoded endpoint. The proof performs no additional checker calls. *)
Theorem ln_only_type_head_reduction guard Γ source s result :
  Σ ⨾ Γ ⊢ source : tSort s ->
  TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.head declarations universes
    (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only guard)
    (locals Γ) Relevant (quote Γ source) ↦ result ->
  exposed_type_head (K.close (length Γ) result) ->
  ∥ {head : term & (result = quote Γ head) *
    (Σ ⨾ Γ ⊢ source ≡ head : tSort s) *
    TypingCertificates.whred Σ Γ source head} ∥.
Proof.
  intros typed observed headed.
  pose proof (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)) as sorted.
  assert (relevant : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
  pose (query := TemplateConversionHeadRanks.TemplateConversionReaderPlan.template_query_of_typing
    wfΣ hNorm Γ source s typed).
  set (head := TemplateConversionHeadRanks.TemplateConversionReaderPlan.query_head query).
  pose (red := TemplateConversionHeadRanks.TemplateConversionReaderPlan.template_query_steps query).
  pose (normal := TemplateConversionHeadRanks.TemplateConversionReaderPlan.template_query_head_normal query).
  pose (task := {| TemplateConversionHeadRanks.TemplateConversionRank.head_task_end := head;
    TemplateConversionHeadRanks.TemplateConversionRank.head_task_red := red;
    TemplateConversionHeadRanks.TemplateConversionRank.head_task_stop := normal |}).
  assert (reference : graph (@template_split_body declarations universes backend)
    (split_local (request_whnf (trans_local Γ) (trans source))) (Some (trans head))).
  { apply (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison
      translated Γ source task (tSort s) typed).
    exists (Sort.super s). split; [exact sorted|].
    destruct s; constructor; constructor. }
  destruct (finite_graph_has_work _ _ _ _ reference) as [cost measured].
  change (expose_cached declarations universes transparent (locals Γ) Relevant (quote Γ source)
    ↦ result) in observed.
  pose proof observed as uncached.
  unfold expose_cached in uncached. apply run_cached_request_spec in uncached.
  destruct (exposure_preserves_reference Γ (tSort s) (Sort.super s) sorted relevant
    cost source result (trans head) typed measured uncached) as [remaining replayed].
  pose proof (same_exposed_type_head Γ _ _ _ headed replayed) as same.
  destruct (expose_cached_relevant_sound wfΣ hInj hHeads hNorm hComparison declarations
    translated transparent Γ source (tSort s) (Sort.super s) result
    typed sorted relevant observed) as [[reported [encoded _]]].
  apply sq. exists head. split; [split|exact red].
  - rewrite encoded, K.close_read in same. now rewrite encoded, same.
  - exact (TemplateConversionHeadRanks.TemplateConversionReaderPlan.template_query_conversion query).
Qed.
End Replay.
End TemplateLNHeadReduction.
