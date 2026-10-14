(* Distributed under the terms of the MIT license. *)
(** Constructor conversion read back as a typed argument comparison.

    Finite families use the generated case observers, including elimination
    restricted to Prop. Nonrecord coinductive families use the coinductive
    component of the existing comparison-injectivity hypothesis. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICCtxInst PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComplete PCUICNormalSound
  PCUICNormalComparisonSteps PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Transparent relevance_of_family.

Section ConstructorComparison.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Lemma construct_arguments_conversion_inverse
    {Γ ind ind' k k' inst inst' args args' md id cd result_ind result_inst params s}
    (result_family : result_ind = ind) (family : ind' = ind) (index : k' = k)
    (declared : declared_constructor Σ (ind, k) md id cd)
    (nonrecord : eta_record id = false) (nonproof : Sort.is_sprop s = false)
    (hl : ∥ typing Σ Γ (tConstruct ind k inst args) (tInd result_ind result_inst params) ∥)
    (hr : ∥ typing Σ Γ (tConstruct ind' k' inst' args') (tInd result_ind result_inst params) ∥)
    (sorted : ∥ typing Σ Γ (tInd result_ind result_inst params) (tSort s) ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv
      (tConstruct ind k inst args) (tConstruct ind' k' inst' args')
      (tInd result_ind result_inst params) ∥) :
    ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args'
      (List.rev (cstr_telescope ind md cd inst)) ∥.
Proof.
  subst result_ind ind' k'.
  destruct wfΣ as [wellformed]. destruct hInj as [injective].
  destruct hNorm as [normalizes]. destruct hComparison as [comparison].
  destruct hl as [hl]. destruct hr as [hr]. destruct sorted as [sorted].
  destruct converted as [converted].
  pose proof (ComputationalSoundness.annotated_ind_node_sort wellformed (proj1 declared) sorted)
    as principal.
  pose proof (PCUICConversionBoundary.compare_sort_relevance
    (sort_of_type_unique wellformed normalizes injective principal sorted)) as same_relevance.
  rewrite relevance_subst_eq in same_relevance.
  assert (relevant : id.(ind_relevance) = Relevant).
  { pose proof (ind_relevance_compat (on_declared_inductive (proj1 declared)).2) as compatible.
    destruct s; cbn in nonproof; try discriminate;
      destruct id.(ind_sort), id.(ind_relevance);
      cbv [relevance_of_family Sort.to_family] in same_relevance, compatible; congruence. }
  assert (pairs : All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args args').
  { destruct (isCoFinite md.(ind_finite)) eqn:finite.
    - refine (coinductive_constructor_arguments Σ
        (comparison_coinductive_constructor_injectivity comparison)
        Γ ind k k inst inst' args args' md id cd _ declared finite nonrecord _ converted).2.
      exists s. split; [exact sorted|].
      destruct s; cbn in nonproof |- *; congruence.
    - pose proof (declared_finite_relevant_constructor_observer_ready wellformed
        declared relevant finite) as ready.
      destruct (constructor_observer_ready_spec md id ready) as [_ [_ [allowed|prop]]].
      + exact (parameterized_constructor_arguments_convert_with_lets wellformed injective
          (comparison_neutral_injectivity comparison) declared relevant finite nonrecord allowed converted).
      + exact (prop_constructor_arguments_convert_with_lets wellformed injective
          (comparison_neutral_injectivity comparison) declared relevant prop finite nonrecord
          (declared_prop_constructor_elimination wellformed declared prop) converted). }
  apply sq. eapply cumul_ctx_inst_of_conv_pairs; [exact wellformed| |].
  - exact (ComputationalSoundness.constructor_telescope_typing wellformed declared hl).
  - eapply All2_impl; [exact pairs|].
    intros a b [T ab] B typed. exact (conversion_retype wellformed ab typed).
Qed.
End ConstructorComparison.
