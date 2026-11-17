(* Distributed under the terms of the MIT license. *)
(** * Two stuck matches on a block with a variance: what the weak clause gives

    The agreement of two convertible stuck matches ([dna_case]) relates the
    parameters of a block with [ind_cov = Some v] only by [ind_args_chain],
    and the instances only by the variance (TO_REVIEW notes 198.1 and 201).
    The lemmas below read what the comparison view needs from the
    conversion of the two scrutinees and the typing of both matches:
    the chain of the two nodes, by unicity of typing, and, when the block
    has no [ind_var] variance, the old walk of the parameters and the
    equality of the instances. *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize PCUICPosition PCUICReflect PCUICEquality
  PCUICCtxInst PCUICContextSubst PCUICGlobalEnv PCUICConversionBoundary
  PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICConversionChain PCUICClosedTyp
  PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICOnFreeVars PCUICAlphaAdmissible.
From MetaRocq.PCUIC Require PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr
  PCUICContextConversionTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICDeepNormal PCUICNormalCertificate PCUICNormalSound PCUICNormalSoundVariance
  PCUICNormalInjectivity PCUICNormalValueInjectivity PCUICComputationalNormalSound PCUICComputationalNormalComparison
  PCUICDeepNormalDeterminism PCUICNormalComplete PCUICComputationalNormalCertification
  PCUICNormalComparisonEquivalence.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence PCUICConstructorComparison PCUICRecursiveEtaOrder.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder.
From MetaRocq.SafeChecker Require PCUICSafeConversionElChains.
From MetaRocq.PCUIC Require PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal PCUICErasedMovable PCUICErasedRaise PCUICQuotReductRetyping.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From Stdlib Require Import Init.Wf Arith.Wf_nat Logic.Eqdep_dec.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module EC := PCUICSafeConversionElChains.

Section CaseCovNodes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥).

(** The two nodes of two convertible scrutinees are chain related. *)
Lemma case_nodes_chain_of_scrutinees {Γ c c' X Y}
    (hc' : ∥ typing Σ Γ c' Y ∥)
    (converted : ∥ convSpec0 typing Σ Γ c c' X ∥) :
  ∥ Chain Σ Γ X Y ∥.
Proof.
  destruct wfΣ as [w], hc' as [hc'], converted as [converted]. apply sq.
  destruct (conv_typing w _ _ _ _ converted) as [_ hL].
  exact (typing_unique w _ _ _ _ hL hc').
Qed.

(** A chain of the two nodes retypes the right scrutinee at the left node. *)
Lemma case_right_scrutinee_of_chain {Γ c' X Y}
    (chain : ∥ Chain Σ Γ X Y ∥) (hc' : ∥ typing Σ Γ c' Y ∥) :
  ∥ typing Σ Γ c' X ∥.
Proof.
  destruct wfΣ as [w], chain as [chain], hc' as [hc']. apply sq.
  exact (chain_retype w (chain_sym chain) hc').
Qed.

(** On a block without [ind_var] variance, chain related nodes have equal
    instances and convertible arguments: the comparison of the old clause. *)
Lemma case_nodes_chain_novar {Γ i u u' args args' md id s s'}
    (declared : declared_inductive Σ i md id)
    (novar : ind_var i md id = None)
    (hL : ∥ typing Σ Γ (tInd i u args) (tSort s) ∥)
    (hR : ∥ typing Σ Γ (tInd i u' args') (tSort s') ∥)
    (chain : ∥ Chain Σ Γ (tInd i u args) (tInd i u' args') ∥) :
  ∥ cmp_universe_instance (eq_universe Σ) u u' ×
    conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ t v A) Γ args args'
      (List.rev (ind_telescope md id u)) ∥.
Proof.
  destruct wfΣ as [w], hInj as [inj], hNorm as [norm], hL as [hL], hR as [hR], chain as [chain].
  apply sq.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.chain_ind_agree w norm inj hL hR chain)
    as [(md0 & id0 & hd0 & cu1 & cu2 & eu & cc)|(md0 & id0 & v & hd0 & hv & rest)].
  - destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := w) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := w) hd0)) as [e0 e1]. subst md0 id0.
    split; assumption.
  - destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := w) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := w) hd0)) as [e0 e1]. subst md0 id0.
    congruence.
Qed.

(** On a block with an [ind_var] variance, chain related nodes have
    instances related by the variance. *)
Lemma case_nodes_chain_var {Γ i u u' args args' md id v s s'}
    (declared : declared_inductive Σ i md id)
    (var : ind_var i md id = Some v)
    (hL : ∥ typing Σ Γ (tInd i u args) (tSort s) ∥)
    (hR : ∥ typing Σ Γ (tInd i u' args') (tSort s') ∥)
    (chain : ∥ Chain Σ Γ (tInd i u args) (tInd i u' args') ∥) :
  ∥ cmp_universe_instance_variance (eq_universe Σ) v u u' ∥.
Proof.
  destruct wfΣ as [w], hInj as [inj], hNorm as [norm], hL as [hL], hR as [hR], chain as [chain].
  apply sq.
  exact (EC.ind_nodes_goal w norm inj declared var hL hR chain).1.
Qed.

End CaseCovNodes.
