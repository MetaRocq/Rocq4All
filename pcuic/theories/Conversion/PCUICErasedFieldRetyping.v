(* Distributed under the terms of the MIT license. *)
(** Fields and indices of the constructors of a movable block, read through
    the lifts of the declared types (TO_REVIEW notes 154.4 and 156). *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalForms PCUICNormalFormEquality
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable
  PCUICProductChains PCUICIndCommutation PCUICIndMovable PCUICErasedRaise PCUICErasedArgsChain PCUICErasedEntryChain PCUICTowerNormal PCUICFieldRetyping.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICErasedMovableTest PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedBeta PCUICUnivSubst PCUICLiftSubst.
From Stdlib Require Import Lia.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section ErasedFieldRetyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Local Notation conv Γ t u A := (convSpec0 typing Σ Γ t u A).

(** A variable or a node of an inductive type: what the type of an index or
    of the argument of an arity field is, up to lifts, in a context where
    the parameters are variables. *)
Definition atom (X : term) : bool :=
  match X with tRel _ | tInd _ _ _ => true | _ => false end.

(** A sort or a product is not related by a chain to a variable or to a
    node of an inductive type. *)
Lemma chain_former_atom_absurd {Γ W X s0} :
  (match W with tSort _ | tProd _ _ _ _ _ => True | _ => False end) ->
  typing Σ Γ W (tSort s0) -> atom X = true -> whnf Σ Γ X -> Chain Σ Γ W X -> False.
Proof.
  intros hW h hX wX ch.
  assert (wW : whnf Σ Γ W).
  { destruct W; try contradiction; [apply dn_whnf_sort|apply dn_whnf_prod]. }
  pose proof (chain_lagree wfΣ hNorm hInj h wW wX ch) as la.
  depelim la.
  - discriminate hX.
  - destruct T; try contradiction; [|discriminate].
    destruct U; try discriminate hX; cbn [lift_core] in c.
    all: pose proof (hInj _ _ _ _ _ _ wW wX (conv_typing wfΣ _ _ _ _ c).1
           (conv_typing wfΣ _ _ _ _ c).2 c) as ag.
    all: depelim ag.
    all: try solve [exfalso; eapply deep_whne_not_sort; eassumption].
    all: depelim l.
  - destruct T; try contradiction; discriminate.
Qed.

(** A term whose erasure the closed clause accepts, at a type related to a
    variable or to a node of an inductive type, carries no lift: it is its
    own erasure (TO_REVIEW note 154.4). *)
Lemma no_lift_at_atom {Γ t T X k} :
  typing Σ Γ t T -> Chain Σ Γ T X -> atom X = true -> whnf Σ Γ X ->
  Er.first_order k (ea t) = true -> ea t = t.
Proof.
  intros h ch hX wX hfo.
  destruct t; try solve [cbn in hfo |- *; first [discriminate hfo | reflexivity]].
  all: try solve [cbn in hfo |- *; destruct args; [reflexivity|discriminate hfo]].
  - exfalso. destruct (inversion_tUp h) as [hA [ws hle]].
    assert (h' : typing Σ Γ (tUp s s' t) (tSort s')) by (constructor; assumption).
    pose proof (typing_unique wfΣ _ _ _ _ h' h) as ch0.
    refine (chain_former_atom_absurd (W := tSort s') I _ hX wX (chain_trans ch0 ch)).
    constructor; [exact (typing_wf_local h)|exact ws].
  - exfalso.
    destruct (PCUICAlphaAdmissible.inversion_tUpA h)
      as (na & sA & sB & A & B & s1 & sT & sU & e & hg & hT & hc & hws & hle & hU).
    subst t1.
    pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT hc (PCUICTyping.typing_tUpA_relevant h) hws hle hU) as h2.
    pose proof (typing_unique wfΣ _ _ _ _ h2 h) as ch0. cbn [PCUICAst.arity_up] in ch0, hU.
    exact (chain_former_atom_absurd (W := tProd _ _ _ _ _) I hU hX wX (chain_trans ch0 ch)).
Qed.

End ErasedFieldRetyping.
End AbstractPositivity.
