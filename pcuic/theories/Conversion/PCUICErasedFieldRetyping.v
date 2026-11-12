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

(** The head of an arity field under its arity lifts. *)
Fixpoint upA_core (f : term) : term :=
  match f with tUpA _ _ g => upA_core g | _ => f end.

(** An application of a head under arity lifts, when it is a type, is related
    by a chain to the application of the core of the head: each lift leaves
    the application by [conv_upA_beta] and is then lowered (TO_REVIEW note
    156.4). *)
Lemma app_upA_chain f : forall Γ σ k u na a b A B x S,
  typing Σ Γ (tApp na a b A B (subst σ k f@[u]) x) (tSort S) ->
  ∑ na' a' b' A' B' S',
    typing Σ Γ (tApp na' a' b' A' B' (subst σ k (upA_core f)@[u]) x) (tSort S') ×
    Chain Σ Γ (tApp na a b A B (subst σ k f@[u]) x)
      (tApp na' a' b' A' B' (subst σ k (upA_core f)@[u]) x).
Proof.
  induction f; intros Γ σ k0 w na0 a0 b0 A0 B0 x S0 h.
  all: try solve [exists na0, a0, b0, A0, B0, S0; split; [exact h|apply chain_nil]].
  cbn in h |- *. fold (upA_core f2).
  destruct (inversion_App_parts h) as [hjA [hB [hf hx]]].
  destruct (PCUICAlphaAdmissible.inversion_tUpA hf)
    as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & e & hg & hT & hc & hws & hle & hU).
  rewrite e in h, hf, hg, hT, hU |- *.
  pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT hc (PCUICTyping.typing_tUpA_relevant hf) hws hle hU) as h2.
  pose proof (typing_unique wfΣ _ _ _ _ h2 hf) as ch0. cbn [PCUICAst.arity_up] in ch0, hU.
  destruct (chain_product_collapse wfΣ hNorm hInj hU ch0) as [chA chB].
  pose proof (chain_retype wfΣ (chain_sym chA) hx) as hx1.
  pose proof (type_App _ _ _ _ _ _ _ _ _ hjA hB hf hx) as happ.
  pose proof (typing_unique wfΣ _ _ _ _ happ h) as chS.
  pose proof (chB x hx1) as chBx.
  destruct (PCUICAlphaAdmissible.inversion_tProd hT) as [hjA1 hB1].
  destruct B1; cbn in hc; try discriminate hc.
  - injection hc as hc. subst s1. cbn in chBx.
    pose proof (type_App _ _ _ _ _ _ _ _ _ hjA1 hB1 hg hx1) as happ1. cbn in happ1.
    pose proof (type_Up _ _ _ _ _ happ1 hws hle) as hup.
    pose proof (chain_retype wfΣ chBx hup) as hup'.
    pose proof (conv_upA_beta typing Σ Γ na0 a0 b0 A0 B0 na1 sA1 sB1 A1 (tSort u) u _ _ x
      hjA hB hx eq_refl hf hup') as c.
    cbn [up_at subst1 subst] in c.
    pose proof (conversion_retype wfΣ c h) as c'.
    destruct (IHf2 Γ σ k0 w _ _ _ _ _ x _ happ1) as (nb & ab & bb & Ab & Bb & Sb & hty & chg).
    exists nb, ab, bb, Ab, Bb, Sb. split; [exact hty|].
    exact (chain_trans (chain_of_conv c') (chain_lower happ1 hws hle chg)).
  - exfalso.
    destruct (annotated_typing_boundary happ) as [sx hsx].
    destruct (chain_target_sorted wfΣ (chain_sym chBx) _ hsx) as [sp hsp].
    cbn in hsp, chBx.
    exact (chain_prod_sort_absurd wfΣ hNorm hInj hsp (chain_trans chBx chS)).
Qed.

End ErasedFieldRetyping.
End AbstractPositivity.
