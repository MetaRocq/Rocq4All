(* Distributed under the terms of the MIT license. *)
(** Chains of products from chains of their domains or codomains. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

(** * Chains of products from chains of their parts

    A chain between two domains, or between two codomains, gives a chain
    between the products: a conversion step is the congruence [conv_Prod], a
    lift of the domain is [conv_up_dom], a lift of the codomain is
    [conv_up_Prod] taken at the sort of the lifted product.  The stored
    sorts are compared by unicity of sorts, hence the two assumptions. *)

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section ProductChains.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Lemma vass_s_sorted {Γ} {na : aname} {A s} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> Σ ⨾ Γ ⊢ A : tSort s.
Proof. intros (_ & s0 & hA & b). destruct b as [[e r]]. cbn in e. subst s0. exact hA. Qed.

Lemma vass_s_rel {Γ} {na : aname} {A s} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> relevance_of_sort s = na.(binder_relevance).
Proof. intros (_ & s0 & hA & b). destruct b as [[e r]]. cbn in e, r. subst s0. exact r. Qed.

Lemma vass_s_intro {Γ} {na : aname} {A s} :
  Σ ⨾ Γ ⊢ A : tSort s -> relevance_of_sort s = na.(binder_relevance) ->
  lift_typing typing Σ Γ (j_vass_s na A s).
Proof.
  intros h r. split; [exact tt|]. exists s. split; [exact h|].
  constructor. split; cbn; [reflexivity|exact r].
Qed.

Lemma vass_s_wf {Γ} {na : aname} {A s} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> wf_local Σ (Γ ,, vass na s A).
Proof.
  intro h. apply All_local_env_snoc; [exact (typing_wf_local (vass_s_sorted h))|exact h].
Qed.

Lemma vass_s_resort {Γ} {na : aname} {A s s'} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> Σ ⨾ Γ ⊢ A : tSort s' ->
  lift_typing typing Σ Γ (j_vass_s na A s').
Proof.
  intros h h'. apply (vass_s_intro h').
  rw -(vass_s_rel h).
  exact (eq_sym (compare_sort_relevance
    (sort_of_type_compare wfΣ hNorm hInj (vass_s_sorted h) h'))).
Qed.

(** ** The codomain *)

Lemma cod_resort {Γ} {na : aname} {sA A B sB sB'} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
  Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB' ->
  cstep Σ Γ (tProd na sA sB A B) (tProd na sA sB' A B).
Proof.
  intros hA hB hB'. eexists.
  refine (conv_Prod typing Σ Γ na na A A B B sA sA sB sB' _ _ _ _ _ hA _ _).
  - reflexivity.
  - reflexivity.
  - exact (typing_wf_sort wfΣ (vass_s_sorted hA)).
  - exact (sort_of_type_compare wfΣ hNorm hInj hB hB').
  - exact (typing_wf_sort wfΣ hB').
  - exact (conv_Refl typing Σ Γ _ _ (vass_s_sorted hA)).
  - exact (conv_Refl typing Σ _ _ _ hB).
Qed.

Lemma cod_raise_same {Γ} {na : aname} {sA A B s0 s1} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort s0 ->
  wf_sort Σ s1 -> leq_sort (global_ext_constraints Σ) s0 s1 ->
  Sort.is_propositional s0 = Sort.is_propositional s1 ->
  Chain Σ Γ (tProd na sA s0 A B) (tProd na sA s1 A (tUp s0 s1 B)).
Proof.
  intros hA hB w l k.
  assert (kS : Sort.is_propositional s1
             = Sort.is_propositional (Sort.sort_of_product sA s1))
    by (destruct sA, s1; reflexivity).
  set (S' := Sort.sort_of_product sA s1).
  pose proof (type_Up _ _ _ _ _ hB w l) as hB1.
  pose proof (type_Prod Σ Γ na _ _ _ _ hA hB) as hP0.
  pose proof (type_Prod Σ Γ na _ _ _ _ hA hB1) as hP1.
  pose proof (typing_wf_sort wfΣ hP1) as wS.
  pose proof (typing_wf_sort wfΣ (vass_s_sorted hA)) as wA.
  assert (l0 : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA s0) S').
  { apply leq_sort_product_mon; [reflexivity|exact l]. }
  assert (l1 : leq_sort (global_ext_constraints Σ) s1 S') by apply leq_sort_product.
  refine (chain_raise hP0 wS l0 _).
  refine (chain_cons (existT _ _ (conv_up_Prod typing Σ Γ na A B sA s0 S' hA hB wS l0 (eq_trans k kS))) _).
  assert (c2 : convSpec0 typing Σ Γ (tProd na sA S' A (tUp s0 S' B))
            (tProd na sA S' A (tUp s1 S' (tUp s0 s1 B))) (tSort (Sort.sort_of_product sA S'))).
  { refine (conv_Prod typing Σ Γ na na A A _ _ sA sA S' S' _ _ wA _ wS hA _ _);
      try reflexivity.
    - exact (conv_Refl typing Σ Γ _ _ (vass_s_sorted hA)).
    - exact (conv_Sym _ _ _ _ _ _ (conv_up_up typing Σ _ B s0 s1 S' hB w wS l l1)). }
  refine (chain_cons (existT _ _ c2) _).
  refine (chain_cons (existT _ _ (conv_Sym _ _ _ _ _ _
    (conv_up_Prod typing Σ Γ na A (tUp s0 s1 B) sA s1 S' hA hB1 wS _ kS))) _);
    [reflexivity|].
  refine (chain_lower hP1 wS _ (chain_nil _ _ _)). reflexivity.
Qed.

(** The lift of a proposition under a binder, out of [Prop]: the outward
    rule [conv_prod_up_out] (TO_REVIEW, Prop <= Type section). *)
Lemma sop_prop sA sB :
  Sort.is_propositional sB = true -> Sort.sort_of_product sA sB = sB.
Proof. destruct sB, sA; cbn; try discriminate; reflexivity. Qed.

Lemma cod_raise_out {Γ} {na : aname} {sA A Q sB s''} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ⨾ Γ ,, vass na sA A ⊢ Q : tSort sB ->
  Sort.is_propositional sB = true ->
  wf_sort Σ s'' -> Sort.is_propositional s'' = false ->
  leq_sort (global_ext_constraints Σ) sB s'' ->
  Chain Σ Γ (tProd na sA sB A Q) (tProd na sA s'' A (tUp sB s'' Q)).
Proof.
  intros hA hQ hp w np l.
  pose proof (typing_wf_sort wfΣ (vass_s_sorted hA)) as wA.
  assert (wS : wf_sort Σ (Sort.sort_of_product sA s'')) by (apply wf_sort_product; assumption).
  assert (lS : leq_sort (global_ext_constraints Σ) sB (Sort.sort_of_product sA s''))
    by (etransitivity; [exact l|apply leq_sort_product]).
  pose proof (type_Prod Σ Γ na _ _ _ _ hA hQ) as hP0.
  rewrite (sop_prop sA sB hp) in hP0.
  refine (chain_raise hP0 wS lS _).
  refine (chain_cons (existT _ _ (conv_Sym _ _ _ _ _ _
    (conv_prod_up_out typing Σ Γ na A Q sA sB s'' hA hQ hp w np l))) (chain_nil _ _ _)).
Qed.

Lemma cod_raise {Γ} {na : aname} {sA A B s0 s1} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort s0 ->
  wf_sort Σ s1 -> leq_sort (global_ext_constraints Σ) s0 s1 ->
  Chain Σ Γ (tProd na sA s0 A B) (tProd na sA s1 A (tUp s0 s1 B)).
Proof.
  intros hA hB w l.
  destruct (Sort.is_propositional s1) eqn:k1.
  - assert (k0 : is_true (Sort.is_propositional s0))
      by (eapply leq_prop_is_propositonal; [exact l|exact k1]).
    unfold is_true in k0.
    refine (cod_raise_same hA hB w l _). rewrite k0 k1. reflexivity.
  - destruct (Sort.is_propositional s0) eqn:k0.
    + exact (cod_raise_out hA hB k0 w k1 l).
    + refine (cod_raise_same hA hB w l _). rewrite k0 k1. reflexivity.
Qed.

Lemma super_not_propositional (k : sort) :
  Sort.is_propositional (Sort.super k) = false.
Proof. destruct k; reflexivity. Qed.

(** *** Types convertible after a common lift

    A chain between two codomains may cross from a [Type] to [Prop] and
    back (TO_REVIEW, Prop below Type), and a product over a proposition is
    not related by a chain to a product over a [Type].  So the chain of
    codomains is not transported step by step: it is first collapsed to one
    conversion of the two ends under lifts to a common sort [M].  Raises and
    lowers compose with these lifts by [conv_up_up], whatever the kinds. *)
Definition lconv (Γ : context) (b : sort) (B X : term) : Type :=
  ∑ x M, Σ ⨾ Γ ⊢ X : tSort x × wf_sort Σ M ×
    leq_sort (global_ext_constraints Σ) b M ×
    leq_sort (global_ext_constraints Σ) x M ×
    convSpec0 typing Σ Γ (tUp b M B) (tUp x M X) (tSort M).

Lemma ctrans {Γ X Y Z A} :
  convSpec0 typing Σ Γ X Y A -> convSpec0 typing Σ Γ Y Z A ->
  convSpec0 typing Σ Γ X Z A.
Proof.
  intros h1 h2. refine (conv_Trans typing Σ Γ _ _ _ _ _ h1 h2).
  exact (typing_closed_context (conv_typing wfΣ Γ _ _ _ h1).1).
Qed.

Lemma lconv_refl {Γ b B} : Σ ⨾ Γ ⊢ B : tSort b -> lconv Γ b B B.
Proof.
  intro hB. pose proof (typing_wf_sort wfΣ hB) as wb.
  exists b, b. repeat split; try assumption; try reflexivity.
  refine (conv_Refl typing Σ Γ _ _ (type_Up _ _ _ _ _ hB wb _)). reflexivity.
Qed.

Lemma lconv_chain {Γ X Z} (ch : Chain Σ Γ X Z) :
  forall b B, Σ ⨾ Γ ⊢ B : tSort b -> lconv Γ b B X -> lconv Γ b B Z.
Proof.
  induction ch as [X|X Y Z [r st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH];
    intros b B hB (x & M & hX & wM & lb & lx & c).
  - exists x, M. repeat split; assumption.
  - apply (IH b B hB).
    destruct (conv_typing wfΣ _ _ _ _ st) as [hXr hYr].
    pose proof (sort_of_type_compare wfΣ hNorm hInj hX hXr) as e.
    pose proof (typing_wf_sort wfΣ hX) as wx.
    pose proof (typing_wf_sort wfΣ hXr) as wr.
    assert (lr : leq_sort (global_ext_constraints Σ) r M).
    { etransitivity; [|exact lx]. apply eq_leq_sort. symmetry. exact e. }
    exists r, M. repeat split; try assumption.
    refine (ctrans c (ctrans _ _)).
    + exact (conv_Up typing Σ Γ X X x M r M wx wM wr wM e ltac:(reflexivity) lx lr
        (conv_Refl typing Σ Γ _ _ hX)).
    + exact (conv_Up typing Σ Γ X Y r M r M wr wM wr wM ltac:(reflexivity)
        ltac:(reflexivity) lr lr st).
  - apply (IH b B hB).
    pose proof (sort_of_type_compare wfΣ hNorm hInj hX h) as e.
    pose proof (typing_wf_sort wfΣ hX) as wx.
    pose proof (typing_wf_sort wfΣ h) as ws.
    assert (ls : leq_sort (global_ext_constraints Σ) s M).
    { etransitivity; [|exact lx]. apply eq_leq_sort. symmetry. exact e. }
    destruct (leq_sort_sup_of_common _ s M s' ls l) as [lM ls'].
    pose proof (wf_sort_sup wM w) as wM'.
    set (M' := Sort.sup M s') in *.
    assert (lxM' : leq_sort (global_ext_constraints Σ) x M')
      by (etransitivity; eassumption).
    assert (lsM' : leq_sort (global_ext_constraints Σ) s M')
      by (etransitivity; eassumption).
    exists s', M'. repeat split; try assumption.
    + exact (type_Up _ _ _ _ _ h w l).
    + etransitivity; eassumption.
    + refine (ctrans (conv_Sym _ _ _ _ _ _
        (conv_up_up typing Σ Γ B b M M' hB wM wM' lb lM)) _).
      refine (ctrans (conv_Up typing Σ Γ _ _ M M' M M' wM wM' wM wM'
        ltac:(reflexivity) ltac:(reflexivity) lM lM c) _).
      refine (ctrans (conv_up_up typing Σ Γ X x M M' hX wM wM' lx lM) _).
      refine (ctrans (conv_Up typing Σ Γ X X x M' s M' wx wM' ws wM' e
        ltac:(reflexivity) lxM' lsM' (conv_Refl typing Σ Γ _ _ hX)) _).
      exact (conv_Sym _ _ _ _ _ _
        (conv_up_up typing Σ Γ X s s' M' h w wM' l ls')).
  - apply (IH b B hB).
    pose proof (type_Up _ _ _ _ _ h w l) as hU.
    pose proof (sort_of_type_compare wfΣ hNorm hInj hX hU) as e.
    pose proof (typing_wf_sort wfΣ hX) as wx.
    assert (ls'M : leq_sort (global_ext_constraints Σ) s' M).
    { etransitivity; [|exact lx]. apply eq_leq_sort. symmetry. exact e. }
    exists s, M. repeat split; try assumption.
    + etransitivity; eassumption.
    + refine (ctrans c (ctrans _ _)).
      * exact (conv_Up typing Σ Γ _ _ x M s' M wx wM w wM e ltac:(reflexivity)
          lx ls'M (conv_Refl typing Σ Γ _ _ hX)).
      * exact (conv_up_up typing Σ Γ X s s' M h w wM l ls'M).
Qed.

Lemma prod_cod_chain_of {Γ} {na : aname} {sA A B B'} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Chain Σ (Γ ,, vass na sA A) B B' ->
  forall sB sB',
  Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
  Σ ⨾ Γ ,, vass na sA A ⊢ B' : tSort sB' ->
  Chain Σ Γ (tProd na sA sB A B) (tProd na sA sB' A B').
Proof.
  intros hA ch.
  pose proof (typing_wf_sort wfΣ (vass_s_sorted hA)) as wA.
  induction ch as [B|B X B' [r st] ch IH|B s0 s1 B' h w l ch IH|B s0 s1 B' h w l ch IH];
    intros sB sB' hB hB'.
  - exact (chain_cons (cod_resort hA hB hB') (chain_nil _ _ _)).
  - destruct (conv_typing wfΣ _ _ _ _ st) as [hBr hXr].
    refine (chain_cons (cod_resort hA hB hBr) _).
    refine (chain_cons (existT _ _ (conv_Prod typing Σ Γ na na A A B X sA sA r r
      _ _ wA _ (typing_wf_sort wfΣ hBr) hA
      (conv_Refl typing Σ Γ _ _ (vass_s_sorted hA)) st)) (IH _ _ hXr hB')); reflexivity.
  - refine (chain_cons (cod_resort hA hB h) _).
    exact (chain_trans (cod_raise hA h w l) (IH _ _ (type_Up _ _ _ _ _ h w l) hB')).
  - refine (chain_cons (cod_resort hA hB (type_Up _ _ _ _ _ h w l)) _).
    exact (chain_trans (chain_sym (cod_raise hA h w l)) (IH _ _ h hB')).
Qed.

(** ** The domain, under a codomain that is a sort *)

Lemma dom_resort {Γ} {na : aname} {sA sA' A k} :
  wf_sort Σ k ->
  lift_typing typing Σ Γ (j_vass_s na A sA) -> Σ ⨾ Γ ⊢ A : tSort sA' ->
  cstep Σ Γ (tProd na sA (Sort.super k) A (tSort k)) (tProd na sA' (Sort.super k) A (tSort k)).
Proof.
  intros wk hA hA'. eexists.
  refine (conv_Prod typing Σ Γ na na A A _ _ sA sA' _ _ _ _ _ _ _ hA _ _).
  - reflexivity.
  - exact (sort_of_type_compare wfΣ hNorm hInj (vass_s_sorted hA) hA').
  - exact (typing_wf_sort wfΣ hA').
  - reflexivity.
  - now apply wf_sort_super.
  - exact (conv_Refl typing Σ Γ _ _ (vass_s_sorted hA)).
  - exact (conv_Refl typing Σ _ _ _ (type_Sort Σ _ k (vass_s_wf hA) wk)).
Qed.

Lemma prod_dom_chain_of {Γ} {na : aname} {k A A'} :
  wf_sort Σ k ->
  Chain Σ Γ A A' ->
  forall sA sA',
  lift_typing typing Σ Γ (j_vass_s na A sA) -> Σ ⨾ Γ ⊢ A' : tSort sA' ->
  Chain Σ Γ (tProd na sA (Sort.super k) A (tSort k)) (tProd na sA' (Sort.super k) A' (tSort k)).
Proof.
  intros wk ch.
  assert (wsk : wf_sort Σ (Sort.super k)) by now apply wf_sort_super.
  induction ch as [A|A X A' [r st] ch IH|A s0 s1 A' h w l ch IH|A s0 s1 A' h w l ch IH];
    intros sA sA' hA hA'.
  - exact (chain_cons (dom_resort wk hA hA') (chain_nil _ _ _)).
  - destruct (conv_typing wfΣ _ _ _ _ st) as [hAr hXr].
    pose proof (vass_s_resort hA hAr) as hjr.
    refine (chain_cons (dom_resort wk hA hAr) _).
    refine (chain_cons (existT _ _ (conv_Prod typing Σ Γ na na A X _ _ r r _ _
      _ _ (typing_wf_sort wfΣ hAr) _ wsk hjr st
      (conv_Refl typing Σ _ _ _ (type_Sort Σ _ k (vass_s_wf hjr) wk)))) _); try reflexivity.
    refine (IH _ _ (vass_s_intro hXr _) hA').
    exact (vass_s_rel hjr).
  - pose proof (vass_s_resort hA h) as hj0.
    pose proof (lift_typing_vass_up hj0 w l) as hj1.
    pose proof (type_Sort Σ _ k (vass_s_wf hj0) wk) as hB0.
    pose proof (type_Sort Σ _ k (vass_s_wf hj1) wk) as hB1.
    pose proof (type_Prod Σ Γ na _ _ _ _ hj0 hB0) as hP0.
    pose proof (typing_wf_sort wfΣ (type_Prod Σ Γ na _ _ _ _ hj1 hB1)) as wP1.
    refine (chain_cons (dom_resort wk hA h) _).
    refine (chain_raise hP0 wP1 (sort_of_product_mono_dom _ _ _ _ l) _).
    refine (chain_cons (existT _ _ (conv_Sym _ _ _ _ _ _
      (conv_up_dom typing Σ Γ na A (tSort k) s0 s1 (Sort.super k) hj0 hB0 hB1 w wP1 l))) _).
    exact (IH _ _ hj1 hA').
  - pose proof (type_Up _ _ _ _ _ h w l) as hU.
    pose proof (vass_s_resort hA hU) as hj1.
    assert (hj0 : lift_typing typing Σ Γ (j_vass_s na A s0)).
    { apply (vass_s_intro h). rw -(vass_s_rel hj1). exact (leq_relevance_eq l). }
    pose proof (type_Sort Σ _ k (vass_s_wf hj0) wk) as hB0.
    pose proof (type_Sort Σ _ k (vass_s_wf hj1) wk) as hB1.
    pose proof (type_Prod Σ Γ na _ _ _ _ hj0 hB0) as hP0.
    pose proof (typing_wf_sort wfΣ (type_Prod Σ Γ na _ _ _ _ hj1 hB1)) as wP1.
    refine (chain_cons (dom_resort wk hA hU) _).
    refine (chain_cons (existT _ _
      (conv_up_dom typing Σ Γ na A (tSort k) s0 s1 (Sort.super k) hj0 hB0 hB1 w wP1 l)) _).
    refine (chain_lower hP0 wP1 (sort_of_product_mono_dom _ _ _ _ l) _).
    exact (IH _ _ hj0 hA').
Qed.

End ProductChains.
End AbstractPositivity.
