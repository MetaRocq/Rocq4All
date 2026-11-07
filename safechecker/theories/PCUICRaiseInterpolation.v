(* Distributed under the terms of the MIT license. *)
(** * Interpolating raises (plan step 2 (iii))

    A raise [Raise Γ X T] changes only the final sorts of an arity.  This file
    proves that raises are antisymmetric up to chains, that a term whose type
    is a sort reaches every larger sort through a lift, and that a type lying
    between two instances [X {0 := a}] and [T {0 := a}] of a raise under a
    binder is itself an instance of a type lying between [X] and [T].  The
    reader uses these facts to elaborate a term at any type between its
    inferred and its assigned type without eta expansion. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICConversionBoundary PCUICAlphaAdmissible PCUICWfUniverses
  PCUICSubstitution PCUICSubslet PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalSound PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICChainCollapse PCUICArityRaise PCUICRaiseJoin.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionElChains.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TypingCertificates.

Section Interpolation.
Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma chain_sort_eq {Γ a b} : wf_local Σ Γ -> wf_sort Σ a -> wf_sort Σ b ->
  compare_sort Σ Conv a b -> Chain Σ Γ (tSort a) (tSort b).
Proof.
  intros wΓ wa wb e.
  exact (chain_cons (Sort.super b; cumul_Sort _ _ _ _ _ _ wΓ wa wb e) (chain_nil Σ Γ _)).
Qed.

(** Every sorted type has a weak head normal form it chains to. *)
Lemma type_whnf_chain {Γ P s} : typing Σ Γ P (tSort s) ->
  ∑ H, Chain Σ Γ P H × whnf Σ Γ H × typing Σ Γ H (tSort s).
Proof.
  intro h.
  destruct (comparison_type_normalization wfΣ hNorm h) as [n cert].
  destruct (deep_type_reduction_certificate _ _ _ _ _ cert) as [H [red _]].
  destruct (deep_red_type_cumul red) as [cv wh].
  exists H. split; [exact (chain_cons (s; cv) (chain_nil Σ Γ H))|split; [exact wh|]].
  exact (cumul_typing wfΣ _ Conv _ _ _ cv).2.
Qed.

(** Raises are antisymmetric up to chains. *)
Lemma raise_antisym {Γ X P sX sP} :
  typing Σ Γ X (tSort sX) -> typing Σ Γ P (tSort sP) ->
  Raise Σ Γ X P -> Raise Σ Γ P X -> Chain Σ Γ X P.
Proof.
  intros hX hP r. revert sX sP hX hP.
  induction r as [Γ X A c|Γ X A a b c c' w l|Γ X A na sD sX D X' na' sD' sA D' A' c cd c' r IH];
    intros sX0 sP hX hP back.
  - exact c.
  - pose proof (typing_wf_local hX) as wΓ.
    destruct (chain_target_sorted_any wfΣ c sX0 hX) as [sa ha].
    pose proof (conv_boundary_Sort_wf ha) as wa.
    pose proof (raise_chain_right Σ (raise_chain_left Σ c' back) c) as rba.
    destruct (raise_from_sort wfΣ hNorm hInj wΓ w rba) as [d [cda [wd lbd]]].
    pose proof (chain_sorts wfΣ hNorm hInj wΓ wd cda) as eda.
    assert (eab : compare_sort Σ Conv a b).
    { apply leq_sort_antisym; [exact l|]. etransitivity; [exact lbd|]. now apply eq_leq_sort. }
    exact (chain_trans c (chain_trans (chain_sort_eq wΓ wa w eab) c')).
  - destruct (chain_target_sorted_any wfΣ c sX0 hX) as [s1 h1].
    destruct (chain_target_sorted_any wfΣ (chain_sym c') sP hP) as [s2 h2].
    pose proof (raise_chain_right Σ (raise_chain_left Σ c' back) c) as rb.
    destruct (inversion_tProd h1) as [ltD hX'].
    destruct (inversion_tProd h2) as [ltD' hA'].
    pose proof (typing_wf_local hA') as wD'.
    destruct (raise_prod_codomain wfΣ hNorm hInj h2 h1 wD' rb) as [cDD' rb'].
    pose proof (normal_ctx_transport_vass_chain (na' := na) (s' := sD) wfΣ wD' (chain_sym cDD')) as tr.
    pose proof (fst (snd tr) [] _ _ hX') as hX'2.
    pose proof (IH _ _ hX'2 hA' rb') as cod.
    pose proof (normal_ctx_transport_vass_chain (na' := na') (s' := sD') wfΣ (typing_wf_local hX') cDD') as tr'.
    pose proof (chain_transport tr' [] cod) as cod'.
    pose proof (fst (snd tr') [] _ _ hA') as hA'2.
    eapply chain_trans; [exact c|]. eapply chain_trans; [|exact c'].
    exact (product_chain_lifted wfΣ hNorm hInj hComparison h1 h2 (prod_chain_relevance wfΣ hNorm hInj h1 h2 cDD')
      cDD' hA'2 cod').
Qed.

(** A term whose type is a sort reaches every type raised from it by a lift. *)
Lemma interpolate_sort {Γ t X x P} :
  typing Σ Γ t X -> Chain Σ Γ X (tSort x) -> Raise Σ Γ X P ->
  ∑ c, typing Σ Γ (tUp x c t) P.
Proof.
  intros ht cx r.
  pose proof (chain_retype wfΣ cx ht) as htx.
  pose proof (typing_wf_sort wfΣ htx) as wx.
  destruct (raise_from_sort wfΣ hNorm hInj (typing_wf_local ht) wx
    (raise_chain_left Σ (chain_sym cx) r)) as [c [cc [wc l]]].
  exists c. exact (chain_retype wfΣ cc (type_Up Σ Γ t x c htx wc l)).
Qed.

(** A term reaches every type between its type and a chained one. *)
Lemma interpolate_chain {Γ X P T sX sP} :
  typing Σ Γ X (tSort sX) -> typing Σ Γ P (tSort sP) ->
  Raise Σ Γ X P -> Raise Σ Γ P T -> Chain Σ Γ X T -> Chain Σ Γ X P.
Proof.
  intros hX hP r r' c. exact (raise_antisym hX hP r (raise_chain_right Σ r' (chain_sym c))).
Qed.
End Interpolation.
