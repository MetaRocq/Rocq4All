(** Sort-class agreement, derived from normalization and [Property1].
    It sits below [PCUICComputationalNormalSound] so that the certificate
    soundness proofs can take it as a hypothesis that the roots discharge. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICConversionChain
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICWfUniverses
  PCUICClosedTyp PCUICIrrelevantFields PCUICOnFreeVars PCUICLiftSubst
  PCUICSigmaCalculus PCUICAlphaAdmissible PCUICCtxInst PCUICEquality
  PCUICContextSubst PCUICConversionBoundary PCUICAnnotatedSmash PCUICSubstitution.
From MetaRocq.PCUIC Require PCUICAnnotatedProjection.

From MetaRocq.PCUIC.Typing Require PCUICWeakeningEnvTyp.

From MetaRocq.PCUIC Require PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalSyntax.
From Stdlib Require Import ssreflect ssrbool.

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalRenaming PCUICNormalCertificateRename.

Import TypingCertificates.


Set Default Goal Selector "!".
Local Open Scope type_scope.

Section SortClassAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma scl_step_not_value_former Γ t u :
  whred1 Σ Γ t u -> value_former t = false.
Proof.
  intro h. depelim h; try reflexivity; apply value_former_mkApps_fix.
Qed.

Definition scl_whne_value (j : normalization_judgment) : Type :=
  match j with
  | nj_whne _ t => value_former t = false
  | _ => unit
  end.

Lemma scl_normal_derivation_whne_value j (h : certified_derivation Σ j) :
  scl_whne_value j.
Proof.
  induction h; cbn [scl_whne_value] in *; try exact tt; try reflexivity.
  all: try apply value_former_mkApps_fix.
Qed.

Lemma scl_whne_not_value_former Γ t :
  whne Σ Γ t -> value_former t = false.
Proof. intro h. exact (scl_normal_derivation_whne_value _ h). Qed.

Lemma scl_red_from_sort {Γ s X} :
  whred Σ Γ (tSort s) X -> X = tSort s.
Proof.
  intro h. depelim h; [reflexivity|].
  exfalso. pose proof (scl_step_not_value_former _ _ _ h1) as hs. discriminate hs.
Qed.
(** * Sort-class agreement

    A certified weak-head reduction of a typed term converts at the term's
    head type, hence at every type of the term. *)
Definition head_reduct Γ X X' : Type :=
  whred Σ Γ X X' * whnf Σ Γ X' *
  (forall B, typing Σ Γ X B -> cumulSpec0 typing Σ Γ Conv X X' B).

Lemma type_head_reduct {Γ A s} (hA : typing Σ Γ A (tSort s)) :
  ∑ A', head_reduct Γ A A'.
Proof.
  assert (hS : typing Σ Γ (tSort s) (tSort (Sort.super s))).
  { apply type_Sort; [exact (typing_wf_local hA)|exact (typing_wf_sort _ hA)]. }
  destruct (deep_type_normalization_in hA hS) as [nA [n hd]].
  destruct s; depelim hd.
  all: match goal with
       | H : certified_derivation Σ (nj_red_type _ (tSort _) _ _) |- _ =>
           depelim H
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_red _ (tSort _) _) |- _ =>
           pose proof (scl_red_from_sort H) as ->
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_red_term _ _ _ _ _) |- _ => depelim H
       end.
  all: eexists; split; [split; eassumption|].
  all: intros B hB; eapply conv_retarget_head; eassumption.
Qed.

(** The invariant carried backwards along a chain: every head reduct is a
    sort of the given class. *)
Definition reducts_in_class Γ (c : Sort.family) X : Type :=
  forall X', head_reduct Γ X X' -> ∑ sx, (X' = tSort sx) * (Sort.to_family sx = c).

Lemma reducts_in_class_sort Γ s : reducts_in_class Γ (Sort.to_family s) (tSort s).
Proof.
  intros X' [[hr _] _]. exists s. split; [exact (scl_red_from_sort hr)|reflexivity].
Qed.

Lemma reducts_in_class_back {Γ c X Y} :
  cstep Σ Γ X Y -> reducts_in_class Γ c Y -> reducts_in_class Γ c X.
Proof.
  intros [q hc] hY X' [[hr hw] hcv].
  destruct (cumul_typing wfΣ Γ Cumul _ _ _ hc) as [hX hYq].
  destruct (type_head_reduct hYq) as [Y' hY'].
  destruct (hY Y' hY') as [sy [-> e]].
  pose proof (cX := hcv _ hX).
  pose proof (cY := snd hY' _ hYq).
  pose proof (hcl := typing_closed_context hX).
  assert (c' : cumulSpec0 typing Σ Γ Cumul X' (tSort sy) (tSort q)).
  { eapply cumul_Trans; [exact hcl| |].
    - apply cumul_of_conv. apply cumul_Sym. exact cX.
    - eapply cumul_Trans; [exact hcl|exact hc|]. apply cumul_of_conv. exact cY. }
  destruct (cumul_typing wfΣ Γ Cumul _ _ _ c') as [hX' hS].
  pose proof (hInj Γ Cumul X' (tSort sy) q q q hw (dn_whnf_sort Σ Γ sy) hX' hS c') as ag.
  depelim ag.
  - exists s. split; [reflexivity|]. rewrite <- e. exact (leq_sort_family c0).
  - exfalso. pose proof (scl_whne_not_value_former _ _ w0) as hv. discriminate hv.
Qed.

Lemma reducts_in_class_chain {Γ X s} :
  Chain Σ Γ X (tSort s) -> reducts_in_class Γ (Sort.to_family s) X.
Proof.
  intro ch. remember (tSort s) as Z eqn:eZ.
  induction ch as [X|X Y Z st ch IH]; subst.
  - apply reducts_in_class_sort.
  - exact (reducts_in_class_back st (IH eq_refl)).
Qed.

(** Two sortings of one type have the same sort class. *)
Theorem sort_class_agreement : SortClassAgreement Σ.
Proof.
  intros Γ T s s' h h'.
  destruct (typing_head_typing h) as [H [[hH hTH] ch]].
  destruct (typing_head_chain h') as [H' [hH' ch']].
  rewrite (head_type_unique wfΣ hH' hH) in ch'.
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) hTH) as [r hHr].
  destruct (type_head_reduct hHr) as [H0 hH0].
  destruct (reducts_in_class_chain ch H0 hH0) as [x [-> e]].
  destruct (reducts_in_class_chain ch' _ hH0) as [x' [ex e']].
  noconf ex. congruence.
Qed.

(** * Types above a weak-head normal type

    Two types of one term both lie above the term's head type.  Reducing the
    head type and the upper type to weak-head normal form, [Property1]
    relates their constructors.  Sorts and inductives are rigid, so a type of
    a term typed at a sort or at an inductive converts to a sort, resp. to
    that inductive.  This reads a comparison at an arbitrary type of its
    left endpoint at the rigid type, without narrowing. *)

(** Two comparisons at sorts that share their middle type compose at a
    common upper sort. *)
Lemma cumul_trans_at_sorts {Γ pb X Y Z a b} :
  cumulSpec0 typing Σ Γ pb X Y (tSort a) -> cumulSpec0 typing Σ Γ pb Y Z (tSort b) ->
  ∑ S, cumulSpec0 typing Σ Γ pb X Z (tSort S).
Proof.
  intros c c'.
  destruct (cumul_typing wfΣ _ _ _ _ _ c) as [hX hY].
  destruct (cumul_typing wfΣ _ _ _ _ _ c') as [hY' _].
  destruct (sort_family_join (typing_wf_sort wfΣ hY) (typing_wf_sort wfΣ hY')
    (sort_class_agreement _ _ _ _ hY hY')) as [S [wS [l l']]].
  exists S. eapply cumul_Trans; [exact (typing_closed_context hX)| |].
  - exact (cumul_sort_up wfΣ wS l c).
  - exact (cumul_sort_up wfΣ wS l' c').
Qed.

Lemma types_whnf_agreement {Γ t A T} :
  typing Σ Γ t A -> typing Σ Γ t T -> whnf Σ Γ A ->
  ∑ H0 T0, deep_type_ctor_agree Σ Γ Cumul H0 A × deep_type_ctor_agree Σ Γ Cumul H0 T0 ×
    ∑ S, cumulSpec0 typing Σ Γ Conv T T0 (tSort S).
Proof.
  intros hA hT wA.
  destruct (typing_head_typing hA) as [H [[hH hTH] chA]].
  destruct (typing_head_chain hT) as [H' [hH' chT]].
  rewrite (head_type_unique wfΣ hH' hH) in chT.
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) hTH) as [r hHr].
  destruct (chain_collapse wfΣ sort_class_agreement chA hHr) as [S1 [_ cA]].
  destruct (chain_collapse wfΣ sort_class_agreement chT hHr) as [S2 [_ cT]].
  destruct (type_head_reduct hHr) as [H0 [[_ wH0] cH0]].
  pose proof (cumul_typing wfΣ _ _ _ _ _ cT).2 as hTS2.
  destruct (type_head_reduct hTS2) as [T0 [[_ wT0] cT0]].
  pose proof (cumul_of_conv (cumul_Sym typing Σ Γ Conv _ _ _ (cH0 _ hHr))) as cH0r.
  destruct (cumul_trans_at_sorts cH0r cA) as [S3 c3].
  destruct (cumul_trans_at_sorts cT (cumul_of_conv (cT0 _ hTS2))) as [S4 c4].
  destruct (cumul_trans_at_sorts cH0r c4) as [S5 c5].
  destruct (cumul_typing wfΣ _ _ _ _ _ c3) as [h3 h3'].
  destruct (cumul_typing wfΣ _ _ _ _ _ c5) as [h5 h5'].
  exists H0, T0.
  exact (hInj _ _ _ _ _ _ _ wH0 wA h3 h3' c3,
    (hInj _ _ _ _ _ _ _ wH0 wT0 h5 h5' c5, (S2; cT0 _ hTS2))).
Qed.

Lemma agree_ind_left_conv {Γ pb X Y i u args} :
  wf_local Σ Γ -> deep_type_ctor_agree Σ Γ pb X Y -> X = tInd i u args ->
  ∑ u' args' S, (Y = tInd i u' args') × cumulSpec0 typing Σ Γ Conv X Y (tSort S).
Proof.
  intros wfΓ ag e. destruct ag; try discriminate e.
  - injection e as -> -> ->. do 3 eexists. split; [reflexivity|].
    eapply cumul_Ind; eassumption.
  - exfalso. subst. pose proof (scl_whne_not_value_former _ _ w) as hv. discriminate hv.
Qed.

Lemma agree_ind_right_conv {Γ pb X Y i u args} :
  wf_local Σ Γ -> deep_type_ctor_agree Σ Γ pb X Y -> Y = tInd i u args ->
  ∑ u' args' S, (X = tInd i u' args') × cumulSpec0 typing Σ Γ Conv X Y (tSort S).
Proof.
  intros wfΓ ag e. destruct ag; try discriminate e.
  - injection e as -> -> ->. do 3 eexists. split; [reflexivity|].
    eapply cumul_Ind; eassumption.
  - exfalso. subst. pose proof (scl_whne_not_value_former _ _ w0) as hv. discriminate hv.
Qed.

Lemma agree_sort_left {Γ pb X Y s} :
  deep_type_ctor_agree Σ Γ pb X Y -> X = tSort s ->
  ∑ s', (Y = tSort s') × compare_sort Σ pb s s'.
Proof.
  intros ag e. destruct ag; try discriminate e.
  - injection e as ->. eexists. split; [reflexivity|eassumption].
  - exfalso. subst. pose proof (scl_whne_not_value_former _ _ w) as hv. discriminate hv.
Qed.

Lemma agree_sort_right {Γ pb X Y s} :
  deep_type_ctor_agree Σ Γ pb X Y -> Y = tSort s ->
  ∑ s', (X = tSort s') × compare_sort Σ pb s' s.
Proof.
  intros ag e. destruct ag; try discriminate e.
  - injection e as ->. eexists. split; [reflexivity|eassumption].
  - exfalso. subst. pose proof (scl_whne_not_value_former _ _ w0) as hv. discriminate hv.
Qed.

(** Every type of a term typed at an inductive converts to that inductive. *)
Theorem type_conv_ind {Γ t T i u args} :
  typing Σ Γ t (tInd i u args) -> typing Σ Γ t T ->
  ∑ S, cumulSpec0 typing Σ Γ Conv T (tInd i u args) (tSort S).
Proof.
  intros hI hT. pose proof (typing_wf_local hI) as wfΓ.
  destruct (types_whnf_agreement hI hT (dn_whnf_ind Σ Γ i u args))
    as [H0 [T0 [aI [aT [S cT]]]]].
  destruct (agree_ind_right_conv wfΓ aI eq_refl) as [u0 [a0 [S1 [-> c1]]]].
  destruct (agree_ind_left_conv wfΓ aT eq_refl) as [u1 [a1 [S2 [-> c2]]]].
  destruct (cumul_trans_at_sorts cT (cumul_Sym typing Σ Γ Conv _ _ _ c2)) as [S3 c3].
  exact (cumul_trans_at_sorts c3 c1).
Qed.

(** Every type of a term typed at a sort converts to a sort. *)
Theorem type_conv_sort {Γ t T s} :
  typing Σ Γ t (tSort s) -> typing Σ Γ t T ->
  ∑ s' S, cumulSpec0 typing Σ Γ Conv T (tSort s') (tSort S).
Proof.
  intros hs hT.
  destruct (types_whnf_agreement hs hT (dn_whnf_sort Σ Γ s))
    as [H0 [T0 [aS [aT [S cT]]]]].
  destruct (agree_sort_right aS eq_refl) as [a [-> _]].
  destruct (agree_sort_left aT eq_refl) as [b [-> _]].
  exists b, S. exact cT.
Qed.

Lemma conv_read_at_conv_type {Γ pb t u T T' S} :
  cumulSpec0 typing Σ Γ pb t u T -> cumulSpec0 typing Σ Γ Conv T T' (tSort S) ->
  cumulSpec0 typing Σ Γ pb t u T'.
Proof.
  intros c e. eapply cumul_Cumul; [exact c|exact (cumul_typing wfΣ _ _ _ _ _ e).2|].
  exact (cumul_of_conv e).
Qed.

(** A comparison at any type of a term typed at an inductive reads at that
    inductive. *)
Corollary conv_read_at_ind {Γ pb t u T i v ps} :
  cumulSpec0 typing Σ Γ pb t u T -> typing Σ Γ t (tInd i v ps) ->
  cumulSpec0 typing Σ Γ pb t u (tInd i v ps).
Proof.
  intros c h. destruct (type_conv_ind h (cumul_typing wfΣ _ _ _ _ _ c).1) as [S e].
  exact (conv_read_at_conv_type c e).
Qed.

(** A comparison at any type of a term typed at a sort reads at a sort. *)
Corollary conv_read_at_sort {Γ pb t u T s} :
  cumulSpec0 typing Σ Γ pb t u T -> typing Σ Γ t (tSort s) ->
  ∑ s', cumulSpec0 typing Σ Γ pb t u (tSort s').
Proof.
  intros c h. destruct (type_conv_sort h (cumul_typing wfΣ _ _ _ _ _ c).1) as [s' [S e]].
  exists s'. exact (conv_read_at_conv_type c e).
Qed.

(** A sort is never typed at a sort of the [SProp] class: its head type is
    its successor, and the class is read along the chain from there. *)
Lemma sort_typed_not_sprop {Γ s S} :
  typing Σ Γ (tSort s) (tSort S) -> Sort.is_sprop S = false.
Proof.
  intro h.
  destruct (typing_head_typing h) as [H [[hH hTH] ch]].
  depelim hH.
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) hTH) as [r hHr].
  destruct (type_head_reduct hHr) as [H0 hH0].
  destruct (reducts_in_class_chain ch H0 hH0) as [x [-> e]].
  destruct hH0 as [[hr _] _]. pose proof (scl_red_from_sort hr) as ex. noconf ex.
  destruct s, S; cbn in e |- *; congruence.
Qed.

(** A comparison at any type of a term typed at a positive type reads at a
    positive type: the type itself for an inductive or a neutral, and some
    sort for a sort. *)
Corollary conv_read_at_positive {Γ pb t u T A} :
  cumulSpec0 typing Σ Γ pb t u T -> typing Σ Γ t A ->
  declarative_positive_type Σ Γ A ->
  ∑ P, declarative_positive_type Σ Γ P × cumulSpec0 typing Σ Γ pb t u P.
Proof.
  intros c hA positive.
  destruct positive as [s|i v ps md id declared noeta relevant|A s ne sorted relevant].
  - destruct (conv_read_at_sort c hA) as [s' c']. exists (tSort s').
    split; [constructor|exact c'].
  - exists (tInd i v ps). split; [econstructor; eassumption|].
    exact (conv_read_at_ind c hA).
  - exists A. split; [econstructor; eassumption|].
    pose proof (cumul_typing wfΣ _ _ _ _ _ c).1 as hT.
    destruct (types_whnf_agreement hA hT (dn_whnf_ne Σ Γ _ ne))
      as (H0 & T0 & a1 & a2 & S & cT).
    depelim a1; try solve [exfalso; match goal with
      | h : whne _ _ ?x |- _ => pose proof (scl_whne_not_value_former _ _ h) as hv;
          cbn in hv; discriminate hv end].
    depelim a2; try solve [exfalso; match goal with
      | h : whne _ _ ?x |- _ => pose proof (scl_whne_not_value_former _ _ h) as hv;
          cbn in hv; discriminate hv end].
    match goal with
    | |- cumulSpec0 typing Σ Γ pb t u ?P =>
      match goal with
      | cT : cumulSpec0 typing Σ Γ Conv T ?Y _, h2 : sconv Σ Γ ?X ?Y _,
        h1 : sconv Σ Γ ?X P _ |- _ =>
        destruct h1 as (_ & _ & c1); destruct h2 as (_ & _ & c2);
        destruct (cumul_trans_at_sorts cT (cumul_Sym typing Σ Γ Conv _ _ _ c2)) as [S1 c3];
        destruct (cumul_trans_at_sorts c3 c1) as [S2 c4];
        exact (conv_read_at_conv_type c c4)
      end
    end.
Qed.

End SortClassAgreement.
