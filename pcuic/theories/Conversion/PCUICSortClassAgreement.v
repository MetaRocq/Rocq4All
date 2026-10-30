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

End SortClassAgreement.
