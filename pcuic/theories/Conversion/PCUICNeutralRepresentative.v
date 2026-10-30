(* Distributed under the terms of the MIT license. *)
(** * What a neutral certificate promises: a representative
    Under cumulative typing an application node may record a codomain
    strictly larger than its head's inferred one.  A neutral certificate
    records the HEAD's annotations and stands at the type they build, which
    the node itself need not have.  What it promises instead is a
    REPRESENTATIVE: a term [t'] at the certified type, convertible to [t] at
    every type of [t].  [t'] rebuilds every application node at its head's
    inferred annotations ([t' = t] when nothing was widened).  The step from a
    node to its rebuilt version is [cumul_App] on the head plus
    [app_codomain_upcast] on the codomain, retyped by [conv_retarget_head];
    no product comparison is inverted. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality
  PCUICCumulativitySpec PCUICGlobalEnv PCUICLiftSubst PCUICWfUniverses
  PCUICClosedTyp PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICContextConversionTyp PCUICAlphaAdmissible
  PCUICAppCodomainUpcast PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Representative.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma wf_sort_of_lift_typing {Γ} {na : aname} {A s} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> wf_sort Σ s.
Proof using All. intro hj. exact (typing_wf_sort wfΣ (unlift_TypUniv hj)). Qed.

(** One application node and its rebuilt version: the node [tApp_B f a] and
    [tApp_B' f' a] at the head's annotations, where [f'] represents [f]. *)
Lemma app_node_representative {Γ na sA sB A B na' sA' sB' A' B' f f' a T0} :
  eq_binder_annot na' na ->
  compare_sort Σ Conv sA' sA ->
  compare_sort Σ Cumul sB' sB ->
  cumulSpec0 typing Σ Γ Conv A' A (tSort sA') ->
  Σ ;;; Γ ,, vass na sA A |- B' : tSort sB' ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Cumul B' B (tSort sB) ->
  Σ ;;; Γ |- tProd na' sA' sB' A' B' : T0 ->
  Σ ;;; Γ |- f' : tProd na' sA' sB' A' B' ->
  (forall U, Σ ;;; Γ |- f : U -> cumulSpec0 typing Σ Γ Conv f f' U) ->
  forall U, Σ ;;; Γ |- tApp na sA sB A B f a : U ->
  cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a) U.
Proof using All.
  intros ena csA csB cA hB' cB hP' hf' Hf U hT.
  destruct (inversion_tApp (wfΣ := wfΣ) hT) as (hj & hB & hf & ha).
  destruct (inversion_tProd (wfΣ := wfΣ) hP') as (hj' & hB'').
  pose proof (wsA := wf_sort_of_lift_typing hj).
  pose proof (wsA' := wf_sort_of_lift_typing hj').
  pose proof (wsB' := typing_wf_sort wfΣ hB').
  pose proof (wsB := typing_wf_sort wfΣ hB).
  pose proof (hcl := typing_closed_context ha).
  pose proof (cff := Hf _ hf).
  (* the head's product below the node's product at the head's codomain *)
  assert (hPi0 : Σ ;;; Γ |- tProd na sA sB' A B' : tSort (Sort.sort_of_product sA sB'))
    by (eapply type_Prod; eassumption).
  assert (hPi : Σ ;;; Γ |- tProd na sA sB' A B' : tSort (Sort.sort_of_product sA' sB')).
  { eapply typing_sort_move; [| |exact (compare_sort_product' (compare_sort_sym' csA)
        (compare_sort_refl _ _ _))|exact (typing_wf_local ha)|exact hPi0];
      apply wf_sort_product; assumption. }
  assert (cPi : cumulSpec0 typing Σ Γ Cumul (tProd na' sA' sB' A' B') (tProd na sA sB' A B')
                 (tSort (Sort.sort_of_product sA' sB'))).
  { eapply cumul_Prod; [exact ena|exact csA|exact wsA|apply compare_sort_refl|exact wsB'
      |exact hj'|exact hB''|exact cA|exact (cumul_Refl typing Σ _ Cumul _ _ hB'')]. }
  pose proof (hf'2 := type_Cumul _ _ _ _ _ _ hf' hPi cPi).
  (* congruence on the head, at the node's annotations *)
  assert (c1 : cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
                 (B {0 := a})).
  { eapply cumul_App; [reflexivity|apply compare_sort_refl|exact wsA|apply compare_sort_refl
      |exact wsB|exact hj|exact (cumul_Refl typing Σ _ Conv _ _ (unlift_TypUniv hj))
      |exact (cumul_Refl typing Σ _ Conv _ _ hB)|exact cff
      |exact (cumul_Refl typing Σ _ Conv _ _ ha)]. }
  (* the codomain lowered to the head's *)
  pose proof (c2 := app_codomain_upcast (wfΣ := wfΣ) hj hB hB' csB cB hf'2 ha).
  (* the domain annotation moved to the head's *)
  assert (c3 : cumulSpec0 typing Σ Γ Conv (tApp na sA sB' A B' f' a)
                 (tApp na' sA' sB' A' B' f' a) (B' {0 := a})).
  { eapply cumul_App; [symmetry; exact ena|exact (compare_sort_Conv_sym csA)|exact wsA'
      |apply compare_sort_refl|exact wsB'|exact hj|
      |exact (cumul_Refl typing Σ _ Conv _ _ hB')
      |exact (cumul_Refl typing Σ _ Conv _ _ hf'2)
      |exact (cumul_Refl typing Σ _ Conv _ _ ha)].
    apply cumul_Sym.
    eapply cumul_sort_move; [exact wsA'|exact wsA|exact csA|exact (typing_wf_local ha)|exact cA]. }
  assert (c3' : cumulSpec0 typing Σ Γ Conv (tApp na sA sB' A B' f' a)
                 (tApp na' sA' sB' A' B' f' a) (B {0 := a})).
  { eapply conv_retarget_head; [constructor| |exact c3].
    exact (snd (cumul_typing wfΣ _ _ _ _ _ c2)). }
  eapply conv_retarget_head; [constructor|exact hT|].
  eapply cumul_Trans; [exact hcl|exact c1|].
  eapply cumul_Trans; [exact hcl|exact c2|exact c3'].
Qed.

(** What a neutral certificate promises, and what a spine certificate promises
    given a representative of its head.  A spine is indexed by its
    representative prefix [h], so it is fed a head [ho] whose conversion to
    [h] is known at every type of [ho]. *)
Definition neutral_representative (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t _ A _ =>
      ∑ t', (Σ ;;; Γ |- t' : A)
        × (forall U, Σ ;;; Γ |- t : U -> cumulSpec0 typing Σ Γ Conv t t' U)
  | nj_spine Γ h T args _ T' =>
      Σ ;;; Γ |- h : T ->
      forall ho, (forall U, Σ ;;; Γ |- ho : U -> cumulSpec0 typing Σ Γ Conv ho h U) ->
      ∑ t', (Σ ;;; Γ |- t' : T')
        × (forall U, Σ ;;; Γ |- mkApps ho args : U ->
             cumulSpec0 typing Σ Γ Conv (mkApps ho args) t' U)
  | _ => unit
  end.

Lemma representative_refl {Γ t A} :
  Σ ;;; Γ |- t : A ->
  ∑ t', (Σ ;;; Γ |- t' : A)
    × (forall U, Σ ;;; Γ |- t : U -> cumulSpec0 typing Σ Γ Conv t t' U).
Proof using Type.
  intro h. exists t. split; [exact h|].
  intros U hU. exact (cumul_Refl typing Σ _ Conv _ _ hU).
Qed.

(** A reduction certificate converts its source to its reduct at EVERY type of
    the source: the certificate states the conversion at the source's head
    type, and [conv_retarget_head] carries it. *)
Lemma red_type_conv_at {Γ A A' s} :
  certified_derivation Σ (nj_red_type Γ A A' s) ->
  (Σ ;;; Γ |- A : tSort s) ×
  (forall U, Σ ;;; Γ |- A : U -> cumulSpec0 typing Σ Γ Conv A A' U).
Proof using All.
  intro h. inversion h; subst. split; [assumption|].
  intros U hU. eapply conv_retarget_head; eassumption.
Qed.

Lemma red_term_conv_at {Γ t t' A s} :
  certified_derivation Σ (nj_red_term Γ t t' A s) ->
  (Σ ;;; Γ |- A : tSort s) × (Σ ;;; Γ |- t : A) ×
  (forall U, Σ ;;; Γ |- t : U -> cumulSpec0 typing Σ Γ Conv t t' U).
Proof using All.
  intro h. inversion h; subst. split; [assumption|split; [assumption|]].
  intros U hU. eapply conv_retarget_head; eassumption.
Qed.

Lemma red_type_conv {Γ A A' s} :
  certified_derivation Σ (nj_red_type Γ A A' s) ->
  (Σ ;;; Γ |- A : tSort s) × cumulSpec0 typing Σ Γ Conv A A' (tSort s).
Proof using All.
  intro h. destruct (red_type_conv_at h) as [hA c]. exact (hA, c _ hA).
Qed.

Lemma red_term_conv {Γ t t' A s} :
  certified_derivation Σ (nj_red_term Γ t t' A s) ->
  (Σ ;;; Γ |- A : tSort s) × (Σ ;;; Γ |- t : A) ×
  cumulSpec0 typing Σ Γ Conv t t' A.
Proof using All.
  intro h. destruct (red_term_conv_at h) as [hA [ht c]]. exact (hA, (ht, c _ ht)).
Qed.

Lemma neutral_derivation_representative j (h : certified_derivation Σ j) :
  neutral_representative j.
Proof using All.
  induction h; cbn [neutral_representative] in *; try exact tt.
  - (* rel *)
    apply representative_refl.
    eapply type_Rel; [exact (typing_wf_local t)|eassumption].
  - (* const *) now apply representative_refl.
  - (* app *)
    match goal with IH : ∑ _, _ |- _ => destruct IH as (f' & hf' & Hf) end.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) hf') as (sP & hP).
    destruct (inversion_tProd (wfΣ := wfΣ) hP) as (hj' & hB'').
    match goal with H : certified_derivation Σ (nj_normal _ a _ A' _ _) |- _ =>
      pose proof (ha' := normal_derivation_typing Σ (wfΣ := wfΣ) _ H) end.
    exists (tApp na' sA' sB' A' B' f' a). split.
    + eapply type_App; eassumption.
    + eapply app_node_representative; eassumption.
  - (* proj *) now apply representative_refl.
  - (* case *) now apply representative_refl.
  - (* irrelevant case *) apply representative_refl. exact (ic_case_typing d).
  - (* empty case *) now apply representative_refl.
  - (* fix *)
    assert (hfix : Σ ;;; Γ |- tFix mfix idx : decl.(dtype)).
    { eapply type_Fix; try eassumption. exact (typing_wf_local t). }
    match goal with IH : _ -> forall ho, _ |- _ => apply IH; [exact hfix|] end.
    intros U hU. exact (cumul_Refl typing Σ _ Conv _ _ hU).
  - (* red *)
    match goal with IH : ∑ _, _ |- _ => destruct IH as (t' & ht' & Ht) end.
    match goal with H : certified_derivation Σ (nj_red_type _ _ _ _) |- _ =>
      destruct (red_type_conv H) as (_ & cA) end.
    exists t'. split; [|exact Ht].
    eapply type_Cumul; [exact ht'|exact t0|exact (cumul_of_conv cA)].
  - (* spine nil *)
    intros hh ho Ho. exists h. split; [exact hh|exact Ho].
  - (* spine cons *)
    intros _ ho Ho.
    match goal with H : certified_derivation Σ (nj_red_type _ _ _ _) |- _ =>
      destruct (red_type_conv H) as (_ & cT) end.
    pose proof (hP := snd (cumul_typing wfΣ _ _ _ _ _ cT)).
    pose proof (hh' := type_Cumul _ _ _ _ _ _ t hP (cumul_of_conv cT)).
    destruct (inversion_tProd (wfΣ := wfΣ) hP) as (hj' & hB'').
    match goal with H : certified_derivation Σ (nj_normal _ _ _ A' _ _) |- _ =>
      pose proof (ha' := normal_derivation_typing Σ (wfΣ := wfΣ) _ H) end.
    match goal with IH : _ -> forall ho, _ |- _ => apply IH end.
    + eapply type_App; eassumption.
    + intros U hU. eapply app_node_representative; eassumption.
Qed.

End Representative.
