(* Distributed under the terms of the MIT license. *)
(** * Certification of computational normalization

    Source typing supplies the typing evidence required by each certified
    constructor. Certification preserves the computational term and type
    forms. It uses well-formedness and [Property1]. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
 PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary
 PCUICConversionChain PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection
 PCUICAnnotatedSpine PCUICWfUniverses PCUICClosedTyp PCUICCtxInst
 PCUICSubslet PCUICSubstitution PCUICContextSubst PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate
 PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound PCUICNormalInjectivity
  PCUICQuotReductRetyping
 PCUICComputationalNormalSound PCUICComputationalNormalComparison
 PCUICComputationalReductionTyping PCUICUnivSubstitutionConv PCUICNeutralRepresentative.
From Stdlib Require Import ssreflect ssrbool.
(** Certification preserves both the term form and its recorded type form.
    Source typing and sorting are external premises of the computational
    relation. This contract does not assert normalization existence. *)
Definition ComputationalNormalCertification
    {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type :=
  forall Γ t A n nA s,
    typing Σ Γ t A ->
    typing Σ Γ A (tSort s) ->
    PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ t n A nA s) ->
    TypingCertificates.deep_normal Σ Γ t n A nA s.

Module ComputationalCertification.
Module C := TypingCertificates.
Import ComputationalSoundness ComputationalComparison.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Certification.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hHeads : DeclarativeNeutralInjectivity Σ) (hSorts : SortClassAgreement Σ)
  (hNarrow : ConversionNarrowing Σ).
Let hQuot : QuotReductRetyping Σ := quot_reduct_retyping wfΣ hInj hHeads hSorts.

(** Telescope entries retain their declared sorts, including local
    definitions, whose bodies may be substituted into later entries. *)
Inductive certification_args_typing (Γ : context) : list term -> context -> Type :=
| cargs_nil : certification_args_typing Γ [] []
| cargs_ass na s A a args Δ :
  typing Σ Γ A (tSort s) -> typing Σ Γ a A ->
  certification_args_typing Γ args (subst_telescope [a] 0 Δ) ->
  certification_args_typing Γ (a :: args) (vass na s A :: Δ)
| cargs_def na s b A args Δ :
  typing Σ Γ A (tSort s) -> typing Σ Γ b A ->
  certification_args_typing Γ args (subst_telescope [b] 0 Δ) ->
  certification_args_typing Γ args (vdef na s b A :: Δ).
Derive Signature for certification_args_typing.

Lemma certification_args_typing_aux (tel : context) :
  forall Γ Δ ss args,
  wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ->
  subslet Σ Γ ss Δ ->
  ctx_inst (typing Σ) Γ args (subst_telescope ss 0 tel) ->
  certification_args_typing Γ args (subst_telescope ss 0 tel).
Proof.
  induction tel as [|[na [b|] T sd] tel ih]; intros Γ Δ ss args hw hsub hc.
  - cbn in hc |- *. depelim hc. constructor.
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vdef na sd b T))
      by exact (All_local_env_app_inv hw).1.
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    pose proof (substitution (Δ := []) hsub (unlift_TermTyp hj)) as hbs. cbn in hbs.
    pose proof (substitution (Δ := []) hsub (unlift_TypUniv hj)) as hTs. cbn in hTs.
    assert (hsub' : subslet Σ Γ (subst0 ss b :: ss) (Δ ,, vdef na sd b T)).
    { constructor; eassumption. }
    rw -(subst_app_telescope [subst0 ss b] ss 0 tel) in hc.
    pose proof (ih Γ (Δ ,, vdef na sd b T) (subst0 ss b :: ss) args hw hsub' hc) as ihres.
    rw subst_telescope_cons. cbn. constructor; [exact hTs|exact hbs|].
    rw -(subst_app_telescope [subst0 ss b] ss 0 tel). exact ihres.
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vass na sd T))
      by exact (All_local_env_app_inv hw).1.
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    pose proof (substitution (Δ := []) hsub (unlift_TypUniv hj)) as hTs. cbn in hTs.
    assert (hsub' : subslet Σ Γ (i :: ss) (Δ ,, vass na sd T)).
    { constructor; eassumption. }
    rw -(subst_app_telescope [i] ss 0 tel) in hc.
    pose proof (ih Γ (Δ ,, vass na sd T) (i :: ss) inst hw hsub' hc) as ihres.
    rw subst_telescope_cons. cbn. constructor; [exact hTs|eassumption|].
    rw -(subst_app_telescope [i] ss 0 tel). exact ihres.
Qed.

Lemma certification_args_typing_of_ctx_inst {Γ Ξ args} :
  wf_local Σ (Γ ,,, Ξ) -> ctx_inst (typing Σ) Γ args (List.rev Ξ) ->
  certification_args_typing Γ args (List.rev Ξ).
Proof.
  intros hw hc.
  pose proof (certification_args_typing_aux (List.rev Ξ) Γ [] [] args) as h.
  rw subst_telescope_empty List.rev_involutive in h. cbn in h.
  apply h; [exact hw| |exact hc]. constructor.
Qed.

(** The induction also certifies types, neutrals, and auxiliary walks.
    A neutral reconstructs its inferred type from any source typing. A spine
    keeps typing of the full application so its arguments can be recovered. *)
(** A neutral's computed type need not type the neutral itself: an
    application node is typed at its stored codomain, which may be strictly
    above the head's.  What the certification carries is a representative
    typed at the computed type, principal there, and convertible to the
    neutral at every type of the latter. *)
Definition cert_representative Γ t A : Type :=
  ∑ t', typing Σ Γ t' A × comp_principal (Σ := Σ) Γ t' A
    × (forall U, typing Σ Γ t U -> cumulSpec0 typing Σ Γ Conv t t' U).

(** A head sort is below every sort the term is typed at. *)
Lemma cert_head_sort_leqb {Γ t a s0} :
  head_type Σ Γ t (tSort a) -> typing Σ Γ t (tSort s0) ->
  normal_sort_leqb Σ a s0 = true.
Proof.
  intros hh ht.
  destruct (ComputationalSoundness.typing_principal ht) as [H [hh' [htH ch]]].
  pose proof (head_type_unique wfΣ hh' hh) as e. subst H.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) htH) as [r hr].
  destruct (chain_collapse wfΣ hSorts ch hr) as [S [_ c]].
  apply normal_sort_leqb_spec.
  exact (property1_sort hInj Γ Cumul a s0 r S S (C.dn_whnf_sort _ _ _)
    (C.dn_whnf_sort _ _ _) hr (cumul_typing wfΣ _ _ _ _ _ c).2 c).
Qed.

(** Sorts related by [normal_sort_leqb] are both [SProp] or both not. *)
Lemma cert_leqb_sprop {a b} :
  normal_sort_leqb Σ a b = true -> Sort.is_sprop a = Sort.is_sprop b.
Proof. destruct a, b; cbn; intro e; try discriminate e; reflexivity. Qed.

Ltac cert_sprop lb :=
  match type of lb with normal_sort_leqb _ ?a _ = true =>
    match goal with h : normal_sort_leqb _ a _ = true |- _ =>
      exact (eq_trans (eq_sym (cert_leqb_sprop lb)) (cert_leqb_sprop h)) end end.

Lemma cert_retype {Γ A s1 s} :
  wf_sort Σ s -> normal_sort_eqb Σ s1 s = true ->
  typing Σ Γ A (tSort s1) -> typing Σ Γ A (tSort s).
Proof.
  intros ws e h. exact (typing_retype_sort_eqb wfΣ ws (normal_sort_eqb_sym _ _ _ e) h).
Qed.

(** A scrutinee's stored inductive is typed at any sort typing the scrutinee's
    representative type, an applied inductive below it. *)
Lemma cert_scrutinee_sort_ind {Γ c j u' a' i v ps s1} :
  cert_representative Γ c (tInd j u' a') -> typing Σ Γ c (tInd i v ps) ->
  typing Σ Γ (tInd j u' a') (tSort s1) -> typing Σ Γ (tInd i v ps) (tSort s1).
Proof.
  intros [c1 [hc1 [Pc1 Hc]]] hc hs1.
  pose proof (cumul_typing wfΣ _ _ _ _ _ (Hc _ hc)).2 as hc1P.
  destruct (Pc1 _ hc1P) as [S0 [r [hIr [_ cI]]]].
  pose proof (cumul_typing wfΣ _ _ _ _ _ cI).2 as hS0.
  destruct (property1_ind_left hInj Γ Cumul _ _ _ _ _ _ _
    (C.dn_whnf_ind _ _ _ _ _) (C.dn_whnf_ind _ _ _ _ _) hIr hS0 cI)
    as [u0 [args0 [md0 [id0 [eY [hd0 [cuL [cu0 [ce cw]]]]]]]]].
  injection eY as <- <- <-.
  assert (cI1 : cumulSpec0 typing Σ Γ Conv (tInd i u' a') (tInd i v ps)
    (tSort id0.(ind_sort)@[u'])).
  { eapply cumul_Ind; [exact (typing_wf_local hc)|exact hd0|exact cuL|exact cu0
      |exact ce|exact cw]. }
  exact (cumul_typing wfΣ _ _ _ _ _ (conv_retarget_head (wfΣ := wfΣ)
    (head_Ind _ _ _ _ _ _ _ hd0) hs1 cI1)).2.
Qed.

Lemma cert_scrutinee_sort {Γ c Tc i v ps s1} :
  (match Tc with tInd _ _ _ => True | _ => False end) ->
  cert_representative Γ c Tc -> typing Σ Γ c (tInd i v ps) ->
  typing Σ Γ Tc (tSort s1) -> typing Σ Γ (tInd i v ps) (tSort s1).
Proof.
  intro y. destruct Tc; try contradiction. apply cert_scrutinee_sort_ind.
Qed.

(** [comp_inductive_node_arguments], restated here: the comparison section
    abstracts over its whole context, including [hNarrow], which this proof
    does not use. *)
Lemma cert_inductive_node_arguments {Γ ind u args T md id}
    (hd : declared_inductive Σ ind md id) (ht : typing Σ Γ (tInd ind u args) T) :
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)).
Proof.
  remember (tInd ind u args) as x eqn:ex.
  induction ht; try discriminate ex.
  - injection ex as <- <- <-.
    assert (same : mdecl = md /\ idecl = id).
    { pose proof hd as left. pose proof d as right.
      unshelve eapply declared_inductive_to_gen in left; tea.
      unshelve eapply declared_inductive_to_gen in right; tea.
      exact (declared_inductive_inj left right). }
    destruct same as [-> ->]. assumption.
  - eauto.
Qed.

Lemma cert_projection_inductive_telescope {p md id cd pd}
    (hd : declared_projection Σ p md id cd pd) u :
  ind_telescope md id u = subst_instance u md.(ind_params).
Proof.
  destruct (on_declared_projection hd) as [[_ _] [[[_ projections] _] _]].
  pose proof (empty := on_projs_noidx _ _ _ _ _ _ projections).
  apply length_zero_iff_nil in empty. unfold ind_telescope. now rw empty.
Qed.

Definition certification_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => forall T, typing Σ Γ t T -> C.whred1 Σ Γ t u
  | nj_red Γ t u => forall T, typing Σ Γ t T -> C.whred Σ Γ t u
  | nj_whne Γ t => forall T, typing Σ Γ t T -> C.whne Σ Γ t
  | nj_whnf Γ t => forall T, typing Σ Γ t T -> C.whnf Σ Γ t
  | nj_red_type Γ A A' s => forall s0, typing Σ Γ A (tSort s0) ->
      C.deep_red_type Σ Γ A A' s0
  | nj_red_term Γ t t' A s => forall s0, typing Σ Γ A (tSort s0) ->
      typing Σ Γ t A -> C.deep_red_term Σ Γ t t' A s0
  | nj_type Γ A n s => forall s0, typing Σ Γ A (tSort s0) ->
      C.deep_type Σ Γ A n s0 × (Sort.is_sprop s0 = Sort.is_sprop s)
  | nj_type_whnf Γ A n s => forall s0, typing Σ Γ A (tSort s0) ->
      C.deep_type_whnf Σ Γ A n s0 × (Sort.is_sprop s0 = Sort.is_sprop s)
  | nj_normal Γ t n A nA s => forall s0, typing Σ Γ A (tSort s0) ->
      typing Σ Γ t A -> C.deep_normal Σ Γ t n A nA s0
  | nj_normal_whnf Γ t n A nA s => forall s0, typing Σ Γ A (tSort s0) ->
      typing Σ Γ t A ->
      C.deep_normal_whnf Σ Γ t n A nA s0 × (Sort.is_sprop s0 = Sort.is_sprop s)
  | nj_neutral Γ t n A s => forall T, typing Σ Γ t T ->
      cert_representative Γ t A ×
      (∑ s1, typing Σ Γ A (tSort s1) × C.deep_neutral Σ Γ t n A s1)
  | nj_spine Γ h T args n T' => forall h0 U, typing Σ Γ (mkApps h0 args) U ->
      typing Σ Γ h T -> comp_principal (Σ := Σ) Γ h T ->
      (forall V, typing Σ Γ h0 V -> cumulSpec0 typing Σ Γ Conv h0 h V) ->
      cert_representative Γ (mkApps h0 args) T' × C.deep_spine Σ Γ h T args n T'
  | nj_args Γ args Δ n => certification_args_typing Γ args Δ -> C.deep_args Σ Γ args Δ n
  | nj_context Γ Δ n => wf_local Σ (Γ ,,, Δ) -> C.deep_context Σ Γ Δ n
  | nj_branches Γ ci md id p k ctors brs n =>
      comp_branch_typings (Σ := Σ) Γ ci md id p (case_predicate_term ci md id p) k ctors brs ->
      C.deep_branches Σ Γ ci md id p k ctors brs n
  | nj_mfix Γ Ξ defs n => wf_local Σ (Γ ,,, Ξ) ->
      All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
      All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) defs -> C.deep_mfix Σ Γ Ξ defs n
  end.

(** Computational conversion transports source typing along reduction. *)
Lemma computation_red_sound {Γ t u T} (hr : whred Σ Γ t u) :
  typing Σ Γ t T -> typing Σ Γ u T × cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  exact (comp_residuals_whred_sound wfΣ hInj hSorts hr
    (normal_derivation_comp_residuals wfΣ hInj hHeads hSorts hNarrow hr)).
Qed.

Lemma computation_step_sound {Γ t u T} (hr : whred1 Σ Γ t u) :
  typing Σ Γ t T -> typing Σ Γ u T × cumulSpec0 typing Σ Γ Conv t u T.
Proof. exact (computation_red_sound (dn_red_step Σ Γ t u u hr (dn_red_refl Σ Γ u))). Qed.

Lemma computation_type_red_sound {Γ A B s s0}
    (hr : deep_red_type Σ Γ A B s) :
  typing Σ Γ A (tSort s0) ->
  typing Σ Γ B (tSort s0) × cumulSpec0 typing Σ Γ Conv A B (tSort s0).
Proof.
  exact (comp_deep_red_type_conv wfΣ hInj hSorts hr
    (normal_derivation_comp_residuals wfΣ hInj hHeads hSorts hNarrow hr)).
Qed.

(** Representatives: their head type is principal, and a reduction of the
    computed type carries both the typing and the principal property. *)
Lemma cert_principal_red {Γ t A A' s} (hr : deep_red_type Σ Γ A A' s) :
  comp_principal (Σ := Σ) Γ t A -> comp_principal (Σ := Σ) Γ t A'.
Proof.
  intros hp U hU.
  destruct (hp U hU) as [S [r [hAr [hl c]]]].
  destruct (computation_type_red_sound hr hAr) as [hA'r cA].
  pose proof (cumul_typing wfΣ _ _ _ _ _ c).1 as hAS.
  pose proof (conv_retype_sort_leqb (typing_wf_local hAr)
    (typing_wf_sort wfΣ hAS) (typing_wf_sort wfΣ hAr)
    (proj2 (normal_sort_leqb_spec _ _ _) hl)
    (cumul_Sym typing Σ Γ Conv _ _ _ cA)) as cA'.
  exists S, r. refine (hA'r, (hl, _)).
  exact (cumul_Trans typing Σ Γ Cumul _ _ _ _ (typing_closed_context hAr)
    (cumul_of_conv cA') c).
Qed.

Lemma cert_representative_head {Γ t A} :
  head_type Σ Γ t A -> typing Σ Γ t A -> cert_representative Γ t A.
Proof.
  intros hh ht. exists t.
  refine (ht, (comp_principal_head wfΣ hSorts hh ht, _)).
  intros U hU. exact (cumul_Refl typing Σ Γ Conv t U hU).
Qed.

Lemma cert_representative_red {Γ t A A' s} (hr : deep_red_type Σ Γ A A' s) :
  cert_representative Γ t A -> cert_representative Γ t A'.
Proof.
  intros [t' [ht' [hp H]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht') as [r hAr].
  destruct (computation_type_red_sound hr hAr) as [hA'r cA].
  exists t'. refine (type_Cumul Σ Γ t' A A' r ht' hA'r (cumul_of_conv cA),
    (cert_principal_red hr hp, H)).
Qed.

(** Product cumulativity, read componentwise at the target's annotations. *)
Lemma cert_product_components {Γ na' sA' sB' A' B' na sA sB A B r r' S} :
  typing Σ Γ (tProd na' sA' sB' A' B') (tSort r') ->
  typing Σ Γ (tProd na sA sB A B) (tSort r) ->
  cumulSpec0 typing Σ Γ Cumul (tProd na' sA' sB' A' B')
    (tProd na sA sB A B) (tSort S) ->
  eq_binder_annot na' na × compare_sort Σ Conv sA' sA ×
  compare_sort Σ Cumul sB' sB ×
  cumulSpec0 typing Σ Γ Conv A' A (tSort sA') ×
  typing Σ (Γ ,, vass na sA A) B' (tSort sB') ×
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Cumul B' B (tSort sB).
Proof.
  intros h' h c.
  destruct (property1_product_left hInj Γ Cumul na' sA' sB' A' B' _ r' r S
    (C.dn_whnf_prod _ _ _ _ _ _ _) (C.dn_whnf_prod _ _ _ _ _ _ _) h' h c)
    as [na0 [sA0 [sB0 [A0 [B0 [e [en [ca [wa [cb [wb
      [[hA'T [hAT cA]] [hB'T [hBT cB]]]]]]]]]]]]]].
  injection e as <- <- <- <- <-.
  pose proof (typing_wf_local hA'T) as hwΓ.
  pose proof (typing_wf_sort wfΣ hA'T) as wsa.
  pose proof (typing_wf_sort wfΣ hB'T) as wsb.
  assert (eSA : normal_sort_eqb Σ sA' sA = true)
    by now apply normal_sort_eqb_spec.
  assert (eSB : normal_sort_eqb Σ sB' sB = true)
    by now apply normal_sort_eqb_spec.
  destruct (inversion_tProd (wfΣ := wfΣ) h) as [_ hBt].
  pose proof (typing_wf_local hBt) as hwA.
  pose proof (conv_retype_sort_eqb hwΓ wa wsa (normal_sort_eqb_sym _ _ _ eSA)
    (cumul_Sym typing Σ Γ Conv _ _ _ cA)) as cAs.
  pose proof (normal_ctx_bridge_vass wfΣ (normal_ctx_bridge_refl hwΓ) hwA
    (typing_wf_local hB'T) (RelationClasses.symmetry en) cAs
    (normal_sort_eqb_sym _ _ _ eSA)) as hmAB.
  refine (en, (ca, (_, (cA, (normal_ctx_bridge_typing wfΣ hmAB hB'T, _))))).
  - apply normal_sort_leqb_spec. apply normal_sort_eqb_leqb. exact eSB.
  - exact (conv_retype_sort_eqb hwA wb wsb (normal_sort_eqb_sym _ _ _ eSB)
      (normal_ctx_bridge_cumul wfΣ hmAB cB)).
Qed.

Lemma computation_term_red_sound {Γ t u A s T}
    (hr : deep_red_term Σ Γ t u A s) :
  typing Σ Γ t T -> typing Σ Γ u T × cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  exact (comp_deep_red_term_conv wfΣ hInj hSorts hr
    (normal_derivation_comp_residuals wfΣ hInj hHeads hSorts hNarrow hr)).
Qed.

Lemma certification_ind_args {Γ i u args md id T} :
  declared_inductive Σ i md id -> typing Σ Γ (tInd i u args) T ->
  certification_args_typing Γ args (List.rev (ind_telescope md id u)).
Proof.
  intros hd ht.
  destruct (typing_ind_args ht i u args eq_refl) as [md' [id' [hd' [cu hc]]]].
  assert (md' = md /\ id' = id) as [-> ->].
  { pose proof hd as hg. pose proof hd' as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  exact (certification_args_typing_of_ctx_inst
    (conv_boundary_ind_telescope (typing_wf_local ht) hd cu).1 hc).
Qed.

Lemma certification_case_parts {Γ ci p c brs T md id ps} :
  declared_inductive Σ ci.(ci_ind) md id ->
  normal_case_constraints Σ ci p ps md id ->
  typing Σ Γ (tCase ci p c brs) T ->
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps) ×
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id p.(pindices)
    (case_predicate_context ci.(ci_ind) md id p) ×
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    (case_predicate_term ci md id p) brs ×
  typing Σ Γ (case_result_type ci md id p p.(pindices) c) (tSort ps) ×
  typing Σ Γ (tCase ci p c brs) (case_result_type ci md id p p.(pindices) c).
Proof.
  intros hd hn ht.
  destruct (annotated_case_parts ht) as [ps0 [md0 [id0 [hd0 [hp [hc [hs hb]]]]]]].
  assert (md0 = md /\ id0 = id) as [-> ->].
  { pose proof hd as hg. pose proof hd0 as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  assert (eps0 : p.(psort) = ps0) by (destruct hs; assumption).
  assert (eps : ps0 = ps) by (rw -eps0; exact (ncc_sort _ _ _ _ _ _ hn)). subst ps0.
  pose proof (case_type_sorting hd hp hs hc) as hr.
  rw (ncc_sort _ _ _ _ _ _ hn) in hp, hs, hb, hr.
  refine (hp, (hc, (hs, (hb, (hr, _))))).
  exact (type_Case Σ Γ ci p c brs p.(pindices) ps md id hd hp hc hs hb hr).
Qed.

Lemma certification_case_branches {Γ ci p md id brs} :
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
    (case_predicate_term ci md id p) brs ->
  comp_branch_typings (Σ := Σ) Γ ci md id p (case_predicate_term ci md id p)
    0 id.(ind_ctors) brs.
Proof.
  intros [_ hall]. unfold comp_branch_typings.
  eapply All2i_impl; [exact hall|]. intros i cd br hx. exact hx.2.
Qed.

Lemma certification_irrelevant_ind_sort {Γ ind u args md id T} :
  declared_inductive Σ ind md id -> id.(ind_relevance) = Irrelevant ->
  typing Σ Γ (tInd ind u args) T -> typing Σ Γ (tInd ind u args) (tSort sSProp).
Proof.
  intros hd hr ht.
  destruct (annotated_ind_declared_relevance wfΣ hd hr ht) as [s [hs he]].
  destruct s; [exact hs|discriminate he|discriminate he].
Qed.

Definition certification_case_data_typing {Γ ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs) : Type :=
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
  is_irrelevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
  typing Σ Γ (tCase ci p c brs)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p p.(pindices) c) ×
  wf_local Σ (ic_context d) ×
  typing Σ (ic_context d) (ic_left d) (tSort p.(psort)) ×
  typing Σ (ic_context d) (ic_right d) (tSort p.(psort)).

Lemma certification_case_data_typing_from_source {Γ ci p c brs T}
    (d : irrelevant_case_data Σ Γ ci p c brs) :
  typing Σ Γ (tCase ci p c brs) T -> certification_case_data_typing d.
Proof.
  intro ht.
  destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  assert (md = ic_mdecl d /\ id = ic_idecl d) as [-> ->].
  { pose proof hd as hg. pose proof (ic_declared d) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'). intuition congruence. }
  assert (eps : p.(psort) = ps) by (destruct hs; assumption). subst ps.
  pose proof (case_type_sorting hd hp hs hc) as hsort.
  pose proof (type_Case Σ Γ ci p c brs p.(pindices) p.(psort)
    d.(ic_mdecl) d.(ic_idecl) hd hp hc hs hb hsort) as hsource.
  pose proof (annotated_typing_boundary hc) as [r hI].
  pose proof (annotated_ind_is_irrelevant wfΣ hd (ic_relevance d) hI) as hirr.
  destruct hb as [_ hall].
  assert (hcd : nth_error d.(ic_idecl).(ind_ctors) 0 = Some d.(ic_cdecl)).
  { rw (ic_one_constructor d). reflexivity. }
  assert (hbr : nth_error brs 0 = Some d.(ic_branch)).
  { exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)). }
  destruct (All2i_nth_error hall hcd hbr) as [_ [hwbr [hbbr hbrsort]]].
  pose proof (weakening Σ Γ
    (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1
    _ _ wfΣ hwbr hsort) as hl.
  cbn in hl.
  unfold certification_case_data_typing.
  refine (hc, (hirr, (hsource, (hwbr, (hl, hbrsort))))).
Qed.

(** Keep the guard context, terms, and reduct identical to the
    computational record while adding their recovered typing evidence. *)
Definition certified_case_data {Γ ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs)
    (ht : certification_case_data_typing d) : C.irrelevant_case_data Σ Γ ci p c brs :=
  {| C.ic_mdecl := d.(ic_mdecl); C.ic_idecl := d.(ic_idecl);
     C.ic_cdecl := d.(ic_cdecl); C.ic_branch := d.(ic_branch);
     C.ic_sort := p.(psort); C.ic_declared := d.(ic_declared);
     C.ic_relevance := d.(ic_relevance); C.ic_elimination := d.(ic_elimination);
     C.ic_scrutinee := ht.1; C.ic_irrelevant := ht.2.1;
     C.ic_one_constructor := d.(ic_one_constructor); C.ic_one_branch := d.(ic_one_branch);
     C.ic_case_typing := ht.2.2.1; C.ic_context_wf := ht.2.2.2.1;
     C.ic_left_typing := ht.2.2.2.2.1; C.ic_right_typing := ht.2.2.2.2.2 |}.

Theorem computational_derivation_certification {j} (h : normal_derivation Σ j) :
  certification_property j.
Proof.
  induction h; cbn [certification_property] in *.
  all: try solve [intros; econstructor; eauto].
  1:{ intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    eapply C.dn_iota with (mdecl := mdecl) (idecl := idecl) (indices := p.(pindices)) (T := T); eassumption. }
  1:{ intros T ht.
    pose proof (certification_case_data_typing_from_source d ht) as hdty.
    set (dc := certified_case_data d hdty).
    change (C.whred1 Σ Γ (tCase ci p c brs) (C.ic_reduct dc)).
    eapply C.dn_iota_irrel with (nl := nl) (nr := nr).
    - exact (IHh1 _ hdty.2.2.2.2.1).1.
    - exact (IHh2 _ hdty.2.2.2.2.2).1.
    - exact e. }
  1:{ intros T ht. eapply C.dn_cofix_proj.
    - exact ht.
    - exact (cofix_projection_reduct_typing wfΣ ht e).
    - exact e. }
  1:{ intros T ht.
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc _]]]]]]].
    eapply C.dn_proj.
    - exact ht.
    - exact (projected_field_retyping wfΣ hInj hSorts Γ p u pars s args u' arg e e0 T ht).
    - exact e.
    - exact hd.
    - eapply (constructor_telescope_at_compared_instance wfΣ
        (declared_projection_constructor' hd) hc cu).
      apply (proj1 (normal_instance_eqb_spec Σ _ _)).
      exact (normal_form_eqb_sym Σ _ _ e0).
    - exact e0. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht e1) as [ha hA].
    eapply C.dn_fix; try eassumption.
    exists a.(aa_sdom). split; assumption. }
  1:{ intros T ht.
    assert (hnth : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e0 nth_error_app2; [lia|]. rw Nat.sub_diag. reflexivity. }
    destruct (annotated_mkApps_argument ht hnth) as [ha hA].
    eapply C.dn_fix_arg; try eassumption.
    - exists a.(aa_sdom). split; assumption.
    - exact (IHh _ ha). }
  (* the quotient reductions: the matched node's typing is read off the spine
     and the reduct's off the retyping statement *)
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 5) (a := n6) eq_refl) as [ha hA].
    eapply C.dn_quot_lift with (Tq := n6.(aa_dom));
      [| | | | |exact ha| | | |exact ht|]; [| | | |eassumption| |eassumption|eassumption|];
      [eassumption|eassumption|eassumption|eassumption| |].
    - exists n6.(aa_sdom). split; assumption.
    - eapply (fst hQuot); [| | | | | |exact ht]; [| | | |eassumption|]; eassumption. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 5) (a := n6) eq_refl) as [ha hA].
    eapply C.dn_quot_lift_arg with (Tq := n6.(aa_dom));
      [eassumption|eassumption|exact ha| |exact (IHh _ ha)].
    exists n6.(aa_sdom). split; assumption. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 4) (a := n5) eq_refl) as [ha hA].
    eapply C.dn_quot_ind with (Tq := n5.(aa_dom));
      [| | | | |exact ha| | |exact ht|]; [| | | |eassumption| |eassumption|];
      [eassumption|eassumption|eassumption|eassumption| |].
    - exists n5.(aa_sdom). split; assumption.
    - eapply (snd hQuot); [| | | | | |exact ht]; [| | | |eassumption|]; eassumption. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 4) (a := n5) eq_refl) as [ha hA].
    eapply C.dn_quot_ind_arg with (Tq := n5.(aa_dom));
      [eassumption|eassumption|exact ha| |exact (IHh _ ha)].
    exists n5.(aa_sdom). split; assumption. }
  1:{ intros T ht.
    destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
    apply C.dn_step_app. exact (IHh _ hf). }
  1:{ intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    eapply C.dn_step_case; [exact d|exact e|exact hc|exact (IHh _ hc)]. }
  1:{ intros T ht.
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc _]]]]]]].
    apply C.dn_step_proj. exact (IHh _ hc). }
  1:{ intros T ht. eapply C.dn_red_step.
    - exact (IHh1 _ ht).
    - exact (IHh2 _ (computation_step_sound h1 ht).1). }
  1:{ intros T ht.
    destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
    apply C.dn_whne_app; [exact (IHh _ hf)|exact e|exact e0]. }
  1:{ intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    eapply C.dn_whne_case; [exact d|exact e|exact hc|exact (IHh _ hc)]. }
  1:{ intros T ht.
    pose proof (certification_case_data_typing_from_source d ht) as hdty.
    set (dc := certified_case_data d hdty).
    eapply C.dn_whne_case_irrel with (d := dc) (nl := nl) (nr := nr).
    - exact (IHh1 _ hdty.2.2.2.2.1).1.
    - exact (IHh2 _ hdty.2.2.2.2.2).1.
    - exact e. }
  1:{ intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    eapply C.dn_whne_case_empty with (mdecl := mdecl) (idecl := idecl); eassumption. }
  1:{ intros T ht.
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc _]]]]]]].
    apply C.dn_whne_proj. exact (IHh _ hc). }
  1:{ intros T ht.
    destruct (nth_error args narg) as [a0|] eqn:ea.
    - rw nth_error_map ea in e0. cbn in e0. noconf e0.
      pose proof (annotated_mkApps_argument ht ea).1 as ha.
      eapply C.dn_whne_fix_stuck; [exact e| |exact (IHh _ ha)].
      rw nth_error_map ea. reflexivity.
    - rw nth_error_map ea in e0. discriminate e0. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht e0) as [ha hA].
    eapply C.dn_whne_fix_irrel; try eassumption.
    exists a.(aa_sdom). split; assumption. }
  1:{ intros T ht.
    pose proof (annotated_mkApps_argument ht (n := 5) (a := n6) eq_refl).1 as ha.
    eapply C.dn_whne_quot_lift_stuck; [eassumption|eassumption|exact (IHh _ ha)|eassumption]. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 5) (a := n6) eq_refl) as [ha hA].
    eapply C.dn_whne_quot_lift_irrel with (Tq := n6.(aa_dom));
      [eassumption|eassumption|exact ha|].
    exists n6.(aa_sdom). split; assumption. }
  1:{ intros T ht.
    pose proof (annotated_mkApps_argument ht (n := 4) (a := n5) eq_refl).1 as ha.
    eapply C.dn_whne_quot_ind_stuck; [eassumption|eassumption|exact (IHh _ ha)|eassumption]. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 4) (a := n5) eq_refl) as [ha hA].
    eapply C.dn_whne_quot_ind_irrel with (Tq := n5.(aa_dom));
      [eassumption|eassumption|exact ha|].
    exists n5.(aa_sdom). split; assumption. }
  1:{ intros T ht. apply C.dn_whnf_ne. exact (IHh _ ht). }
  1:{ intros s0 hA.
    destruct (typing_head_typing hA) as [H [[hh hAH] _]].
    destruct (computation_red_sound h1 hA) as [hA' _].
    destruct (computation_red_sound h1 hAH) as [_ hc].
    eapply C.dn_red_type;
      [exact hA|exact (IHh1 _ hA)|exact (IHh2 _ hA')|exact hh|exact hc]. }
  1:{ intros s0 hA ht.
    destruct (typing_head_typing ht) as [H [[hh htH] _]].
    destruct (computation_red_sound h1 ht) as [ht' _].
    destruct (computation_red_sound h1 htH) as [_ hc].
    eapply C.dn_red_term; [exact hA|exact ht|exact (IHh1 _ ht)
      |exact (IHh2 _ ht')|exact hh|exact hc]. }
  1:{ intros s0 hA.
    destruct (computation_type_red_sound h1 hA) as [hA' _].
    destruct (IHh2 _ hA') as [hcert hsp].
    split; [|exact hsp].
    eapply C.dn_type_red; [exact (IHh1 _ hA)|exact hcert]. }
  1:{ intros s0 hsort.
    pose proof (cert_head_sort_leqb (head_Sort _ _ s) hsort) as lb.
    split; [eapply C.dn_type_sort; [exact hsort|exact lb]|cert_sprop lb]. }
  1:{ intros s0 hprod.
    destruct (inversion_tProd hprod) as [hj hB].
    pose proof (cert_head_sort_leqb (head_Prod _ _ _ _ _ _ _) hprod) as lb.
    split; [|cert_sprop lb]. eapply C.dn_type_prod.
    - exact hprod.
    - exact lb.
    - exact (IHh1 _ (unlift_TypUniv hj)).1.
    - exact (IHh2 _ hB).1. }
  1:{ intros s0 ht.
    pose proof (cert_head_sort_leqb (head_Ind _ _ _ _ _ _ _ d) ht) as lb.
    split; [|cert_sprop lb]. eapply C.dn_type_ind.
    - exact d.
    - exact ht.
    - exact lb.
    - exact (IHh (certification_ind_args d ht)). }
  1:{ intros s0 ht.
    destruct (IHh2 _ ht) as [[t' [ht' [hp Ht]]] [S1 [_ hneu]]].
    (* the representative is principal at [tSort s'] and convertible to the
       type at [tSort s0], so [s'] is below [s0] *)
    pose proof (cumul_typing wfΣ _ _ _ _ _ (Ht _ ht)).2 as ht's0.
    destruct (hp _ ht's0) as [S0 [r [hr [_ c]]]].
    assert (lb : normal_sort_leqb Σ s' s0 = true).
    { apply normal_sort_leqb_spec.
      exact (property1_sort hInj Γ Cumul s' s0 r S0 S0 (C.dn_whnf_sort _ _ _)
        (C.dn_whnf_sort _ _ _) hr (cumul_typing wfΣ _ _ _ _ _ c).2 c). }
    split.
    - eapply C.dn_type_neutral.
      + exact ht.
      + exact (IHh1 _ ht).
      + exact hneu.
      + exact lb.
    - exact (eq_trans (eq_sym (cert_leqb_sprop lb)) (cert_leqb_sprop e0)). }
  1:{ intros s0 hA ht.
    destruct (computation_type_red_sound h1 hA) as [hA' hcA].
    pose proof (type_Cumul Σ Γ t A A' s0 ht hA' hcA) as htA'.
    destruct (computation_term_red_sound h2 htA') as [ht' _].
    destruct (IHh3 _ hA' ht') as [hcert hsp].
    eapply C.dn_normal_red.
    - exact (IHh1 _ hA).
    - exact (IHh2 _ hA' htA').
    - exact hcert.
    - rw hsp. exact e. }
  1:{ intros s0 hA ht. destruct (IHh _ hA) as [hcert hsp].
    destruct s0; cbn in hsp; try discriminate hsp.
    apply C.dn_normal_proof; [exact ht|exact hcert]. }
  1:{ intros s0 hA ht. destruct (IHh _ hA) as [hcert hsp].
    split; [|exact hsp]. apply C.dn_normal_sort.
    - exact ht.
    - exact hcert.
    - exact e. }
  1:{ intros s0 hA ht. destruct (IHh1 _ hA) as [hcert hsp].
    destruct (inversion_tProd ht) as [hj hB].
    split; [|exact hsp]. eapply C.dn_normal_prod.
    - exact ht.
    - exact hcert.
    - exact e0.
    - exact (IHh2 _ (unlift_TypUniv hj)).1.
    - exact (IHh3 _ hB).1. }
  1:{ intros s0 hA ht.
    destruct (inversion_tProd hA) as [hj hB].
    pose proof (cert_head_sort_leqb (head_Prod _ _ _ _ _ _ _) hA) as lb.
    split; [|cert_sprop lb]. eapply C.dn_normal_fun.
    - exact ht.
    - exact hA.
    - exact lb.
    - exact (IHh2 _ (unlift_TypUniv hj)).1.
    - exact (IHh3 _ hB).1.
    - exact (IHh4 _ hB (comp_eta_expansion_typing wfΣ hA ht)). }
  1:{ intros s0 hA ht. destruct (IHh1 _ hA) as [hcert hsp].
    split; [|exact hsp]. eapply C.dn_normal_ind.
    - exact d.
    - exact ht.
    - exact hcert.
    - exact e.
    - exact (IHh2 (certification_ind_args d ht)). }
  1:{ intros s0 hA ht. destruct (IHh1 _ hA) as [hcert hsp].
    pose proof (constructor_telescope_typing wfΣ d ht) as hc.
    pose proof (type_Construct Σ Γ i k u args mdecl idecl cdecl
      (typing_wf_local ht) d c hc) as hcanonical.
    destruct (annotated_typing_boundary hcanonical) as [sT0 hT0].
    unfold cstr_node_type in hT0.
    pose proof (annotated_ind_node_sort wfΣ (proj1 d) hT0) as hT.
    (* the constructor's own instance agrees with the target's, so its
       inductive sort is the target's, which is below the caller's sort *)
    destruct (comp_principal_head wfΣ hSorts (head_Construct _ _ _ _ _ _ _ _ _ d)
      hcanonical _ ht) as [S0 [r [hr [_ cS]]]].
    pose proof (cumul_typing wfΣ _ _ _ _ _ cS) as [hl hr'].
    destruct (property1_ind_left hInj Γ Cumul _ _ _ _ _ _ _
      (C.dn_whnf_ind _ _ _ _ _) (C.dn_whnf_ind _ _ _ _ _) hl hr' cS)
      as [u' [args' [md' [id' [eY [_ [_ [_ [cu _]]]]]]]]].
    noconf eY.
    assert (lb : normal_sort_leqb Σ idecl.(ind_sort)@[u] s0 = true).
    { apply normal_sort_leqb_spec.
      pose proof (cert_head_sort_leqb (head_Ind _ _ _ _ _ _ _ (proj1 d)) hA) as lv.
      apply normal_sort_leqb_spec in lv.
      etransitivity; [|exact lv].
      apply eq_leq_sort. exact (compare_sort_instances_agree _ cu). }
    split; [|exact hsp]. eapply C.dn_normal_construct.
    - exact d.
    - exact e.
    - exact ht.
    - exact hcert.
    - exact (IHh2 (certification_args_typing_of_ctx_inst
        (conv_boundary_cstr_telescope (typing_wf_local ht) d c) hc)).
    - exact (IHh3 _ hT).1.
    - exact e0.
    - exact lb. }
  1:{ intros s0 hA ht. destruct (IHh2 _ hA) as [hcert hsp].
    pose proof (comp_record_eta_instantiation wfΣ Γ ind mdecl idecl cdecl
      u params t s0 d e hA ht) as hc.
    pose proof (annotated_scrutinee_instance (proj1 d) ht) as cu.
    split; [|exact hsp]. eapply C.dn_normal_record.
    - exact d.
    - exact e.
    - exact ht.
    - exact hcert.
    - exact (IHh3 (certification_args_typing_of_ctx_inst
        (conv_boundary_cstr_telescope (typing_wf_local ht) d cu) hc)). }
  1:{ intros s0 hA ht. destruct (IHh1 _ hA) as [hcert hsp0].
    destruct (annotated_mkApps_head ht) as [U hhead].
    destruct (typing_cofix_block hhead) as [hg [htys [hbods hwf]]].
    pose proof (type_CoFix Σ Γ mfix idx decl (typing_wf_local ht)
      hg e htys hbods hwf) as hh.
    destruct (IHh3 _ _ ht hh
      (comp_principal_head wfΣ hSorts (head_CoFix _ _ _ _ _ e) hh)
      (fun V hV => cumul_Refl typing Σ Γ Conv _ V hV)) as [[t' [htT _]] hsp].
    destruct (annotated_typing_boundary htT) as [sT0 hT].
    split; [|exact hsp0]. eapply C.dn_normal_cofix.
    - exact e.
    - exact d.
    - exact e0.
    - exact ht.
    - exact hg.
    - exact htys.
    - exact hbods.
    - exact hwf.
    - exact hcert.
    - exact (IHh2 (wf_local_fix_context (typing_wf_local ht) hbods) htys hbods).
    - exact hsp.
    - exact (IHh4 _ hT).1.
    - exact e1. }
  1:{ intros s0 hA ht. destruct (IHh1 _ hA) as [hcert hsp].
    destruct (IHh2 _ ht) as [_ [s1 [hA' hn]]].
    split; [|exact hsp]. eapply C.dn_normal_neutral.
    - exact ht.
    - exact hcert.
    - exact y.
    - exact e0.
    - exact hn.
    - exact (IHh3 _ hA').1.
    - exact e1. }
  1:{ intros T ht.
    pose proof (type_Rel Σ Γ i decl (typing_wf_local ht) e) as hc.
    pose proof (unlift_TypUniv
      (All_local_env_nth_error_weaken wfΣ (typing_wf_local ht) e)) as hdecl.
    assert (hAs : typing Σ Γ (lift0 (S i) decl.(decl_type)) (tSort s)).
    { exact (cert_retype (comp_deep_type_wf_sort h2)
        (normal_sort_eqb_sym _ _ _ e0) hdecl). }
    refine (cert_representative_head (head_Rel _ _ _ _ e) hc, (s; (hAs, _))).
    eapply C.dn_neutral_rel.
    - exact e.
    - exact (IHh1 _ ht).
    - exact hAs.
    - exact e0. }
  1:{ intros T ht.
    pose proof (type_Const Σ Γ c u decl (typing_wf_local ht) d c0) as hc.
    destruct (annotated_typing_boundary hc) as [s0 hA].
    refine (cert_representative_head (head_Const _ _ _ _ _ d) hc, (s0; (hA, _))).
    eapply C.dn_neutral_const.
    - exact d.
    - exact hc.
    - exact (IHh1 _ ht).
    - exact hA. }
  1:{ intros T ht.
    destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
    destruct (IHh2 _ hf) as [[f' [hf' [pf' Hf]]] [Sf [hTf hn]]].
    pose proof (hProd := type_Prod Σ Γ na A B sA sB hj hB).
    (* the head's representative also has the stored product as a type, so
       its principal type, the head's product, is below the stored one *)
    pose proof (cumul_typing wfΣ _ _ _ _ _ (Hf _ hf)).2 as hf'P.
    destruct (pf' _ hf'P) as [S0 [r [hPr [_ cP]]]].
    destruct (cert_product_components hPr hProd cP)
      as [ena [csA [csB [cA [hBA cB]]]]].
    destruct (inversion_tProd (wfΣ := wfΣ) hTf) as [hj' hB'].
    pose proof (hA' := unlift_TypUniv hj').
    pose proof (ha' := type_Cumul Σ Γ a A A' sA' ha hA'
      (cumul_of_conv (cumul_Sym typing Σ Γ Conv _ _ _ cA))).
    pose proof (hres := substitution0 (wfΣ := wfΣ) hB' ha').
    pose proof (type_App Σ Γ f' na' A' B' sA' sB' a hj' hB' hf' ha') as htRep.
    refine ((tApp na' sA' sB' A' B' f' a;
      (htRep, (comp_principal_head wfΣ hSorts (head_App _ _ _ _ _ _ _ _ _) htRep,
       fun U hU => app_node_representative (wfΣ := wfΣ) ena csA csB cA hBA cB
         hPr hf' Hf U hU))), (sB'; (hres, _))).
    eapply C.dn_neutral_app.
    all: first [exact (IHh1 _ ht) | exact e | exact hj | exact ena | exact csA
      | exact csB | exact cA | exact hBA | exact cB | exact hn
      | exact (IHh4 _ (unlift_TypUniv hj)).1 | exact (IHh5 _ hB).1
      | exact (IHh6 _ (unlift_TypUniv hj) ha) | exact e1 | exact (IHh3 _ hTf).1
      | exact (IHh7 _ hA' ha') | exact hres]. }
  1:{ intros T ht.
    destruct (annotated_projection_inversion ht)
      as [md [id [cd [pd [hd [cu [hc [hlen [hip [hs [heq hr]]]]]]]]]]].
    destruct (annotated_projection_unique hd d) as [-> [-> [-> ->]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    destruct (IHh4 _ hc) as [[cR1 [hc1 [Pc1 Hc]]] [src1 [hTc hn]]].
    pose proof (conv_boundary_cstr_telescope (typing_wf_local ht)
      (declared_projection_constructor' d) cu) as hwpars.
    unfold cstr_telescope in hwpars. rw app_context_assoc in hwpars.
    pose proof (All_local_env_app_inv hwpars).1 as hwP.
    pose proof (proj1 (proj1 d)) as hdi.
    pose proof (typing_wf_local hc) as hwΓ.
    (* the scrutinee's representative has the stored inductive as a type,
       so its principal type, the computed inductive, is below it, and the
       two inductive types are then convertible *)
    pose proof (cumul_typing wfΣ _ _ _ _ _ (Hc _ hc)).2 as hc1P.
    destruct (Pc1 _ hc1P) as [S0 [r [hIr [_ cI]]]].
    destruct (property1_ind_left hInj Γ Cumul p.(proj_ind) u' args _ r s0 S0
      (C.dn_whnf_ind _ _ _ _ _) (C.dn_whnf_ind _ _ _ _ _) hIr hI cI)
      as [u0 [args0 [md0 [id0 [e0' [hd0' [cuL' [cu0 [ce cw]]]]]]]]].
    injection e0' as <- <-.
    destruct (comp_same_inductive wfΣ hdi hd0') as [-> ->].
    assert (cI1 : cumulSpec0 typing Σ Γ Conv (tInd p.(proj_ind) u' args)
      (tInd p.(proj_ind) u params) (tSort idecl.(ind_sort)@[u'])).
    { eapply cumul_Ind; [exact hwΓ|exact hdi|exact cuL'|exact cu0|exact ce
        |exact cw]. }
    pose proof (conv_retarget_head (wfΣ := wfΣ)
      (head_Ind _ _ _ _ _ _ _ hdi) hIr cI1) as cA1r.
    pose proof (cumul_typing wfΣ _ _ _ _ _ cA1r).2 as hIPr.
    (* the stored inductive at the sort typing the scrutinee's own type *)
    pose proof (conv_retarget_head (wfΣ := wfΣ)
      (head_Ind _ _ _ _ _ _ _ hdi) hTc cI1) as cA1.
    pose proof (cumul_typing wfΣ _ _ _ _ _ cA1).2 as hIsr.
    (* the projection read off the computed inductive *)
    assert (hcI : typing Σ Γ c (tInd p.(proj_ind) u' args)).
    { eapply type_Cumul; [exact hc|exact hIr|].
      exact (cumul_Sym _ _ _ _ _ _ _ cA1r). }
    pose proof (cert_inductive_node_arguments hdi hIr) as walkL.
    rw (cert_projection_inductive_telescope d u') in walkL.
    assert (countL : #|args| = mdecl.(ind_npars)).
    { pose proof (All2_length (cumul_ctx_inst_All2 cw)). lia. }
    set (sL := subst_instance_sort u' pdecl.(proj_sort)).
    pose proof (declared_projection_typing (wfΣ := wfΣ) d hcI countL walkL)
      as htRep.
    pose proof (declared_projection_sorting (wfΣ := wfΣ) d hcI countL walkL)
      as hfieldRep.
    pose proof (typing_wf_sort wfΣ hfieldRep) as wsL.
    (* the stored node against the read one, both ways *)
    destruct (property1_ind_injective hInj Γ _ u u' params args r r r hIPr hIr
      (cumul_Sym typing Σ Γ Conv _ _ _ cA1r))
      as [md1 [id1 [hd1 [_ [_ [cmpL cwL]]]]]].
    destruct (comp_same_inductive wfΣ hdi hd1) as [-> ->].
    rw (cert_projection_inductive_telescope d u) in cwL.
    destruct (property1_ind_injective hInj Γ _ u' u args params r r r hIr hIPr
      cA1r) as [md2 [id2 [hd2 [_ [_ [cmpR cwR]]]]]].
    destruct (comp_same_inductive wfΣ hdi hd2) as [-> ->].
    rw (cert_projection_inductive_telescope d u') in cwR.
    assert (hsL : compare_sort Σ Conv sL s).
    { etransitivity; [exact (compare_sort_instances_agree _ cmpR)|exact heq]. }
    assert (cStepL : cumulSpec0 typing Σ Γ Conv (tProj p u params s c)
      (tProj p u' args sL c) (subst0 (c :: List.rev params) pdecl.(proj_type)@[u])).
    { eapply cumul_Proj;
        [exact d| |exact wsL|exact cmpL|exact cu|exact cuL'|exact hlen
        |exact hs|exact cwL|exact (cumul_Refl typing Σ Γ Conv c _ hc)
        |exact heq].
      etransitivity; [symmetry; exact heq|].
      exact (compare_sort_instances_agree _ cmpL). }
    assert (cStepR : cumulSpec0 typing Σ Γ Conv (tProj p u' args sL c)
      (tProj p u params s c) (subst0 (c :: List.rev args) pdecl.(proj_type)@[u'])).
    { eapply cumul_Proj;
        [exact d| |exact (typing_wf_sort wfΣ hs)|exact cmpR|exact cuL'|exact cu
        |exact countL|exact hfieldRep|exact cwR
        |exact (cumul_Refl typing Σ Γ Conv c _ hcI)|apply compare_sort_refl].
      exact hsL. }
    pose proof (cumul_typing wfΣ _ _ _ _ _ cStepR).2 as hread.
    assert (hreadsorted : typing Σ Γ
      (subst0 (c :: List.rev args) pdecl.(proj_type)@[u']) (tSort s)).
    { apply (typing_retype_sort_eqb (s' := sL) wfΣ (typing_wf_sort wfΣ hs));
        [apply normal_sort_eqb_spec; symmetry; exact hsL|exact hfieldRep]. }
    refine ((tProj p u' args sL c; (htRep,
      (comp_principal_head wfΣ hSorts
        (head_Proj _ _ _ _ _ _ _ _ _ _ _ d) htRep,
       fun U hU => conv_retarget_head (wfΣ := wfΣ)
         (head_Proj _ _ _ _ _ _ _ _ _ _ _ d) hU cStepL))), (s; (hreadsorted, _))).
    eapply C.dn_neutral_proj.
    all: first [exact d | exact cu | exact hlen | exact (IHh1 _ ht)
      | exact (IHh2 _ hIsr).1 | apply normal_sort_eqb_refl
      | exact (IHh3 (certification_args_typing_of_ctx_inst hwP hip))
      | exact cA1 | exact hn | exact (IHh6 _ hs).1 | exact heq
      | exact (IHh5 _ hTc).1 | exact countL | exact (IHh7 _ hreadsorted).1
      | exact hread | assumption]. }
  1:{ intros T ht.
    destruct (certification_case_parts d n ht) as [hp [hc [hs [hb [hR hcanonical]]]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    destruct (IHh7 _ hc) as [hcTc [si1 [hTc hn]]].
    pose proof (hIsi := cert_scrutinee_sort y hcTc hc hTc).
    pose proof hb as hbranches.
    rw -(ncc_sort _ _ _ _ _ _ n) in hbranches.
    pose proof (certification_case_branches hbranches) as hbt.
    refine (cert_representative_head (head_Case _ _ _ _ _ _ _ _ _ d eq_refl) hcanonical, (ps; (hR, _))). eapply C.dn_neutral_case.
    - exact d.
    - exact e.
    - exact hcanonical.
    - exact hc.
    - exact hs.
    - exact hb.
    - exact (IHh1 _ ht).
    - exact (IHh2 (certification_ind_args d hI)).
    - exact (IHh3 (typing_wf_local hp)).
    - exact (IHh4 _ hp).1.
    - exact (IHh5 hbt).
    - exact (IHh6 _ hIsi).1.
    - exact hn.
    - exact (IHh8 _ hTc).1.
    - exact e1.
    - exact y.
    - apply normal_sort_eqb_refl. }
  1:{ intros T ht.
    pose proof (certification_case_data_typing_from_source d ht) as hdty.
    set (dc := certified_case_data d hdty).
    destruct (certification_case_parts (ic_declared d) n ht)
      as [hp [hc [hs [hb [hR hcanonical]]]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    pose proof (certification_irrelevant_ind_sort (ic_declared d) (ic_relevance d) hI) as hProp.
    assert (hbt : comp_branch_typings (Σ := Σ) Γ ci d.(ic_mdecl) d.(ic_idecl) p
      (case_predicate_term ci d.(ic_mdecl) d.(ic_idecl) p) 0 [d.(ic_cdecl)] [d.(ic_branch)]).
    { destruct hb as [_ hall].
      assert (hcd : nth_error d.(ic_idecl).(ind_ctors) 0 = Some d.(ic_cdecl)).
      { rw (ic_one_constructor d). reflexivity. }
      assert (hbr : nth_error brs 0 = Some d.(ic_branch))
        by exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)).
      destruct (All2i_nth_error hall hcd hbr) as [_ htbr].
      unfold comp_branch_typings. constructor.
      - rw (ncc_sort _ _ _ _ _ _ n). exact htbr.
      - constructor. }
    refine (cert_representative_head (head_Case _ _ _ _ _ _ _ _ _ (ic_declared d) eq_refl) hcanonical, (ps; (hR, _))).
    eapply C.dn_neutral_case_irrel with (d := dc).
    - exact (IHh1 _ hdty.2.2.2.2.1).1.
    - exact (IHh2 _ hdty.2.2.2.2.2).1.
    - exact e.
    - exact hs.
    - exact hb.
    - exact (IHh3 (certification_ind_args (ic_declared d) hI)).
    - exact (IHh4 (typing_wf_local hp)).
    - exact (IHh5 _ hp).1.
    - exact (IHh6 hbt).
    - exact (IHh7 _ hProp hc). }
  1:{ intros T ht.
    destruct (certification_case_parts d n ht) as [hp [hc [hs [hb [hR hcanonical]]]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    pose proof (certification_irrelevant_ind_sort d e0 hI) as hProp.
    refine (cert_representative_head (head_Case _ _ _ _ _ _ _ _ _ d eq_refl) hcanonical, (ps; (hR, _))). eapply C.dn_neutral_case_empty.
    - exact d.
    - exact e.
    - exact e0.
    - exact hcanonical.
    - exact hc.
    - exact hs.
    - exact hb.
    - exact (IHh1 (certification_ind_args d hI)).
    - exact (IHh2 (typing_wf_local hp)).
    - exact (IHh3 _ hp).1.
    - exact (IHh4 _ hProp hc). }
  1:{ intros T ht.
    destruct (annotated_mkApps_head ht) as [U hhead].
    destruct (typing_fix_block hhead) as [hg [htys [hbods [hwf hobs]]]].
    pose proof (type_Fix Σ Γ mfix idx decl (typing_wf_local ht)
      hg e htys hbods hwf hobs) as hh.
    destruct (IHh3 _ _ ht hh
      (comp_principal_head wfΣ hSorts (head_Fix _ _ _ _ _ e) hh)
      (fun V hV => cumul_Refl typing Σ Γ Conv _ V hV)) as [htA hsp].
    destruct htA as [t' [ht' rest]].
    destruct (annotated_typing_boundary ht') as [s0 hA].
    refine ((t'; (ht', rest)), (s0; (hA, _))). eapply C.dn_neutral_fix.
    all: first [exact e | exact hA | exact hg | exact htys | exact hbods
      | exact hwf | exact hobs | exact (IHh1 _ ht)
      | exact (IHh2 (wf_local_fix_context (typing_wf_local ht) hbods) htys hbods)
      | exact hsp]. }
  1:{ intros T ht.
    destruct (IHh1 _ ht) as [htA [s1 [hA hn]]].
    destruct (computation_type_red_sound h2 hA) as [hA' hc].
    refine (cert_representative_red h2 htA, (s1; (hA', _))). eapply C.dn_neutral_red.
    - exact hn.
    - exact (IHh2 _ hA).
    - exact hA'. }
  1:{ intros h0 U ht hh hp Hh0. exact ((h; (hh, (hp, Hh0))), C.dn_spine_nil Σ Γ h T). }
  1:{ intros h0 U ht hh hp Hh0.
    change (typing Σ Γ (mkApps
      (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) h0 a.(aa_arg)) args) U) in ht.
    destruct (annotated_mkApps_head ht) as [V happ].
    destruct (inversion_App_parts happ) as [hj [hB [hf ha]]].
    destruct (annotated_typing_boundary hh) as [s0 sortedT].
    pose proof sortedT as hTs. pose proof (IHh1 _ sortedT).1 as hTcert.
    (* the walking head is typed at the product its incoming type reduces
       to, which is principal for it and so below the stored product *)
    destruct (computation_type_red_sound h6 hTs) as [hP' hcP].
    pose proof (hfP := type_Cumul Σ Γ _ _ _ _ hh hP' (cumul_of_conv hcP)).
    pose proof (hpP := cert_principal_red h6 hp).
    pose proof (hProd := type_Prod Σ Γ a.(aa_name) a.(aa_dom) a.(aa_cod)
      a.(aa_sdom) a.(aa_scod) hj hB).
    pose proof (cumul_typing wfΣ _ _ _ _ _ (Hh0 _ hf)).2 as hhP.
    destruct (hpP _ hhP) as [S0 [r [hPr [_ cP]]]].
    destruct (cert_product_components hPr hProd cP)
      as [ena [csA [csB [cA [hBA cB]]]]].
    destruct (inversion_tProd (wfΣ := wfΣ) hP') as [hj' hB'].
    pose proof (hA' := unlift_TypUniv hj').
    pose proof (ha' := type_Cumul Σ Γ _ _ _ _ ha hA'
      (cumul_of_conv (cumul_Sym typing Σ Γ Conv _ _ _ cA))).
    pose proof (type_App Σ Γ _ na' A' B' sA' sB' a.(aa_arg) hj' hB' hfP ha')
      as hc'.
    pose proof (Hc' := fun W hW => app_node_representative (wfΣ := wfΣ) (a := a.(aa_arg))
      ena csA csB cA hBA cB hPr hfP Hh0 W hW).
    destruct (IHh9 _ _ ht hc'
      (comp_principal_head wfΣ hSorts (head_App _ _ _ _ _ _ _ _ _) hc') Hc')
      as [hrep hsp].
    refine (hrep, _). eapply C.dn_spine_cons.
    all: first [exact hh | exact hj | exact (IHh2 _ (unlift_TypUniv hj)).1
      | exact (IHh3 _ hB).1 | exact (IHh4 _ (unlift_TypUniv hj) ha)
      | exact (IHh5 _ hTs) | exact ena | exact csA | exact csB | exact cA
      | exact hBA | exact cB | exact (IHh6 _ hP').1 | exact (IHh7 _ hA').1
      | exact (IHh8 _ hA' ha') | exact hsp | exact hTcert | assumption]. }
  1:{ intro hc. depelim hc. eapply C.dn_args_ass.
    - exact (IHh1 _ t).1.
    - exact (IHh2 _ t t0).
    - exact (IHh3 hc). }
  1:{ intro hc. depelim hc. apply C.dn_args_def. exact (IHh hc). }
  1:{ intro hw.
    destruct (All_local_env_tip hw) as [hw' hj].
    apply C.dn_context_assum.
    - exact (IHh1 hw').
    - exact (IHh2 _ (unlift_TypUniv hj)).1. }
  1:{ intro hw.
    destruct (All_local_env_tip hw) as [hw' hj].
    apply C.dn_context_def.
    - exact (IHh1 hw').
    - exact (IHh2 _ (unlift_TypUniv hj)).1.
    - exact (IHh3 _ (unlift_TypUniv hj) (unlift_TermTyp hj)). }
  1:{ intro hb. unfold comp_branch_typings in hb. depelim hb.
    destruct p0 as [hw [ht hT]].
    destruct (IHh2 _ hT) as [hcert _].
    eapply C.dn_branches_cons.
    - exact (IHh1 hw).
    - exact hcert.
    - exact (IHh3 _ hT ht).
    - exact (IHh4 hb). }
  1:{ intros hw htys hbods. depelim htys. depelim hbods.
    pose proof (unlift_TypUniv o) as hT.
    pose proof (weakening Σ Γ Ξ _ _ wfΣ hw hT) as hTl.
    eapply C.dn_mfix_cons.
    - exact (IHh1 _ hT).1.
    - exact (IHh2 _ hTl (unlift_TermTyp o0)).
    - exact (IHh3 hw htys hbods). }
Qed.
End Certification.
End ComputationalCertification.

Theorem computational_normal_certification
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
    (hSorts : SortClassAgreement Σ) (hNarrow : ConversionNarrowing Σ) :
  ComputationalNormalCertification Σ.
Proof.
  intros Γ t A n nA s ht hA hn.
  exact (ComputationalCertification.computational_derivation_certification
    wfΣ hInj hHeads hSorts hNarrow hn _ hA ht).
Qed.
