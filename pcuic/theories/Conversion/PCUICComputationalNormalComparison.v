(* Distributed under the terms of the MIT license. *)
(** * Comparison soundness for the computational relation

    [PCUICNormalSound] proves comparison soundness for the CERTIFICATE
    relation, and reads every typing its conversions need off the certificates
    themselves.  The computational relation of [PCUICDeepNormal] carries no
    typing, and no map connects the two relations in either direction, so it
    needs a comparison soundness of its own.  The shape is the one the
    reduction layer of [PCUICComputationalNormalSound] already uses: typing is
    a HYPOTHESIS of each statement, and is propagated by inversion at each
    node.

    What is proved here is the type level of that development, namely the
    reduction bridge, which is where the two relations genuinely differ, and
    the sort and product nodes.  The architecture is the certificate one: a
    property per judgement indexed by the normal FORM, one step theorem per
    node, and a recursion on the form that glues them.  The term and neutral
    levels are the remaining work.

    The cores of the certificate development that build a conversion out of
    component conversions and typings are reused rather than copied, since they
    are relation-independent.  The two that were not,
    [normal_product_components_conv] and
    [normal_product_comparison_from_components], took a certificate derivation
    only in order to read a typing off it, and now take that typing instead, so
    both developments call them. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEquality PCUICAstUtils PCUICCases
  PCUICWfUniverses PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
  PCUICConversionChain PCUICEndpointTyping PCUICClosedTyp PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv
  PCUICDeepNormal PCUICNormalFormEquality PCUICNormalSound
  PCUICNormalInjectivity PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ComputationalComparison.
Import ComputationalSoundness.

Section Comparison.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (hInj : Property1 Σ).
Context (hGuard : IrrelevantIotaGuardConversion Σ)
  (hProj : ProjectedFieldRetyping Σ).

(** ** The properties, indexed by the form

    They differ from their certificate counterparts in exactly one way: what
    the certificate reads off a derivation, the typing of each side and of each
    side's type, is a hypothesis here.  The contexts are related by the
    certificate development's bridge, which is relation-independent: comparing
    two products compares their codomains in two DIFFERENT extended
    contexts. *)
Definition CompTypeComparisonAt (n : normal_form) : Type :=
  forall Γ Δ A B m S S',
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
    typing Σ Γ A (tSort S) -> typing Σ Δ B (tSort S') ->
    normal_form_eqb Σ n m = true ->
    cumulSpec0 typing Σ Γ Conv A B (tSort S).

Definition CompNormalComparisonAt (n : normal_form) : Type :=
  forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
    typing Σ Γ A (tSort s) -> typing Σ Δ B (tSort s') ->
    typing Σ Γ t A -> typing Σ Δ u B ->
    normal_form_eqb Σ n m = true ->
    typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.

Definition CompNeutralComparisonAt (n : normal_form) : Type :=
  forall Γ Δ t u A B s s' m,
    normal_ctx_bridge Σ Γ Δ ->
    deep_neutral Σ Γ t n A s -> deep_neutral Σ Δ u m B s' ->
    typing Σ Γ A (tSort s) -> typing Σ Δ B (tSort s') ->
    typing Σ Γ t A -> typing Σ Δ u B ->
    normal_form_eqb Σ n m = true ->
    cumulSpec0 typing Σ Γ Conv t u A.

(** ** What the relation says about its own forms

    The two per-judgement readings the type level needs.  The judgement TYPE of
    the computational relation is not the certificate one, so the properties are
    restated here even though the forms they speak about are shared; what is
    reused is [neutral_nf], which is a function on forms. *)
Definition comp_neutral_nf_property (j : normalization_judgment) : Type :=
  match j with nj_neutral _ _ n _ _ => neutral_nf n = true | _ => unit end.

Lemma normal_derivation_comp_neutral_nf {j} (h : normal_derivation Σ j) :
  comp_neutral_nf_property j.
Proof. induction h; cbn [comp_neutral_nf_property neutral_nf] in *; auto. Qed.

Definition comp_sort_index_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ (nfSort s) si | nj_type_whnf _ _ (nfSort s) si =>
      normal_sort_eqb Σ si (Sort.super s) = true
  | _ => unit
  end.

Lemma normal_derivation_comp_sort_index {j} (h : normal_derivation Σ j) :
  comp_sort_index_property j.
Proof.
  induction h; cbn [comp_sort_index_property] in *; try exact tt;
    try assumption.
  all: try (destruct nA; cbn in *; try exact tt;
    exfalso;
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf;
      cbn [comp_neutral_nf_property neutral_nf] in hf; discriminate hf
    end).
Qed.

(** ** Inverting the relation's type judgements

    None of these produce a typing, which is the whole difference with the
    certificate inversions: a computational node stores no typing premise. *)
Lemma comp_deep_type_split {Γ A n S} :
  deep_type Σ Γ A n S ->
  ∑ A', deep_red_type Σ Γ A A' S × deep_type_whnf Σ Γ A' n S.
Proof.
  intro h. unfold deep_type in h. depelim h.
  exists A'. split; assumption.
Qed.

Lemma comp_deep_type_whnf_product_inv {Γ T r sa sb nA nB S} :
  deep_type_whnf Σ Γ T (nfProd r sa sb nA nB) S ->
  ∑ na A B,
    T = tProd na sa sb A B ×
    na.(binder_relevance) = r ×
    normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ×
    deep_type Σ Γ A nA sa ×
    deep_type Σ (Γ ,, vass na sa A) B nB sb.
Proof.
  intro h. unfold deep_type_whnf in h.
  depelim h; try discriminate.
  - injection H as hr hsa hsb hnA hnB.
    subst sa sb nA nB.
    exists na, A, B. repeat split; try reflexivity; try eassumption;
      congruence.
  - exfalso.
    match goal with
    | hn : normal_derivation _ (nj_neutral _ _ (nfProd _ _ _ _ _) _ _) |- _ =>
      pose proof (normal_derivation_comp_neutral_nf hn) as hf
    end.
    cbn [comp_neutral_nf_property neutral_nf] in hf. discriminate hf.
Qed.

Lemma comp_deep_type_whnf_neutral_inv {Γ T n S} :
  neutral_nf n = true ->
  deep_type_whnf Σ Γ T n S ->
  ∑ s' U,
    deep_neutral Σ Γ T n (tSort s') U ×
    normal_sort_eqb Σ S s' = true.
Proof.
  intros hn h. unfold deep_type_whnf in h.
  depelim h; cbn [neutral_nf] in hn; try discriminate hn.
  exists s', S0. split; assumption.
Qed.

(** ** The reduction bridge

    A reduction of the computational relation is sound for conversion once the
    reduct's typing is available, which is what the layer below supplies, and
    the residual premises of the eliminators are properties of the
    environment. *)
Lemma comp_deep_red_type_conv {Γ A A' S T} :
  deep_red_type Σ Γ A A' S -> typing Σ Γ A T ->
  typing Σ Γ A' T × cumulSpec0 typing Σ Γ Conv A A' T.
Proof.
  intro h. unfold deep_red_type in h. depelim h. intro ht.
  match goal with
  | hr : normal_derivation _ (nj_red _ _ _) |- _ =>
    exact (whred_comparison_sound wfΣ hInj hGuard hProj hr ht)
  end.
Qed.

(** The step every type node begins with: both sides are reduced to their
    weak-head representatives, the two representatives are compared at the
    left sort, and the two reductions close the triangle.  The certificate
    development reads the typings of the representatives off the derivations;
    here they come from the reductions. *)
Lemma comp_type_reduction_step {Γ Δ A A' B n m S S'} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_red_type Σ Γ A A' S ->
  deep_type_whnf Σ Γ A' n S ->
  deep_type Σ Δ B m S' ->
  typing Σ Γ A (tSort S) ->
  typing Σ Δ B (tSort S') ->
  normal_form_eqb Σ n m = true ->
  (forall Δ0 X p R, normal_ctx_bridge Σ Γ Δ0 ->
    deep_type_whnf Σ Δ0 X p R -> typing Σ Δ0 X (tSort R) ->
    normal_form_eqb Σ n p = true ->
    cumulSpec0 typing Σ Γ Conv A' X (tSort S)) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hRed hA' hB htA htB e hWhnf.
  destruct (comp_deep_type_split hB) as [B' [hRedB hB'whnf]].
  destruct (comp_deep_red_type_conv hRedB htB) as [htB' cBB'].
  pose proof (hWhnf Δ B' m S' hm hB'whnf htB' e) as cA'B'.
  destruct (comp_deep_red_type_conv hRed htA) as [htA' cAA'].
  pose proof (normal_ctx_bridge_cumul wfΣ hm cBB') as cBB'Γ.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cA'B').2 as htB'Γ.
  assert (cB'B : cumulSpec0 typing Σ Γ Conv B' B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort wfΣ htB'Γ cB'B) as cB'Br.
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cAA'|].
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cA'B'|
    exact cB'Br].
Qed.

(** ** The sort node

    Both sides reduce to a sort, and the two sorts are compared by the form
    equality.  The trace to the atomic endpoint is the reduction layer's, with
    its residual premises discharged from the environment. *)
Lemma comp_type_sort_comparison {a} : CompTypeComparisonAt (nfSort a).
Proof.
  intros Γ Δ A B m S S' hm hA hB htA htB e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  pose proof (normal_derivation_comp_sort_index hA) as eA.
  pose proof (normal_derivation_comp_sort_index hB) as eB.
  cbn [comp_sort_index_property] in eA, eB.
  assert (eSuper : normal_sort_eqb Σ (Sort.super a) (Sort.super s) = true).
  { apply normal_sort_eqb_spec, compare_sort_super'.
    now apply normal_sort_eqb_spec. }
  assert (eSS' : normal_sort_eqb Σ S S' = true).
  { eapply normal_sort_eqb_trans; [exact eA|].
    eapply normal_sort_eqb_trans; [exact eSuper|].
    now apply normal_sort_eqb_sym. }
  pose proof (deep_type_atomic_trace_sound wfΣ hInj hA
    (normal_derivation_reduction_check hGuard hProj hA) htA eq_refl) as ca.
  pose proof (deep_type_atomic_trace_sound wfΣ hInj hB
    (normal_derivation_reduction_check hGuard hProj hB) htB eq_refl) as cb.
  pose proof (cumul_typing wfΣ _ _ _ _ _ ca).2 as ha.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cb).2 as hb.
  pose proof (normal_ctx_bridge_typing wfΣ hm hb) as hbΓ.
  pose proof (normal_ctx_bridge_cumul wfΣ hm cb) as cbΓ.
  pose proof (typing_wf_sort wfΣ ha) as wS.
  pose proof (typing_wf_sort wfΣ hbΓ) as wS'.
  pose proof (typing_retype_sort_eqb wfΣ wS eSS' hbΓ) as hb'.
  pose proof (normal_atoms_eqb_sound wfΣ Γ (nfSort a) (nfSort s)
    (tSort a) (tSort s) (tSort S) ha hb' eq_refl eq_refl e) as cab.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact cab|].
  apply cumul_Sym.
  exact (conv_retype_sort_eqb (typing_wf_local hbΓ) wS wS' eSS' cbΓ).
Qed.

(** ** The product node

    The two representatives are products.  Their binder annotations and stored
    sorts are compared by the form equality, their domains by the domain's own
    property, and their codomains by the codomain's, in the two contexts the
    bridge relates.  Every typing the product congruence needs is read off the
    left representative's typing. *)
Lemma comp_type_product_whnf_step {Γ Δ na sA sB A B S nA nB T r sa sb mA mB S'} :
  normal_ctx_bridge Σ Γ Δ ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  deep_type Σ Γ A nA sA ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  deep_type_whnf Σ Δ T (nfProd r sa sb mA mB) S' ->
  typing Σ Δ T (tSort S') ->
  normal_form_eqb Σ (nfProd na.(binder_relevance) sA sB nA nB)
    (nfProd r sa sb mA mB) = true ->
  CompTypeComparisonAt nA ->
  CompTypeComparisonAt nB ->
  cumulSpec0 typing Σ Γ Conv (tProd na sA sB A B) T (tSort S).
Proof.
  intros hm hLeft hA hB eS hRight htRight e hDom hCod.
  destruct (comp_deep_type_whnf_product_inv hRight)
    as [na' [A' [B' [-> [er [eS' [hA' hB']]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eB].
  apply andb_true_iff in e0 as [e1 eA].
  apply andb_true_iff in e1 as [e2 eSB].
  apply andb_true_iff in e2 as [eRel eSA].
  apply eqb_eq in eRel.
  (* the left product's own parts, read off its typing *)
  pose proof (inversion_Prod_codom hLeft) as hBty.
  pose proof (All_local_env_tip (typing_wf_local hBty)).2 as hj.
  (* the right product's parts, read off its typing *)
  pose proof (inversion_Prod_codom htRight) as hB'ty.
  pose proof (All_local_env_tip (typing_wf_local hB'ty)).2 as hj'.
  pose proof (hDom Γ Δ A A' mA sA sa hm hA hA' (ept_vass_typ hj)
    (ept_vass_typ hj') eA) as cA.
  assert (eRel' : eq_binder_annot na na').
  { unfold eq_binder_annot. congruence. }
  pose proof (normal_ctx_bridge_vass wfΣ hm (typing_wf_local hBty)
    (typing_wf_local hB'ty) eRel' cA eSA) as hm'.
  pose proof (hCod _ _ B B' mB sB sb hm' hB hB' hBty hB'ty eB) as cB.
  pose proof (normal_ctx_bridge_typing wfΣ hm htRight) as hRightΓ.
  exact (normal_product_comparison_from_components wfΣ hj hLeft hRightΓ hBty
    eRel' cA cB eSA eSB eS eS').
Qed.

Theorem comp_type_product_comparison {r sa sb nA nB} :
  CompTypeComparisonAt nA -> CompTypeComparisonAt nB ->
  CompTypeComparisonAt (nfProd r sa sb nA nB).
Proof.
  intros hDom hCod Γ Δ A B m S S' hm hA hB htA htB e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate e.
  destruct (comp_deep_type_split hA) as [A' [hRed hA'whnf]].
  destruct (comp_deep_red_type_conv hRed htA) as [htA' _].
  destruct (comp_deep_type_whnf_product_inv hA'whnf)
    as [na [Dom [Cod [eA' [er [eS [hDomN hCodN]]]]]]].
  subst A'.
  eapply (comp_type_reduction_step hm hRed hA'whnf hB htA htB e).
  intros Δ0 X p R hm0 hX htX ep.
  destruct p; cbn [normal_form_eqb] in ep; try discriminate ep.
  eapply (comp_type_product_whnf_step hm0 htA' hDomN hCodN eS hX htX);
    [|exact hDom|exact hCod].
  rw er. exact ep.
Qed.

End Comparison.
End ComputationalComparison.

Print Assumptions ComputationalComparison.comp_type_sort_comparison.
Print Assumptions ComputationalComparison.comp_type_product_comparison.
