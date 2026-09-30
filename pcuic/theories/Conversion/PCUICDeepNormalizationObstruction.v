(* Distributed under the terms of the MIT license. *)
(** A checked obstruction to [DeepNormalizationIn].

    In the context [x : Prop; f : (X : Prop) -> (let Y : Type := Prop in Prop)],
    the application [f x] may store [(X : Prop) -> Prop] as its annotation:
    [type_Cumul] converts the declared product to this product.  In contrast,
    [dn_neutral_app] requires the inferred head type to equal the stored
    product.  Weak-head reduction cannot change a product's codomain.

    The example and impossibility proof below require only [wf Σ].  They
    identify a normalization-rule issue that must be repaired before using
    global normalization to obtain meaningful comparison completeness. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICLiftSubst PCUICCumulativitySpec PCUICGlobalEnv
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICWfUniverses
  PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section NeutralApplicationInversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition rel_inferred_red_property j : Type :=
  match j with
  | nj_neutral Γ (tRel i) _ A _ =>
      ∑ decl, nth_error Γ i = Some decl ×
        whred Σ Γ (lift0 (S i) decl.(decl_type)) A
  | _ => unit
  end.

Lemma normal_derivation_rel_inferred_red j (h : normal_derivation Σ j) :
  rel_inferred_red_property j.
Proof.
  induction h; cbn [rel_inferred_red_property] in *; try exact tt;
    try (destruct (mkApps (tFix mfix idx) args) eqn:em;
      cbn; try exact tt; exfalso;
      apply (f_equal head) in em; rw head_mkApps in em;
      cbn in em; discriminate em).
  - exists decl. split; [exact e|apply dn_red_refl].
  - destruct t; cbn in *; try exact tt.
    destruct IHh1 as [decl [he hr]].
    exists decl. split; [exact he|].
    unfold deep_red_type in h2. depelim h2.
    exact (whred_trans hr h2_1).
Qed.

Definition rel_app_head_property j : Type :=
  match j with
  | nj_neutral Γ t _ _ _ =>
      forall na sa sb A B i a,
        t = tApp na sa sb A B (tRel i) a ->
        ∑ nf S, deep_neutral Σ Γ (tRel i) nf (tProd na sa sb A B) S
  | _ => unit
  end.

Lemma normal_derivation_rel_app_head j (h : normal_derivation Σ j) :
  rel_app_head_property j.
Proof.
  induction h; cbn [rel_app_head_property] in *; try exact tt.
  all: intros naProbe saProbe sbProbe AProbe BProbe iProbe aProbe et; try discriminate et.
  - noconf et. exists nf, S. exact h2.
  - exfalso. apply (f_equal head) in et.
    rw head_mkApps in et. cbn in et. discriminate et.
  - exact (IHh1 _ _ _ _ _ _ _ et).
Qed.

End NeutralApplicationInversion.

Section AnnotationRequirement.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma rel_app_nostep {Γ na sa sb A B i a u} :
  option_map decl_body (nth_error Γ i) = Some None ->
  whred1 Σ Γ (tApp na sa sb A B (tRel i) a) u -> False.
Proof.
  intros he hs. unfold whred1 in hs. depelim hs; try head_absurd.
  depelim hs; try head_absurd.
  rw e in he. cbn in he. congruence.
Qed.

Lemma rel_app_red_refl {Γ na sa sb A B i a u} :
  option_map decl_body (nth_error Γ i) = Some None ->
  whred Σ Γ (tApp na sa sb A B (tRel i) a) u ->
  u = tApp na sa sb A B (tRel i) a.
Proof.
  intros he hr. unfold whred in hr. depelim hr; [reflexivity|].
  exfalso. exact (rel_app_nostep he hr1).
Qed.

Lemma normalized_rel_application_annotation
    {Γ i dn sd na0 sa0 sb0 A0 B0 na sa sb A B a n s} :
  nth_error Γ i = Some (vass dn sd (tProd na0 sa0 sb0 A0 B0)) ->
  deep_type Σ Γ (tApp na sa sb A B (tRel i) a) n s ->
  tProd na sa sb A B = lift0 (S i) (tProd na0 sa0 sb0 A0 B0).
Proof.
  intros hd h.
  assert (hrel : option_map decl_body (nth_error Γ i) = Some None).
  { rw hd. reflexivity. }
  destruct (deep_type_reduction_certificate Σ Γ _ _ _ h) as [t' [hr ht']].
  unfold deep_red_type in hr. depelim hr.
  pose proof (rel_app_red_refl hrel hr1) as et. subst t'.
  unfold deep_type_whnf in ht'. depelim ht'.
  destruct (normal_derivation_rel_app_head _ ht'2 _ _ _ _ _ _ _ eq_refl)
    as [nf [S0 hn]].
  destruct (normal_derivation_rel_inferred_red _ hn) as [decl [hd' r]].
  rw hd in hd'. noconf hd'. cbn in r.
  exact (red_from_value_former Γ
    (lift0 (Nat.succ i) (tProd na0 sa0 sb0 A0 B0))
    (tProd na sa sb A B) eq_refl r).
Qed.
End AnnotationRequirement.

Section ConvertedApplicationCounterexample.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition annotation_example_na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition annotation_example_U := Sort.super sProp.
Definition annotation_example_Z := tLetIn annotation_example_na (Sort.super annotation_example_U)
  (tSort sProp) (tSort annotation_example_U) (tSort sProp) (tSort annotation_example_U).
Definition annotation_example_P := tProd annotation_example_na annotation_example_U annotation_example_U (tSort sProp) annotation_example_Z.
Definition annotation_example_Q := tProd annotation_example_na annotation_example_U annotation_example_U (tSort sProp) (tSort sProp).
Definition annotation_example_PS := Sort.sort_of_product annotation_example_U annotation_example_U.

Lemma annotation_example_sort_U Γ : wf_local Σ Γ ->
  typing Σ Γ (tSort annotation_example_U) (tSort (Sort.super annotation_example_U)).
Proof.
  intro hw. apply type_Sort; [exact hw|].
  exact (typing_wf_sort wfΣ (type_Sort Σ Γ sProp hw I)).
Qed.

Lemma annotation_example_domain_judge Γ : wf_local Σ Γ ->
  lift_typing typing Σ Γ (j_vass_s annotation_example_na (tSort sProp) annotation_example_U).
Proof.
  intro hw. exact (tt, (annotation_example_U;
    (type_Sort Σ Γ sProp hw I, conj eq_refl eq_refl))).
Qed.

Lemma annotation_example_Z_conv Γ : wf_local Σ Γ ->
  cumulSpec0 typing Σ Γ Conv annotation_example_Z (tSort sProp) (tSort annotation_example_U).
Proof.
  intro hw.
  pose proof (type_Sort Σ Γ sProp hw I) as hp.
  pose proof (annotation_example_sort_U Γ hw) as hU.
  assert (hj : lift_typing typing Σ Γ
    (Judge (Some (tSort sProp)) (tSort annotation_example_U)
      (Some (Sort.super annotation_example_U)) (Some Relevant))).
  { exact (hp, (Sort.super annotation_example_U; (hU, conj eq_refl eq_refl))). }
  assert (hw' : wf_local Σ
    (Γ ,, vdef annotation_example_na (Sort.super annotation_example_U) (tSort sProp) (tSort annotation_example_U))).
  { constructor; assumption. }
  unfold annotation_example_Z. eapply cumul_zeta.
  - exact hj.
  - exact (type_Sort Σ _ sProp hw' I).
  - exact (annotation_example_sort_U _ hw').
Qed.

Lemma annotation_example_P_typing Γ : wf_local Σ Γ ->
  typing Σ Γ annotation_example_P (tSort annotation_example_PS).
Proof.
  intro hw. unfold annotation_example_P, annotation_example_PS.
  eapply type_Prod.
  - exact (annotation_example_domain_judge Γ hw).
  - exact (cumul_typing wfΣ _ _ _ _ _
      (annotation_example_Z_conv _ (localenv_cons_abs hw (annotation_example_domain_judge Γ hw)))).1.
Qed.

Lemma annotation_example_Q_typing Γ : wf_local Σ Γ ->
  typing Σ Γ annotation_example_Q (tSort annotation_example_PS).
Proof.
  intro hw. unfold annotation_example_Q, annotation_example_PS.
  eapply type_Prod.
  - exact (annotation_example_domain_judge Γ hw).
  - apply type_Sort; [|exact I].
    constructor; [exact hw|exact (annotation_example_domain_judge Γ hw)].
Qed.

Lemma annotation_example_PQ_conv Γ : wf_local Σ Γ ->
  cumulSpec0 typing Σ Γ Conv annotation_example_P annotation_example_Q (tSort annotation_example_PS).
Proof.
  intro hw. unfold annotation_example_P, annotation_example_Q, annotation_example_PS.
  eapply cumul_Prod.
  - reflexivity.
  - reflexivity.
  - exact (typing_wf_sort wfΣ (type_Sort Σ Γ sProp hw I)).
  - reflexivity.
  - exact (typing_wf_sort wfΣ (type_Sort Σ Γ sProp hw I)).
  - exact (annotation_example_domain_judge Γ hw).
  - apply cumul_Refl. exact (type_Sort Σ Γ sProp hw I).
  - apply annotation_example_Z_conv. constructor; [exact hw|exact (annotation_example_domain_judge Γ hw)].
Qed.

Definition annotation_example_Γ := [vass annotation_example_na annotation_example_U (tSort sProp);
  vass annotation_example_na annotation_example_PS annotation_example_P].
Definition annotation_example_app := tApp annotation_example_na annotation_example_U annotation_example_U
  (tSort sProp) (tSort sProp) (tRel 1) (tRel 0).

Lemma annotation_example_context_wf : wf_local Σ annotation_example_Γ.
Proof.
  assert (hw0 : wf_local Σ []) by constructor.
  assert (hj : lift_typing typing Σ [] (j_vass_s annotation_example_na annotation_example_P annotation_example_PS)).
  { exact (tt, (annotation_example_PS; (annotation_example_P_typing [] hw0, conj eq_refl eq_refl))). }
  unfold annotation_example_Γ. constructor.
  - constructor; assumption.
  - apply annotation_example_domain_judge. constructor; assumption.
Qed.

Lemma annotation_example_app_typing : typing Σ annotation_example_Γ annotation_example_app (tSort sProp).
Proof.
  pose proof annotation_example_context_wf as hw.
  assert (hf : typing Σ annotation_example_Γ (tRel 1) annotation_example_P).
  { exact (type_Rel Σ annotation_example_Γ 1 (vass annotation_example_na annotation_example_PS annotation_example_P) hw eq_refl). }
  assert (hx : typing Σ annotation_example_Γ (tRel 0) (tSort sProp)).
  { exact (type_Rel Σ annotation_example_Γ 0 (vass annotation_example_na annotation_example_U (tSort sProp)) hw eq_refl). }
  assert (hf' : typing Σ annotation_example_Γ (tRel 1) annotation_example_Q).
  { eapply type_Cumul; [exact hf|exact (annotation_example_Q_typing _ hw)|].
    exact (annotation_example_PQ_conv _ hw). }
  unfold annotation_example_app.
  eapply type_App.
  - exact (annotation_example_domain_judge _ hw).
  - apply type_Sort; [|exact I].
    constructor; [exact hw|exact (annotation_example_domain_judge _ hw)].
  - exact hf'.
  - exact hx.
Qed.

(** This application is typed at [Prop], but no deep normal form exists.
    The declared type of its head has a let in the codomain; its stored
    application annotation has the convertible codomain [Prop]. *)
Theorem converted_rel_application_not_normalizable n nA :
  deep_normal Σ annotation_example_Γ annotation_example_app n
    (tSort sProp) nA annotation_example_U -> False.
Proof.
  intro hn.
  pose proof (deep_normal_sort_type wfΣ hn) as hty.
  pose proof (normalized_rel_application_annotation
    (Γ := annotation_example_Γ) (i := 1)
    (dn := annotation_example_na) (sd := annotation_example_PS)
    (na0 := annotation_example_na) (sa0 := annotation_example_U)
    (sb0 := annotation_example_U)
    (A0 := tSort sProp) (B0 := annotation_example_Z)
    eq_refl hty) as e.
  cbn [annotation_example_app annotation_example_P annotation_example_Z] in e.
  discriminate e.
Qed.

(** No global normalization instance can satisfy the current rules in a
    well-formed environment.  This uses neither Property 1 nor comparison
    completeness.  It is a diagnostic, not a completeness proof. *)
Theorem deep_normalization_inconsistent (hNorm : DeepNormalizationIn Σ) : False.
Proof.
  pose proof annotation_example_app_typing as ht.
  pose proof (type_Sort Σ annotation_example_Γ sProp
    annotation_example_context_wf I) as hT.
  destruct (@deep_type_normalization_in cf Σ hNorm
    annotation_example_Γ annotation_example_app (tSort sProp)
    annotation_example_U ht hT) as [nT [n hn]].
  exact (converted_rel_application_not_normalizable n nT hn).
Qed.

End ConvertedApplicationCounterexample.
