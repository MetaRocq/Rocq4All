(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICNormalCertificate PCUICNormalSound
  PCUICNormalComplete PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalStructuralComplete
  PCUICNormalCumulativity PCUICNormalFormEquality PCUICNormalRenaming
  PCUICTypeCumulativity PCUICTypeCumulativityTransport PCUICWfUniverses.
From Stdlib Require Import ssreflect ssrbool.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** An inductive presentation of subtyping for the existing exact language.
    Unlike the certificate specification, these rules support induction over
    substitutions which create new reductions. The equivalence below is
    proved, rather than assumed. This does not extend [typing]. *)
Inductive type_cumul_rules {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : context -> term -> term -> Prop :=
| tcr_conv Γ A B s :
    cumulSpec0 typing Σ Γ Conv A B (tSort s) -> type_cumul_rules Σ Γ A B
| tcr_sort Γ s t :
    wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ t -> leq_sort Σ s t ->
    type_cumul_rules Σ Γ (tSort s) (tSort t)
| tcr_prod Γ na na' A A' B B' sa sa' sb sb' :
    lift_typing typing Σ Γ (j_vass_s na A sa) ->
    lift_typing typing Σ Γ (j_vass_s na' A' sa') ->
    typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
    typing Σ (Γ ,, vass na' sa' A') B' (tSort sb') ->
    eq_binder_annot na na' ->
    cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ->
    type_cumul_rules Σ (Γ ,, vass na sa A) B B' ->
    type_cumul_rules Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B')
| tcr_trans Γ A B C :
    type_cumul_rules Σ Γ A B -> type_cumul_rules Σ Γ B C ->
    type_cumul_rules Σ Γ A C.

Section Rules.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
  (heads : DeclarativeComparisonInjectivity Σ).

Theorem type_cumul_rules_sound {Γ A B} : type_cumul_rules Σ Γ A B -> type_cumul Σ Γ A B.
Proof.
  intro h. induction h.
  - eapply type_cumul_conversion; eassumption.
  - now apply type_cumul_sort.
  - eapply type_cumul_prod_congr; eassumption.
  - eapply type_cumul_trans; eassumption.
Qed.

Local Lemma type_cumul_rules_equal {Γ A B n m s t}
    (left : deep_type Σ Γ A n s) (right : deep_type Σ Γ B m t) :
  normal_form_eqb Σ n m = true -> type_cumul_rules Σ Γ A B.
Proof.
  intro equal. eapply tcr_conv.
  exact (normal_derivation_comparison_sound wfΣ _ left Γ Γ A B m s t
    (normal_ctx_bridge_refl (typing_wf_local (deep_type_has_type Σ _ _ _ _ left)))
    left right equal).
Qed.

Lemma type_cumul_rules_of_forms n : forall Γ A B m s t,
    deep_type Σ Γ A n s -> deep_type Σ Γ B m t ->
    normal_form_leqb Σ n m = true -> type_cumul_rules Σ Γ A B.
Proof.
  induction n; intros Γ A B m S T left right ordered;
    try solve [eapply type_cumul_rules_equal; eassumption].
  - destruct m; cbn [normal_form_leqb normal_form_eqb] in ordered; try discriminate.
    destruct (deep_type_reduction_certificate Σ _ _ _ _ left) as [X [redX headX]].
    destruct (deep_type_reduction_certificate Σ _ _ _ _ right) as [Y [redY headY]].
    pose proof (deep_type_whnf_sort_source headX) as ->.
    pose proof (deep_type_whnf_sort_source headY) as ->.
    destruct (normal_derivation_atom_sound wfΣ _ redX) as [typed cx].
    destruct (normal_derivation_atom_sound wfΣ _ redY) as [typed' cy].
    eapply tcr_trans; [eapply tcr_conv; exact cx|].
    eapply tcr_trans; [|eapply tcr_conv; apply cumul_Sym; exact cy].
    apply tcr_sort.
    + exact (typing_wf_local typed).
    + exact (typing_sort_wf wfΣ (normal_derivation_type_sorting Σ _ headX)).
    + exact (typing_sort_wf wfΣ (normal_derivation_type_sorting Σ _ headY)).
    + now apply normal_sort_leqb_spec.
  - destruct m; cbn [normal_form_leqb normal_form_eqb] in ordered; try discriminate.
    apply andb_true_iff in ordered as [ordered bodies].
    apply andb_true_iff in ordered as [ordered domains].
    apply andb_true_iff in ordered as [ordered bodySorts].
    apply andb_true_iff in ordered as [relevance domainSorts].
    destruct (deep_type_reduction_certificate Σ _ _ _ _ left) as [X [redX headX]].
    destruct (deep_type_reduction_certificate Σ _ _ _ _ right) as [Y [redY headY]].
    destruct (deep_type_whnf_product_inv _ _ _ _ _ _ _ _ headX)
      as [na [a [b [node [rel [typed [sorts [ca cb]]]]]]]]. subst X.
    destruct (deep_type_whnf_product_inv _ _ _ _ _ _ _ _ headY)
      as [na' [a' [b' [node' [rel' [typed' [sorts' [ca' cb']]]]]]]]. subst Y.
    destruct (normal_derivation_atom_sound wfΣ _ redX) as [ta cx].
    destruct (normal_derivation_atom_sound wfΣ _ redY) as [tb cy].
    assert (binders : eq_binder_annot na na').
    { unfold eq_binder_annot. rw rel rel'. now apply eqb_eq in relevance. }
    pose proof (normal_ctx_bridge_refl (typing_wf_local ta)) as base.
    pose proof (normal_derivation_comparison_sound wfΣ _ ca _ _ _ _ _ _ _ base ca ca' domains) as convDom.
    pose proof (normal_ctx_bridge_vass wfΣ base
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ cb))
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ cb'))
      binders convDom domainSorts) as bridge.
    destruct (comparison_type_normalization wfΣ normalizes
      (normal_ctx_bridge_typing wfΣ bridge (deep_type_has_type Σ _ _ _ _ cb')))
      as [b0 cb0].
    pose proof (type_normal_forms_context wfΣ normalizes injective heads bridge cb0 cb') as equalBody.
    eapply tcr_trans; [eapply tcr_conv; exact cx|].
    eapply tcr_trans; [|eapply tcr_conv; apply cumul_Sym; exact cy].
    eapply tcr_prod.
    + exact (prod_binder_judgement typed).
    + exact (prod_binder_judgement typed').
    + exact (deep_type_has_type Σ _ _ _ _ cb).
    + exact (deep_type_has_type Σ _ _ _ _ cb').
    + exact binders.
    + exact convDom.
    + eapply IHn2; [exact cb|exact cb0|].
      rw (normal_form_leqb_compat Σ _ _ _ _ (normal_form_eqb_refl Σ _) equalBody).
      exact bodies.
Qed.

Theorem type_cumul_rules_complete {Γ A B} : type_cumul Σ Γ A B -> type_cumul_rules Σ Γ A B.
Proof. intros [n m s t left right ordered]. exact (type_cumul_rules_of_forms n _ _ _ _ _ _ left right ordered). Qed.

Theorem type_cumul_rules_iff {Γ A B} : type_cumul_rules Σ Γ A B <-> type_cumul Σ Γ A B.
Proof. split; [apply type_cumul_rules_sound|apply type_cumul_rules_complete]. Qed.
End Rules.
