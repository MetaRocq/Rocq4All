(* Distributed under the terms of the MIT license. *)
(** * Completeness of the deep type comparison, at the weak head layer

    [PCUICNormal.deep_type_comparison_complete_of_whnf] reduces
    [DeepTypeComparisonComplete] to types that are already weak head normal.
    This file discharges two of the four shapes that layer splits into,
    reading the componentwise data off [DeepTypeCtorInjStatement]:

    - the SORT shape, where the agreement hands over [compare_sort Sigma Conv]
      and the comparator is [eq_sort] modulo the ambient constraints;
    - the PRODUCT shape, where the agreement hands over a conversion of the
      domains and one of the codomains under the LEFT binder, and moving the
      right-hand codomain's normalization derivation under that binder is
      [PCUICNormal.deep_type_ctx].

    The other two shapes travel as named hypotheses. The applied-inductive
    one is a mutual induction between [conv_spine] and [nj_spine]; the
    neutral one needs an inversion principle for a conversion between two
    neutrals, which is [SpecImpliesAlgoTypeStatement] (O8) in deep clothing
    and has no shortcut. Nothing here is admitted.

    ** Why the statement is proved at three independent sorts

    [DeepTypeCtorInjStatement] already sorts its two subjects independently
    and concludes from a conversion at a third sort, and it has to: the
    product shape's domains are normalized at sorts the agreement knows
    nothing about. So the induction below quantifies the right-hand sort and
    the conversion's sort separately from the left-hand one, and
    [DeepTypeComparisonComplete], which fixes all three, is the instance. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICGlobalEnv PCUICContextConversionTyp
  PCUICCumulTyping PCUICOpenStatements
  PCUICNormal PCUICNormalSound PCUICNormalInjectivity PCUICNormalFormEquality.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(* ========================================================================== *)
(** * The two shapes that are not discharged here                             *)
(* ========================================================================== *)

(** The applied-inductive shape. [dtca_Ind] gives equality of the inductive,
    a universe-instance comparison and a [conv_spine] on the arguments; the
    comparator asks for the same three, with the spine compared through
    [nj_spine]. Relating the two is a mutual induction over the spine
    judgments, which this file does not carry out. *)
Definition DeepTypeCompleteInd {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ i u args B nA nB s s' S,
    deep_type_whnf Σ Γ (mkApps (tInd i u) args) nA s ->
    deep_type_whnf Σ Γ B nB s' -> whnf Σ Γ B ->
    cumulSpec0 typing Σ Γ Conv (mkApps (tInd i u) args) B (tSort S) ->
    normal_form_eqb Σ nA nB = true.

(** The neutral shape. [dtca_ne] gives only that both sides are neutral and
    convertible; descending into the spine needs an inversion principle for a
    conversion between neutrals. *)
Definition DeepTypeCompleteNe {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A B nA nB s s' S,
    deep_type_whnf Σ Γ A nA s -> deep_type_whnf Σ Γ B nB s' ->
    whne Σ Γ A -> whnf Σ Γ B ->
    cumulSpec0 typing Σ Γ Conv A B (tSort S) ->
    normal_form_eqb Σ nA nB = true.

(** The SORTING LEVELS have to be brought together, and nothing in the deep
    layer does that.  Three of them meet in the product shape: the left
    domain is normalized at one sort, the right domain at another, and
    [dtca_Prod] relates them at a third, which is why
    [DeepTypeCtorInjStatement] itself already sorts its two subjects
    independently.  Composing the reduction decorations then needs a
    conversion between two types to be re-indexed to any sort the left side
    inhabits.  This is uniqueness of the sort a type lives at, read as a
    re-indexing principle; it is a statement about the SPECIFICATION, not
    about normalization, which is why it travels separately. *)
Definition DeepTypeSortAlign {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u s s',
    typing Σ Γ t (tSort s) ->
    cumulSpec0 typing Σ Γ Conv t u (tSort s') ->
    cumulSpec0 typing Σ Γ Conv t u (tSort s).

Section Complete.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : cumul_typing_gaps Σ).
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (hAlign : DeepTypeSortAlign Σ).
Context (hInd : DeepTypeCompleteInd Σ).
Context (hNe : DeepTypeCompleteNe Σ).

(** The comparator's sort test is [eq_sort] modulo the ambient constraints,
    which is what [compare_sort] at [Conv] is. *)
Lemma normal_sort_eqb_of_compare {s s'} :
  compare_sort Σ Conv s s' -> normal_sort_eqb Σ s s' = true.
Proof using Type. intro h. now apply normal_sort_eqb_spec. Qed.

(** The context move the product shape needs: the two codomains live under
    DIFFERENT binders, and [dtca_Prod] relates the domains and the binder
    annotations, which is exactly what makes the two contexts cumulative.
    This is the raw [cumul_ctx] behind [PCUICAlgoConvCtx.conv_ctx_vass],
    stated here because this file is below that one. *)
Lemma cumul_ctx_vass_conv {Γ} {na na' : aname} {A A' s} :
  wf_local Σ Γ -> eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) -> Σ ;;; Γ |- A' : tSort s ->
  cumul_ctx Σ (Γ ,, vass na A) (Γ ,, vass na' A').
Proof using Type.
  intros w hna hcum hA'.
  constructor; [now apply cumul_ctx_pb_refl|].
  eapply all_decls_alpha_vass; [exact hna|].
  split; [eapply cumulSpec0_change_pb; exact hcum|exact hA'].
Qed.

(* ========================================================================== *)
(** * The induction                                                           *)
(* ========================================================================== *)

(** The motive: at a type judgment, the normal form is determined by the type
    up to conversion, with the right-hand sorting and the conversion's sort
    left free. Outside the two type judgments it says nothing. *)
Definition complete_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type Γ A nA _ =>
      forall B nB s' S, deep_type Σ Γ B nB s' ->
        cumulSpec0 typing Σ Γ Conv A B (tSort S) ->
        normal_form_eqb Σ nA nB = true
  | nj_type_whnf Γ A nA _ =>
      forall B nB s' S, deep_type_whnf Σ Γ B nB s' ->
        whnf Σ Γ A -> whnf Σ Γ B ->
        cumulSpec0 typing Σ Γ Conv A B (tSort S) ->
        normal_form_eqb Σ nA nB = true
  | _ => unit
  end.

Lemma normal_derivation_complete {j} (h : normal_derivation Σ j) :
  complete_property j.
Proof using wfΣ gaps hInj hAlign hInd hNe.
  (* The shapes that cannot meet: a sort is not a product, neither is an
     applied inductive, and none of the three is neutral. *)
  Local Ltac bad :=
    solve [ exfalso;
            first
              [ solve [now eapply deep_whne_not_sort]
              | solve [now eapply deep_whne_not_product]
              | match goal with
                | H : _ = _ |- _ =>
                    solve [ destruct (mkApps_nisApp H eq_refl) as [eh _];
                            discriminate eh
                          | destruct (mkApps_nisApp (eq_sym H) eq_refl) as [eh _];
                            discriminate eh ]
                end ] ].
  induction h; cbn [complete_property] in *; try exact tt.

  (* --- dn_type_red: the reduction phase.  Both sides carry a conversion to
         their own weak head reduct as a decoration, so the two reducts are
         convertible as soon as the two sources are; the three sorts are
         brought to one by [hAlign].  Neither reduction sequence is looked
         at, which is what keeps [dn_iota_irrel] out of the way. ---------- *)
  - intros B nB s' S hB hconv.
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A B (tSort S) hconv)
      as [hAS hBS].
    unfold deep_type in hB. depelim hB.
    depelim h1. depelim hB1.
    eapply IHh2; [exact hB2|exact h1_2|exact hB1_2|].
    eapply cumul_Trans; [exact (PCUICClosedTyp.typing_closed_context hAS)| |].
    + exact (cumul_Sym typing Σ Γ Conv A A' (tSort S)
               (hAlign Γ A A' S s hAS c)).
    + eapply cumul_Trans;
        [exact (PCUICClosedTyp.typing_closed_context hAS)|exact hconv|].
      exact (hAlign Γ B A'0 S s' hBS c0).

  (* --- dn_type_sort: the agreement hands over [compare_sort Sigma Conv],
         which is exactly what the comparator's sort test is. ------------- *)
  - intros B nB s' S0 hB wA wB hconv.
    pose proof (hBS := normal_derivation_type_sorting Σ _ hB). cbn in hBS.
    pose proof (ag := hInj Γ Conv (tSort s) B S s' S0 wA wB t hBS hconv).
    depelim ag; try bad.
    unfold deep_type_whnf in hB. depelim hB; try bad.
    cbn. exact (normal_sort_eqb_of_compare c).

  (* --- dn_type_prod: the agreement hands over a conversion of the domains
         and one of the codomains under the LEFT binder, so the right
         codomain's derivation is moved under that binder by
         [deep_type_ctx], the two contexts being cumulative because the
         domains are convertible and the binder annotations agree. -------- *)
  - intros B0 nB0 s'0 S0 hB0 wA wB0 hconv.
    pose proof (hB0S := normal_derivation_type_sorting Σ _ hB0). cbn in hB0S.
    pose proof (ag := hInj Γ Conv (tProd na A B) B0 S s'0 S0 wA wB0 t hB0S hconv).
    depelim ag; try bad.
    unfold deep_type_whnf in hB0. depelim hB0; try bad.
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A A' (tSort sA) c)
      as [hAsA hA'sA].
    pose proof (wfext := typing_wf_local (normal_derivation_type_sorting Σ _ h2)).
    pose proof (hcc := cumul_ctx_vass_conv (typing_wf_local t) e c hA'sA).
    assert (hbb : ctx_bodies_eq (Γ ,, vass na A) (Γ ,, vass na' A'))
      by (apply ctx_bodies_eq_snoc; [apply ctx_bodies_eq_refl|reflexivity]).
    cbn. repeat (apply andb_true_iff; split).
    + unfold eq_binder_annot in e. rewrite e. apply eqb_refl.
    + eapply IHh1; [eassumption|exact c].
    + eapply IHh2; [|exact c0].
      eapply deep_type_ctx; [exact hcc|exact wfext|exact hbb|eassumption].

  (* --- dn_type_ind and dn_type_neutral: the two shapes this file parks. - *)
  - intros B nB s' S0 hB wA wB hconv.
    exact (hInd Γ i u args B (nfInd i (normal_instance u) ns) nB S s' S0
             (dn_type_ind Σ Γ i u args mdecl idecl s S ns d t h) hB wB hconv).
  - intros B nB s' S0 hB wA wB hconv.
    exact (hNe Γ A B nA nB s s' S0
             (dn_type_neutral Σ Γ A nA s t h1 h2) hB h1 wB hconv).
Qed.
(** The two statements the clients meet.  The [nj_type] projection already
    covers the reduction phase, so the whnf restriction is not needed here;
    [PCUICNormal.deep_type_comparison_complete_of_whnf] remains the standalone
    account of why that phase is free. *)
Theorem deep_type_comparison_complete_of_shapes : DeepTypeComparisonComplete Σ.
Proof using wfΣ gaps hInj hAlign hInd hNe.
  intros Γ A B nA nB s hA hB hconv.
  exact (normal_derivation_complete hA B nB s s hB hconv).
Qed.

Theorem deep_type_comparison_complete_whnf_of_shapes :
  DeepTypeComparisonCompleteWhnf Σ.
Proof using wfΣ gaps hInj hAlign hInd hNe.
  intros Γ A B nA nB s hA hB wA wB hconv.
  exact (normal_derivation_complete hA B nB s s hB wA wB hconv).
Qed.

End Complete.
