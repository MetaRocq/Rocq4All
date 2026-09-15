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

    The applied-inductive shape is the head, the universe instance and the
    argument spine, the last by an induction on the ARGUMENT LIST that leaves
    the three telescopes involved unrelated. The neutral shape needs no
    comparison principle of its own: a neutral TYPE is a neutral TERM at a
    sort, and the two eta side conditions of [dn_normal_neutral] are vacuous
    there.

    So all four shapes are discharged, and what is left is one statement, at
    the TERM layer: [DeepNormalComplete]. Both the argument spine and the
    neutral shape need it, which is the same obstruction seen twice, and it
    is where the neutral inversion that is (O8) in deep clothing actually
    lives. Nothing here is admitted.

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
  PCUICCumulTyping PCUICOpenStatements PCUICAlgoConv
  PCUICValidity PCUICValidityFull
  PCUICNormalLegacy
  PCUICNormal PCUICNormalSound PCUICNormalHeadSound PCUICNormalReduction
  PCUICNormalInjectivity PCUICNormalFormEquality.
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
(** Completeness at the TERM layer, which the argument spine of an applied
    inductive needs: the arguments are arbitrary terms, so comparing their
    normal forms is not a statement about types at all. The two subjects are
    normalized at their own types and the conversion is at a third, for the
    same reason the type-level statement leaves its three sorts free. *)
Definition DeepNormalComplete {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u n m A nA B nB s s' C,
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m B nB s' ->
    cumulSpec0 typing Σ Γ Conv t u C ->
    normal_form_eqb Σ n m = true.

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
    conversion to be re-indexed to a type the left side inhabits.

    What supplies that is UNIQUENESS OF TYPES: two convertible terms have
    convertible types.  It is a statement about the SPECIFICATION, not about
    normalization, which is why it travels separately; and it is the standard
    principality theorem rather than anything specific to this development.
    The term layer needs it in a second place as well, to compare two PROOFS,
    whose normal forms record their propositions. *)
Definition DeepTypeAgree {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u A B C,
    typing Σ Γ t A -> typing Σ Γ u B ->
    cumulSpec0 typing Σ Γ Conv t u C ->
    ∑ S, cumulSpec0 typing Σ Γ Conv A B (tSort S).

(** The re-indexing the reduction phases consume, read off it. *)
Definition DeepTypeSortAlign {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u s s',
    typing Σ Γ t (tSort s) ->
    cumulSpec0 typing Σ Γ Conv t u (tSort s') ->
    cumulSpec0 typing Σ Γ Conv t u (tSort s).

Section Align.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : cumul_typing_gaps Σ).

(** Uniqueness of types, read as a re-indexing principle: a conversion holds
    at any type its LEFT side inhabits. *)
Lemma deep_conv_align (hAg : DeepTypeAgree Σ) {Γ t u A C} :
  typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u C ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof using wfΣ gaps.
  intros hA hconv.
  destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv t u C hconv) as [htC _].
  destruct (hAg Γ t t A C C hA htC (cumul_Refl typing Σ Γ Conv t C htC))
    as [S hS].
  destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A C (tSort S) hS) as [hAS _].
  exact (cumul_Cumul typing Σ Γ Conv t u C A S hconv hAS
           (cumul_Sym typing Σ Γ Conv A C (tSort S) hS)).
Qed.

Lemma deep_type_sort_align_of_agree (hAg : DeepTypeAgree Σ) :
  DeepTypeSortAlign Σ.
Proof using wfΣ gaps.
  intros Γ t u s s' hts hconv. exact (deep_conv_align hAg hts hconv).
Qed.
End Align.

(* ========================================================================== *)

Section Spine.
Context {cf : checker_flags} {Σ : global_env_ext}.

Local Notation convR :=
  (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A).

(** An empty spine has the empty normal form, whatever lets and steps the
    derivation took on the way. *)
Definition spine_nil_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine _ _ args ns _ => args = [] -> ns = nfNil
  | _ => unit
  end.

Lemma normal_derivation_spine_nil {j} (h : normal_derivation Σ j) :
  spine_nil_property j.
Proof.
  induction h; cbn [spine_nil_property] in *; try exact tt;
    try (intro e; discriminate e); auto.
Qed.

Lemma spine_nil_form {Γ T ns T1} :
  normal_derivation Σ (nj_spine Γ T [] ns T1) -> ns = nfNil.
Proof. intro h. exact (normal_derivation_spine_nil h eq_refl). Qed.

(** A non-empty spine consumes its head argument, again whatever lets and
    steps the derivation took first. *)
Definition spine_cons_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine Γ _ args ns T1 =>
      forall a args0, args = a :: args0 ->
        ∑ n ns0 A nA s0 B, (ns = nfCons n ns0)
          × normal_derivation Σ (nj_normal Γ a n A nA s0)
          × normal_derivation Σ (nj_spine Γ B args0 ns0 T1)
  | _ => unit
  end.

Lemma normal_derivation_spine_cons {j} (h : normal_derivation Σ j) :
  spine_cons_property j.
Proof.
  induction h; cbn [spine_cons_property] in *; try exact tt.
  1:{ intros a0 args0 e. discriminate e. }
  1:{ intros a0 args0 e. noconf e.
      do 6 eexists. split; [reflexivity|split; eassumption]. }
  (* the let and step rules pass the argument list and the normal form on *)
  all: assumption.
Qed.

Lemma spine_cons_inv {Γ T a args ns T1} :
  normal_derivation Σ (nj_spine Γ T (a :: args) ns T1) ->
  ∑ n ns0 A nA s0 B, (ns = nfCons n ns0)
    × normal_derivation Σ (nj_normal Γ a n A nA s0)
    × normal_derivation Σ (nj_spine Γ B args ns0 T1).
Proof. intro h. exact (normal_derivation_spine_cons h a args eq_refl). Qed.

(** The same two inversions on the comparison, stripping its own lets. *)
Lemma conv_spine_nil_inv {Γ T args' T'} :
  conv_spine convR (typing Σ) Γ T [] args' T' -> args' = [].
Proof.
  intro h. pose proof (e := conv_spine_length h). cbn in e.
  now destruct args'.
Qed.

Lemma conv_spine_cons_inv {Γ T a args a' args' T'} :
  conv_spine convR (typing Σ) Γ T (a :: args) (a' :: args') T' ->
  ∑ A B, convR Γ a a' A × conv_spine convR (typing Σ) Γ B args args' T'.
Proof.
  intro h. depind h.
  - exists A, (B {0 := a}). split; assumption.
  - exact IHh.
Qed.

(** The spine comparison, by induction on the argument list.  The only thing
    it needs beyond the two inversions is completeness at the TERM layer, for
    the arguments themselves. *)
Lemma spine_complete (hNorm : DeepNormalComplete Σ) :
  forall args Γ T T' Tc args' ns ns' T1 T2 s,
    normal_derivation Σ (nj_spine Γ T args ns T1) ->
    normal_derivation Σ (nj_spine Γ T' args' ns' T2) ->
    conv_spine convR (typing Σ) Γ Tc args args' (tSort s) ->
    normal_form_eqb Σ ns ns' = true.
Proof.
  induction args as [|a args ih];
    intros Γ T T' Tc args' ns ns' T1 T2 s hL hR hc.
  - rewrite (conv_spine_nil_inv hc) in hR.
    rewrite (spine_nil_form hL) (spine_nil_form hR). reflexivity.
  - destruct args' as [|a' args'].
    { exfalso. pose proof (e := conv_spine_length hc). cbn in e. discriminate e. }
    destruct (conv_spine_cons_inv hc) as (A & B & hr & hc').
    destruct (spine_cons_inv hL) as (n & ns0 & AL & nAL & sL & BL & -> & hnL & hsL).
    destruct (spine_cons_inv hR) as (m & ns1 & AR & nAR & sR & BR & -> & hnR & hsR).
    cbn. apply andb_true_iff. split.
    + exact (hNorm Γ a a' n m AL nAL AR nAR sL sR A hnL hnR hr).
    + exact (ih Γ BL BR B args' ns0 ns1 T1 T2 s hsL hsR hc').
Qed.
End Spine.

(* ========================================================================== *)
(** * The applied-inductive shape                                             *)
(* ========================================================================== *)

Section IndShape.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).

(** An applied inductive has a canonical head, so it is not neutral.  The
    companion of [deep_whne_not_sort] and [deep_whne_not_product], which
    cannot be proved the same way because the subject IS an application. *)
Lemma deep_whne_not_ind {Γ i u args} :
  whne Σ Γ (mkApps (tInd i u) args) -> False.
Proof using Type.
  intro h. pose proof (e := deep_whne_not_whnf_former h).
  rewrite (value_head_mkApps (f := tInd i u) eq_refl) in e. discriminate e.
Qed.

(** The head, the universe instance and the argument spine, in that order.
    The head is settled by the agreement; the instance by
    [normal_instance_eqb_spec], the comparator reading universes modulo the
    ambient constraints exactly as [compare_universe] at [Conv] does; and
    the spine by [spine_complete]. *)
Theorem deep_type_complete_ind_of_normal (hNorm : DeepNormalComplete Σ) :
  DeepTypeCompleteInd Σ.
Proof using wfΣ hInj.
  Local Ltac bad :=
    solve [ exfalso;
            first
              [ solve [now eapply deep_whne_not_sort]
              | solve [now eapply deep_whne_not_ind]
              | match goal with
                | H : _ = _ |- _ =>
                    solve [ destruct (mkApps_nisApp H eq_refl) as [eh _];
                            discriminate eh
                          | destruct (mkApps_nisApp (eq_sym H) eq_refl) as [eh _];
                            discriminate eh ]
                end ] ].
  intros Γ i u args B nA nB s s' S hA hB wB hconv.
  pose proof (hAS := normal_derivation_type_sorting Σ _ hA). cbn in hAS.
  pose proof (hBS := normal_derivation_type_sorting Σ _ hB). cbn in hBS.
  assert (wA : whnf Σ Γ (mkApps (tInd i u) args)) by apply dn_whnf_ind.
  pose proof (ag := hInj Γ Conv (mkApps (tInd i u) args) B s s' S wA wB
                      hAS hBS hconv).
  depelim ag; try bad.
  (* dtca_Ind *)
  unfold deep_type_whnf in hA, hB.
  depelim hA; try bad. depelim hB; try bad.
  cbn.
  (* the three subject equations identify the inductive, the instance and
     the argument list on each side *)
  destruct (mkApps_eq_inj H eq_refl eq_refl) as [e1 e2]. noconf e1. subst args0.
  destruct (mkApps_eq_inj H0 eq_refl eq_refl) as [e3 e4]. noconf e3. subst args1.
  destruct (mkApps_eq_inj H1 eq_refl eq_refl) as [e5 e6]. noconf e5. subst args2.
  repeat (apply andb_true_iff; split).
  - apply eqb_refl.
  - apply normal_instance_eqb_spec. exact c1.
  - eapply spine_complete; [exact hNorm|exact hA|exact hB|exact c2].
Qed.
End IndShape.

(* ========================================================================== *)
(** * The neutral shape                                                       *)
(*                                                                            *)
(*  A neutral TYPE is a neutral TERM, inhabiting a sort.  So this shape does   *)
(*  not need a comparison principle of its own: it reduces to completeness at  *)
(*  the term layer, the same statement the argument spine already needs.  The  *)
(*  two side conditions of [dn_normal_neutral], which exclude function eta     *)
(*  and record eta, are vacuous here because the type in question is a SORT.   *)
(* ========================================================================== *)

Section NeShape.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).

(** A neutral type, read as a normalized term at its own sort.  Both
    reductions are reflexive: the subject is already weak head normal and so
    is the sort it inhabits. *)
Lemma deep_type_neutral_normal {Γ A nA s} :
  typing Σ Γ A (tSort s) -> whnf Σ Γ A ->
  normal_derivation Σ (nj_neutral Γ A nA (tSort s) (Sort.super s)) ->
  deep_normal Σ Γ A nA (tSort s) (nfSort s) (Sort.super s).
Proof using wfΣ.
  intros hAS wA hne.
  assert (hws : wf_sort Σ s).
  { destruct (validity_sort_full hAS) as [S0 hS0]. exact (inversion_Sort_wf hS0). }
  assert (hsort : typing Σ Γ (tSort s) (tSort (Sort.super s)))
    by (apply type_Sort; [exact (typing_wf_local hAS)|exact hws]).
  eapply dn_normal_red.
  - eapply dn_red_type;
      [exact hsort|apply dn_red_refl|apply dn_whnf_sort|now apply cumul_Refl].
  - eapply dn_red_term;
      [exact hsort|exact hAS|apply dn_red_refl|exact wA|now apply cumul_Refl].
  - eapply dn_normal_neutral; [now apply dn_type_sort|exact I| |exact hne].
    intros i u args mdecl idecl e _.
    destruct (mkApps_nisApp (eq_sym e) eq_refl) as [eh _]. discriminate eh.
  - (* the sort of a sort is never [sProp] by construction *)
    now destruct s.
Qed.

Theorem deep_type_complete_ne_of_normal (hNorm : DeepNormalComplete Σ) :
  DeepTypeCompleteNe Σ.
Proof using wfΣ hInj.
  Local Ltac bad' :=
    solve [ exfalso;
            first [ solve [now eapply deep_whne_not_sort]
                  | solve [now eapply deep_whne_not_product]
                  | solve [now eapply deep_whne_not_ind] ] ].
  intros Γ A B nA nB s s' S hA hB wA wB hconv.
  pose proof (hAS := normal_derivation_type_sorting Σ _ hA). cbn in hAS.
  pose proof (hBS := normal_derivation_type_sorting Σ _ hB). cbn in hBS.
  pose proof (ag := hInj Γ Conv A B s s' S (dn_whnf_ne Σ Γ A wA) wB
                      hAS hBS hconv).
  (* the left side is neutral, so the agreement can only be [dtca_ne], which
     reports the right side neutral too *)
  assert (wneB : whne Σ Γ B) by (depelim ag; try bad'; assumption).
  unfold deep_type_whnf in hA, hB.
  depelim hA; try bad'. depelim hB; try bad'.
  exact (hNorm Γ A B nA nB (tSort s) (nfSort s) (tSort s') (nfSort s')
           (Sort.super s) (Sort.super s') (tSort S)
           (deep_type_neutral_normal t (dn_whnf_ne Σ Γ A wA) hA2)
           (deep_type_neutral_normal t0 wB hB2) hconv).
Qed.
End NeShape.

(* ========================================================================== *)
(** * The term layer: its reduction phase                                     *)
(* ========================================================================== *)

(** Completeness at the term layer, restricted to WEAK HEAD NORMAL subjects
    at RELEVANT types.  The proofs are peeled off first, and the reduction
    phases after that, so what is left is a comparison of two canonical or
    neutral terms. *)
Definition DeepNormalCompleteWhnf {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u n m A nA B nB s s' C,
    deep_normal_whnf Σ Γ t n A nA s -> deep_normal_whnf Σ Γ u m B nB s' ->
    cumulSpec0 typing Σ Γ Conv t u C ->
    normal_form_eqb Σ n m = true.

(** Whether a term is a PROOF is a property of its type, and the normal form
    records the proposition rather than the proof.  So peeling the proof case
    off needs irrelevance to be stable under conversion, which the sorting of
    the two types does not say by itself. *)
Definition DeepProofAgree {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A B S,
    cumulSpec0 typing Σ Γ Conv A B (tSort S) ->
    typing Σ Γ A (tSort sProp) ->
    forall s', typing Σ Γ B (tSort s') -> Sort.is_prop s' = true.

(** Two structural facts about the relation that the weak head layer's case
    analysis runs on: which rule each side used is decided by the shape of
    its TYPE, and for that the type has to be known weak head normal and the
    neutral subjects known neutral. *)
Section NormalShape.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Every neutral derivation carries neutrality of its subject.  Two of the
    nine rules do not have it as a premise, and for those it is rebuilt from
    the data they do carry. *)
Definition neutral_whne_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t _ _ _ => normal_derivation Σ (nj_whne Γ t)
  | _ => unit
  end.

Lemma normal_derivation_neutral_whne {j} (h : normal_derivation Σ j) :
  neutral_whne_property j.
Proof using wfΣ.
  induction h; cbn [neutral_whne_property] in *; try exact tt; try assumption.
  2:{ eapply dn_whne_case_empty; try eassumption.
      exact (normal_derivation_source_typing _ h4). }
  eapply dn_whne_case_irrel; eassumption.
Qed.

(** A type in weak head normal form really is one. *)
Definition type_whnf_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type_whnf Γ A _ _ => whnf Σ Γ A
  | _ => unit
  end.

Lemma normal_derivation_type_whnf {j} (h : normal_derivation Σ j) :
  type_whnf_property j.
Proof using wfΣ.
  induction h; cbn [type_whnf_property] in *; try exact tt.
  - apply dn_whnf_sort.
  - apply dn_whnf_prod.
  - apply dn_whnf_ind.
  - now apply dn_whnf_ne.
Qed.
End NormalShape.

Section NormalRed.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : cumul_typing_gaps Σ).
Context (hAg : DeepTypeAgree Σ).
Context (hProof : DeepProofAgree Σ).
Context (hType : DeepTypeComparisonComplete Σ).

(** NOTE ON MUTUALITY.  [hType] is a hypothesis here and
    [DeepNormalComplete] is a hypothesis of the type layer, and the two are
    genuinely mutual: the type layer needs the term layer for the arguments
    of an applied inductive and for neutral types, and the term layer needs
    the type layer to compare two PROOFS, whose normal forms record their
    propositions, and to compare two terms at a SORT, which are types.  So
    the two cannot be composed by a client as they stand; closing the circle
    means merging them into the single induction over [normal_derivation]
    that [normal_derivation_complete] already runs, with its motive extended
    to [nj_normal], [nj_normal_whnf], [nj_neutral] and [nj_spine].  What is
    below is that induction's [dn_normal_irrel] and [dn_normal_red] cases,
    proved in isolation first.

    The reduction phase of the term layer, exactly as
    [PCUICNormal.deep_type_comparison_complete_of_whnf] is for types:
    [dn_red_term] carries the conversion between a term and its weak head
    reduct as a decoration, and [dn_red_type] does the same for its type, so
    the two reducts are convertible as soon as the two subjects are.  The
    re-indexing is [DeepTypeAgree], and the proof case is peeled off first
    because it takes no reduction at all. *)
Theorem deep_normal_complete_of_whnf (hW : DeepNormalCompleteWhnf Σ) :
  DeepNormalComplete Σ.
Proof using wfΣ gaps hAg hProof hType.
  intros Γ t u n m A nA B nB s s' C hL hR hconv.
  unfold deep_normal in hL, hR.
  depelim hL; depelim hR.

  (* both sides are PROOFS: the normal forms are the two propositions, and
     uniqueness of types is what relates them *)
  1:{ destruct (hAg Γ t u A B C t1 t2 hconv) as [S hAB].
      pose proof (hAp := deep_type_typing Σ Γ A nA0 sProp hL).
      cbn. exact (hType Γ A B nA0 nA sProp hL hR
                    (deep_conv_align gaps hAg hAp hAB)). }

  (* one side is a proof and the other is not: impossible, because
     irrelevance is stable under conversion *)
  1:{ exfalso.
      pose proof (huA' := normal_derivation_source_typing _ hR2). cbn in huA'.
      destruct (normal_derivation_source_typing _ hR1) as [hBs hBA'].
      cbn in hBs, hBA'.
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv B A' (tSort s') hBA')
        as [_ hA's].
      destruct (hAg Γ t u A A' C t1 huA' hconv) as [S hAB].
      pose proof (hAp := deep_type_typing Σ Γ A nA0 sProp hL).
      pose proof (hp := hProof Γ A A' S hAB hAp s' hA's).
      congruence. }
  1:{ exfalso.
      pose proof (htA' := normal_derivation_source_typing _ hL2). cbn in htA'.
      destruct (normal_derivation_source_typing _ hL1) as [hAs hAA'].
      cbn in hAs, hAA'.
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A A' (tSort s) hAA')
        as [_ hA's].
      destruct (hAg Γ t u A' B C htA' t1 hconv) as [S hAB].
      pose proof (hBp := deep_type_typing Σ Γ B nA0 sProp hR).
      pose proof (hp := hProof Γ B A' S
                          (cumul_Sym typing Σ Γ Conv A' B (tSort S) hAB) hBp s hA's).
      congruence. }

  (* both sides reduce: the four decorations compose, once they are all
     re-indexed at the left reduct's type *)
  depelim hL2. depelim hR2.
  pose proof (hcl := PCUICClosedTyp.typing_closed_context t1).
  pose proof (hconvA' := deep_conv_align gaps hAg t2 hconv).
  destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv t u A' hconvA') as [_ huA'].
  pose proof (cu := deep_conv_align gaps hAg huA' c0).
  eapply hW; [exact hL3|exact hR3|].
  eapply cumul_Trans; [exact hcl| |].
  - exact (cumul_Sym typing Σ Γ Conv t t' A' c).
  - eapply cumul_Trans; [exact hcl|exact hconvA'|exact cu].
Qed.
End NormalRed.

Section Complete.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : cumul_typing_gaps Σ).
Context (hInj : DeepTypeCtorInjStatement Σ).
(** Uniqueness of types.  The re-indexing the reduction phases consume is
    read off it. *)
Context (hAg : DeepTypeAgree Σ).
Let hAlign : DeepTypeSortAlign Σ := deep_type_sort_align_of_agree gaps hAg.
(** The applied-inductive shape is no longer assumed: it is
    [deep_type_complete_ind_of_normal], from completeness at the term layer
    for the arguments. *)
Context (hNorm : DeepNormalComplete Σ).
Let hInd : DeepTypeCompleteInd Σ := deep_type_complete_ind_of_normal hInj hNorm.
(** Nor is the neutral shape assumed: a neutral TYPE is a neutral TERM at a
    sort, so it reduces to the same term-layer statement. *)
Let hNe : DeepTypeCompleteNe Σ := deep_type_complete_ne_of_normal hInj hNorm.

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
Proof using wfΣ gaps hInj hAg hNorm.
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
Proof using wfΣ gaps hInj hAg hNorm.
  intros Γ A B nA nB s hA hB hconv.
  exact (normal_derivation_complete hA B nB s s hB hconv).
Qed.

Theorem deep_type_comparison_complete_whnf_of_shapes :
  DeepTypeComparisonCompleteWhnf Σ.
Proof using wfΣ gaps hInj hAg hNorm.
  intros Γ A B nA nB s hA hB wA wB hconv.
  exact (normal_derivation_complete hA B nB s s hB wA wB hconv).
Qed.

End Complete.
