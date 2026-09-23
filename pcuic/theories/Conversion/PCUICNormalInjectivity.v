(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICConvCheck PCUICNormal PCUICNormalSound.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** Type-constructor injectivity for the active normalization presentation.
    This is the same four-way agreement as the legacy interface, with the
    new weak-head predicates and the let-aware generic spine. It assumes no
    endpoint-typing theorem, raw-step soundness, or comparison completeness.
    In particular, component sortings are not added to its conclusion.
    Legacy consumers retain their own interface in PCUICInjectivity. *)
Inductive deep_type_ctor_agree {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (pb : conv_pb) : term -> term -> Type :=
| dtca_Sort s s' :
    wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ pb s s' ->
    deep_type_ctor_agree Σ Γ pb (tSort s) (tSort s')
| dtca_Prod na na' A A' B B' sA sB :
    eq_binder_annot na na' ->
    cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
    cumulSpec0 typing Σ (Γ ,, vass na A) pb B B' (tSort sB) ->
    deep_type_ctor_agree Σ Γ pb (tProd na A B) (tProd na' A' B')
| dtca_Ind i u u' args args' s mdecl idecl :
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) (typing Σ) Γ
      (idecl.(ind_type)@[u]) args args' (tSort s) ->
    deep_type_ctor_agree Σ Γ pb (mkApps (tInd i u) args) (mkApps (tInd i u') args')
| dtca_ne A B s :
    whne Σ Γ A -> whne Σ Γ B ->
    cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
    deep_type_ctor_agree Σ Γ pb A B.
Derive Signature for deep_type_ctor_agree.

Definition DeepTypeCtorInjStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ pb A B s s' S,
    whnf Σ Γ A -> whnf Σ Γ B ->
    typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
    cumulSpec0 typing Σ Γ pb A B (tSort S) -> deep_type_ctor_agree Σ Γ pb A B.

(* ========================================================================== *)
(** * The SORTED form, which is what the development assumes                  *)
(*                                                                            *)
(*  [DeepTypeCtorInjStatement] returns, for two products, conversions at       *)
(*  existential sorts and nothing typing the components there. Every consumer  *)
(*  of such a conversion ([type_Cumul], [cumul_Cumul], reindexing at another    *)
(*  sort, composing two of them) needs the target typed at the conversion's     *)
(*  own sort, and inverting the two products only types the components at      *)
(*  THEIRS. Bridging the two is endpoint typing applied to a conversion the     *)
(*  assumption produced, which is not a sub-derivation of anything, so a proof  *)
(*  that runs inside endpoint typing cannot make that step.                     *)
(*                                                                            *)
(*  So the assumption is taken in the form where each returned conversion      *)
(*  carries its two endpoints, which is what the semantics gives: the          *)
(*  components of a logical relation at a product come typed. This is a        *)
(*  genuine strengthening, recorded in TO_REVIEW.md; under endpoint typing     *)
(*  the two forms are equivalent. It is not a SECOND assumption:               *)
(*  [deep_type_ctor_inj_of_sorted] recovers the old statement by forgetting    *)
(*  the decorations, so the development has one injectivity hypothesis.        *)
(* ========================================================================== *)

(** A conversion between types together with BOTH endpoints' typings at the
    sort it is indexed by. Defined here rather than with the bounded endpoint
    typing that consumes it, because the assumption below is stated with it
    and every layer of the development is downstream of this file. *)
Definition sconv_pb {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
    (pb : conv_pb) (A B : term) (s : sort) : Type :=
  (Σ ;;; Γ |- A : tSort s) × (Σ ;;; Γ |- B : tSort s)
  × cumulSpec0 typing Σ Γ pb A B (tSort s).

Definition sconv {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
    (A B : term) (s : sort) : Type := sconv_pb Σ Γ Conv A B s.

Definition sconv_left {cf : checker_flags} {Σ : global_env_ext} {Γ pb A B s}
  (h : sconv_pb Σ Γ pb A B s) : Σ ;;; Γ |- A : tSort s := h.1.
Definition sconv_right {cf : checker_flags} {Σ : global_env_ext} {Γ pb A B s}
  (h : sconv_pb Σ Γ pb A B s) : Σ ;;; Γ |- B : tSort s := h.2.1.
Definition sconv_conv {cf : checker_flags} {Σ : global_env_ext} {Γ pb A B s}
  (h : sconv_pb Σ Γ pb A B s) : cumulSpec0 typing Σ Γ pb A B (tSort s) := h.2.2.

(** The agreement with its product and neutral conversions sorted. The sort
    case carries no conversion, and the inductive case's [conv_spine] already
    carries each product's sorting along the declared arity, so those two are
    repeated verbatim. *)
Inductive sorted_deep_type_ctor_agree {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (pb : conv_pb) : term -> term -> Type :=
| sdtca_Sort s s' :
    wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ pb s s' ->
    sorted_deep_type_ctor_agree Σ Γ pb (tSort s) (tSort s')
| sdtca_Prod na na' A A' B B' sA sB :
    eq_binder_annot na na' ->
    sconv Σ Γ A A' sA ->
    sconv_pb Σ (Γ ,, vass na A) pb B B' sB ->
    sorted_deep_type_ctor_agree Σ Γ pb (tProd na A B) (tProd na' A' B')
| sdtca_Ind i u u' args args' s mdecl idecl :
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) (typing Σ) Γ
      (idecl.(ind_type)@[u]) args args' (tSort s) ->
    sorted_deep_type_ctor_agree Σ Γ pb (mkApps (tInd i u) args)
      (mkApps (tInd i u') args')
| sdtca_ne A B s :
    whne Σ Γ A -> whne Σ Γ B -> sconv Σ Γ A B s ->
    sorted_deep_type_ctor_agree Σ Γ pb A B.
Derive Signature for sorted_deep_type_ctor_agree.

Definition SortedDeepTypeCtorInjStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
  forall Γ pb A B s s' S,
    whnf Σ Γ A -> whnf Σ Γ B ->
    typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
    cumulSpec0 typing Σ Γ pb A B (tSort S) ->
    sorted_deep_type_ctor_agree Σ Γ pb A B.

Lemma deep_type_ctor_agree_of_sorted {cf : checker_flags} {Σ : global_env_ext}
    {Γ pb A B} :
  sorted_deep_type_ctor_agree Σ Γ pb A B -> deep_type_ctor_agree Σ Γ pb A B.
Proof.
  destruct 1 as [s s' ws ws' cs
                |na na' A0 A0' B0 B0' sA sB ea ha hb
                |i u u' args args' s mdecl idecl hd cu cu' cmp sp
                |A0 B0 s hne hne' hc].
  - now constructor.
  - econstructor; [exact ea|exact (sconv_conv ha)|exact (sconv_conv hb)].
  - econstructor; eassumption.
  - eapply dtca_ne; [exact hne|exact hne'|exact (sconv_conv hc)].
Qed.

Lemma deep_type_ctor_inj_of_sorted {cf : checker_flags} {Σ : global_env_ext} :
  SortedDeepTypeCtorInjStatement Σ -> DeepTypeCtorInjStatement Σ.
Proof.
  intros h Γ pb A B s s' S wA wB hA hB c.
  exact (deep_type_ctor_agree_of_sorted (h Γ pb A B s s' S wA wB hA hB c)).
Qed.

Lemma deep_whne_not_product {cf : checker_flags} Σ Γ na A B :
  whne Σ Γ (tProd na A B) -> False.
Proof.
  unfold whne. intro h. depelim h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_sort {cf : checker_flags} Σ Γ s :
  whne Σ Γ (tSort s) -> False.
Proof.
  unfold whne. intro h. depelim h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_product_agreement {cf : checker_flags} {Σ Γ pb na na' A A' B B'} :
  deep_type_ctor_agree Σ Γ pb (tProd na A B) (tProd na' A' B') ->
  eq_binder_annot na na' *
    (∑ sA, cumulSpec0 typing Σ Γ Conv A A' (tSort sA)) *
    (∑ sB, cumulSpec0 typing Σ (Γ ,, vass na A) pb B B' (tSort sB)).
Proof.
  intro h. dependent destruction h.
  - split; [split; [assumption|now eexists]|now eexists].
  - destruct (mkApps_nisApp (eq_sym H) eq_refl) as [e _]. discriminate e.
  - exfalso. now eapply deep_whne_not_product.
Qed.

Lemma deep_sort_agreement {cf : checker_flags} {Σ Γ pb s s'} :
  deep_type_ctor_agree Σ Γ pb (tSort s) (tSort s') -> compare_sort Σ pb s s'.
Proof.
  intro h. dependent destruction h.
  - assumption.
  - destruct (mkApps_nisApp (eq_sym H) eq_refl) as [e _]. discriminate e.
  - exfalso. now eapply deep_whne_not_sort.
Qed.

Lemma deep_product_agreement_left {cf : checker_flags} {Σ Γ pb na A B Y} :
  deep_type_ctor_agree Σ Γ pb (tProd na A B) Y ->
  ∑ na' A' B', (Y = tProd na' A' B') * eq_binder_annot na na' *
    (∑ sA, cumulSpec0 typing Σ Γ Conv A A' (tSort sA)) *
    (∑ sB, cumulSpec0 typing Σ (Γ ,, vass na A) pb B B' (tSort sB)).
Proof.
  intro h. dependent destruction h.
  - do 3 eexists. split; [split; [split; [reflexivity|assumption]|now eexists]|now eexists].
  - destruct (mkApps_nisApp (eq_sym H) eq_refl) as [e _]. discriminate e.
  - exfalso. now eapply deep_whne_not_product.
Qed.

Lemma deep_product_red {cf : checker_flags} Σ Γ na A B T :
  whred Σ Γ (tProd na A B) T -> T = tProd na A B.
Proof.
  unfold whred. intro h. depelim h.
  - reflexivity.
  - match goal with r : normal_derivation _ (nj_step _ (tProd _ _ _) _) |- _ =>
      depelim r
    end.
Qed.

Section CertifiedInjectivity.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).

Lemma certified_type_agreement Γ pb X Y s
    (hX : type_whnf_certificate Σ Γ X s) (hY : type_whnf_certificate Σ Γ Y s) :
  cumulSpec0 typing Σ Γ pb X Y (tSort s) ->
  deep_type_ctor_agree Σ Γ pb hX.π1 hY.π1.
Proof.
  intro hc. apply (hInj Γ pb _ _ s s s).
  - exact hX.π2.1.1.2.
  - exact hY.π2.1.1.2.
  - exact hX.π2.1.2.
  - exact hY.π2.1.2.
  - now apply type_whnf_certificate_comparison.
Qed.

Lemma certified_product_injectivity Γ pb X Y s
    (hX : type_whnf_certificate Σ Γ X s) (hY : type_whnf_certificate Σ Γ Y s)
    na na' A A' B B' :
  hX.π1 = tProd na A B -> hY.π1 = tProd na' A' B' ->
  cumulSpec0 typing Σ Γ pb X Y (tSort s) ->
  eq_binder_annot na na' *
    (∑ sA, cumulSpec0 typing Σ Γ Conv A A' (tSort sA)) *
    (∑ sB, cumulSpec0 typing Σ (Γ ,, vass na A) pb B B' (tSort sB)).
Proof.
  intros eX eY hc. pose proof (certified_type_agreement _ _ _ _ _ hX hY hc) as h.
  rw eX eY in h. now apply deep_product_agreement.
Qed.

Lemma certified_sort_injectivity Γ pb X Y s
    (hX : type_whnf_certificate Σ Γ X s) (hY : type_whnf_certificate Σ Γ Y s)
    u v :
  hX.π1 = tSort u -> hY.π1 = tSort v ->
  cumulSpec0 typing Σ Γ pb X Y (tSort s) -> compare_sort Σ pb u v.
Proof.
  intros eX eY hc. pose proof (certified_type_agreement _ _ _ _ _ hX hY hc) as h.
  rw eX eY in h. exact (deep_sort_agreement h).
Qed.
End CertifiedInjectivity.

(** Normalization produces both certificates, and their reducts remain
    cumulatively related at the comparison's original sort. This operation
    assumes normalization only; injectivity is used by consumers above. *)
Definition normalize_type_comparison {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ} {norm : DeepNormalizationIn Σ} Γ pb A B s
    (hA : typing Σ Γ A (tSort s)) (hB : typing Σ Γ B (tSort s))
    (hc : cumulSpec0 typing Σ Γ pb A B (tSort s)) :
    ∑ rA : type_whnf_certificate Σ Γ A s,
    ∑ rB : type_whnf_certificate Σ Γ B s,
      cumulSpec0 typing Σ Γ pb rA.π1 rB.π1 (tSort s).
Proof.
  exists (normalize_type_with_certificate Γ A s hA),
    (normalize_type_with_certificate Γ B s hB).
  now apply type_whnf_certificate_comparison.
Defined.
