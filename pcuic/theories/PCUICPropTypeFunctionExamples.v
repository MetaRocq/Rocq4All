(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICPropTypeFunctions.

(** Actual derivations in the isolated candidate subsystem, not Boolean
    probes of a sort table. The mixed beta example changes the function's
    own domain via Prop-to-Type and computed-root domain reflection. *)
Module PropTypeFunctionExamples.
Module F := PCUICPropTypeFunctions.PropTypeFunctions.
Definition name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition pdecl := vass name (Sort.super Sort.sProp) (tSort Sort.sProp).
Definition context_P : context := [pdecl].
Definition context_pP : context := vass name Sort.sProp (tRel 0) :: context_P.
Definition domain := tRel 1.
Definition family := tRel 2.
Definition product := tProd name Sort.sProp Sort.sProp domain family.
Definition lifted_domain := tUp Sort.sProp Sort.type0 domain.
Definition own_product := tProd name Sort.type0 Sort.sProp lifted_domain family.
Definition identity := tLambda name Sort.type0 Sort.sProp lifted_domain family (tRel 0).
Definition redex := tApp name Sort.sProp Sort.sProp domain family identity (tRel 0).
Definition church_false := tProd name (Sort.super Sort.sProp) Sort.sProp (tSort Sort.sProp) (tRel 0).

Section Examples.
Context (Σ : global_env_ext).

Lemma prop_in_type_zero :
  F.typing Σ context_P (tUp Sort.sProp Sort.type0 (tRel 0)) (tSort Sort.type0).
Proof.
  apply F.ty_up.
  - exact (F.ty_rel Σ context_P 0 pdecl eq_refl).
  - exact I.
Qed.

Lemma domain_sorted : F.typing Σ context_pP domain (tSort Sort.sProp).
Proof. exact (F.ty_rel Σ context_pP 1 pdecl eq_refl). Qed.

Lemma family_sorted domain_sort own_domain :
  F.typing Σ (context_pP ,, vass name domain_sort own_domain) family (tSort Sort.sProp).
Proof. exact (F.ty_rel Σ (context_pP ,, vass name domain_sort own_domain) 2 pdecl eq_refl). Qed.

Lemma product_sorted : F.typing Σ context_pP product (tSort Sort.sProp).
Proof. exact (F.ty_prod Σ context_pP name Sort.sProp Sort.sProp domain family domain_sorted
  (family_sorted Sort.sProp domain)). Qed.

Lemma own_identity : F.typing Σ context_pP identity own_product.
Proof.
  apply F.ty_lambda.
  - exact (F.ty_up Σ context_pP domain Sort.sProp Sort.type0 domain_sorted I).
  - exact (family_sorted Sort.type0 lifted_domain).
  - eapply F.ty_lower.
    + exact (F.ty_rel Σ (context_pP ,, vass name Sort.type0 lifted_domain) 0
        (vass name Sort.type0 lifted_domain) eq_refl).
    + exact (family_sorted Sort.type0 lifted_domain).
    + exact I.
Qed.

Lemma domain_reflection : F.conversion Σ context_pP own_product product (tSort Sort.sProp).
Proof.
  eapply F.cv_trans.
  - exact (F.cv_domain Σ context_pP name Sort.sProp Sort.type0 Sort.sProp domain family
      domain_sorted (family_sorted Sort.sProp domain) I).
  - exact (F.cv_up_refl Σ context_pP product Sort.sProp product_sorted).
Qed.

Lemma converted_identity : F.typing Σ context_pP identity product.
Proof. exact (F.ty_conversion Σ context_pP identity own_product product Sort.sProp
  own_identity product_sorted domain_reflection). Qed.

Lemma beta_with_prop_type_domain :
  F.conversion Σ context_pP redex (tRel 0) domain.
Proof.
  apply (F.cv_beta Σ context_pP name Sort.sProp Sort.sProp domain family
    name Sort.type0 Sort.sProp lifted_domain family (tRel 0) (tRel 0)).
  - exact domain_sorted.
  - exact (family_sorted Sort.sProp domain).
  - exact (F.ty_rel Σ (context_pP ,, vass name Sort.sProp domain) 0
      (vass name Sort.sProp domain) eq_refl).
  - exact (F.ty_rel Σ context_pP 0 (vass name Sort.sProp (tRel 0)) eq_refl).
  - exact converted_identity.
Qed.

Lemma false_sorted : F.typing Σ [] church_false (tSort Sort.sProp).
Proof.
  apply F.ty_prod.
  - apply F.ty_sort.
  - exact (F.ty_rel Σ context_P 0 pdecl eq_refl).
Qed.

(** The large-domain counterexample remains a legal whole-code lift.
    Reflecting a lifted codomain instead uses its larger computed root; the
    low target is not incorrectly forced onto that reflected product. *)
Definition high_decl := vass name (Sort.super Sort.type1) (tSort Sort.type1).
Definition high_context : context := [pdecl; high_decl].
Definition high_product := tProd name Sort.type1 Sort.sProp (tRel 1) (tRel 1).

Lemma high_domain_sorted :
  F.typing Σ high_context (tRel 1) (tSort Sort.type1).
Proof. exact (F.ty_rel Σ high_context 1 high_decl eq_refl). Qed.

Lemma high_family_sorted :
  F.typing Σ (high_context ,, vass name Sort.type1 (tRel 1))
    (tRel 1) (tSort Sort.sProp).
Proof. exact (F.ty_rel Σ (high_context ,, vass name Sort.type1 (tRel 1)) 1 pdecl eq_refl). Qed.

Lemma high_product_in_prop :
  F.typing Σ high_context high_product (tSort Sort.sProp).
Proof. exact (F.ty_prod Σ high_context name Sort.type1 Sort.sProp
  (tRel 1) (tRel 1) high_domain_sorted high_family_sorted). Qed.

Lemma high_product_lifted_to_small_type :
  F.typing Σ high_context (tUp Sort.sProp Sort.type0 high_product)
    (tSort Sort.type0).
Proof. exact (F.ty_up Σ high_context high_product Sort.sProp Sort.type0
  high_product_in_prop I). Qed.

Lemma high_codomain_uses_computed_root :
  F.conversion Σ high_context
    (tProd name Sort.type1 Sort.type0 (tRel 1) (tUp Sort.sProp Sort.type0 (tRel 1)))
    (tUp Sort.sProp (Sort.sort_of_product Sort.type1 Sort.type0) high_product)
    (tSort (Sort.sort_of_product Sort.type1 Sort.type0)).
Proof. exact (F.cv_codomain Σ high_context name Sort.type1 Sort.sProp Sort.type0
  (tRel 1) (tRel 1) high_domain_sorted high_family_sorted I). Qed.
(** A genuinely typed regression for the missing mixed-family normal forms.
    The left code must remain a whole lift at Type0 despite its stored high
    domain. The right code is an ordinary product at that same Type0.
    Outward reflection proves equality; raw inward-only forms differ. *)
Definition high_lifted_domain := tUp Sort.sProp Sort.type1 domain.
Definition high_wrapped_product :=
  tProd name Sort.type1 Sort.sProp high_lifted_domain family.
Definition low_data_product :=
  tProd name Sort.sProp Sort.type0 domain (tUp Sort.sProp Sort.type0 family).

Lemma high_wrapped_product_sorted :
  F.typing Σ context_pP high_wrapped_product (tSort Sort.sProp).
Proof.
  apply F.ty_prod.
  - exact (F.ty_up Σ context_pP domain Sort.sProp Sort.type1 domain_sorted I).
  - exact (family_sorted Sort.type1 high_lifted_domain).
Qed.

Lemma high_wrapper_whole_lift_sorted :
  F.typing Σ context_pP (tUp Sort.sProp Sort.type0 high_wrapped_product)
    (tSort Sort.type0).
Proof. exact (F.ty_up Σ context_pP high_wrapped_product Sort.sProp Sort.type0
  high_wrapped_product_sorted I). Qed.

Lemma low_data_product_sorted :
  F.typing Σ context_pP low_data_product (tSort Sort.type0).
Proof.
  apply F.ty_prod; [exact domain_sorted | ].
  exact (F.ty_up Σ (context_pP ,, vass name Sort.sProp domain)
    family Sort.sProp Sort.type0 (family_sorted Sort.sProp domain) I).
Qed.

Lemma high_wrapper_reflection :
  F.conversion Σ context_pP high_wrapped_product product (tSort Sort.sProp).
Proof.
  eapply F.cv_trans.
  - exact (F.cv_domain Σ context_pP name Sort.sProp Sort.type1 Sort.sProp
      domain family domain_sorted (family_sorted Sort.sProp domain) I).
  - exact (F.cv_up_refl Σ context_pP product Sort.sProp product_sorted).
Qed.

Lemma mixed_canonical_sorted :
  F.typing Σ context_pP (tUp Sort.sProp Sort.type0 product) (tSort Sort.type0).
Proof. exact (F.ty_up Σ context_pP product Sort.sProp Sort.type0 product_sorted I). Qed.

Lemma mixed_left_canonical :
  F.conversion Σ context_pP (tUp Sort.sProp Sort.type0 high_wrapped_product)
    (tUp Sort.sProp Sort.type0 product) (tSort Sort.type0).
Proof. exact (F.cv_up_congr Σ context_pP high_wrapped_product product
  Sort.sProp Sort.type0 high_wrapper_reflection I). Qed.

Lemma mixed_right_canonical :
  F.conversion Σ context_pP low_data_product
    (tUp Sort.sProp Sort.type0 product) (tSort Sort.type0).
Proof. exact (F.cv_codomain Σ context_pP name Sort.sProp Sort.sProp Sort.type0
  domain family domain_sorted (family_sorted Sort.sProp domain) I). Qed.

Lemma mixed_same_sort_product_conversion :
  F.conversion Σ context_pP (tUp Sort.sProp Sort.type0 high_wrapped_product)
    low_data_product (tSort Sort.type0).
Proof.
  eapply F.cv_trans.
  - exact (F.cv_up_congr Σ context_pP high_wrapped_product product
      Sort.sProp Sort.type0 high_wrapper_reflection I).
  - apply F.cv_sym.
    exact (F.cv_codomain Σ context_pP name Sort.sProp Sort.sProp Sort.type0
      domain family domain_sorted (family_sorted Sort.sProp domain) I).
Qed.

End Examples.
End PropTypeFunctionExamples.
