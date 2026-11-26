(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICPropTypeFunctions PCUICPropTypeFunctionExamples.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICProductLiftForms PCUICProductCommonLift.

(** Connect the actual NF regression to real candidate typing/conversion
    derivations, instead of comparing untyped normal-form shapes alone.
    This is a specific normalization certificate, not a generic embedding of
    the full production normalization judgment. *)
Module ProductLiftFormsTests.
Module N := ProductLiftForms.
Module E := PropTypeFunctionExamples.
Module F := PropTypeFunctions.

Fixpoint quote (n : normal_form) : option term :=
  match n with
  | nfRel k => Some (tRel k)
  | nfProd r sa sb a b =>
      match quote a, quote b with
      | Some A, Some B => Some (tProd {|binder_name:=nAnon; binder_relevance:=r|} sa sb A B)
      | _, _ => None
      end
  | nfUp s t a => match quote a with Some A => Some (tUp s t A) | _ => None end
  | _ => None
  end.

Example quoted_high : quote N.high_wrapper =
  Some (tUp Sort.sProp Sort.type0 E.high_wrapped_product).
Proof. reflexivity. Qed.
Example quoted_low : quote N.low_product = Some E.low_data_product.
Proof. reflexivity. Qed.
Example quoted_canonical : quote N.mixed_canonical =
  Some (tUp Sort.sProp Sort.type0 E.product).
Proof. reflexivity. Qed.

Lemma actual_typed_normalization Σ :
  ∑ canonical : term,
    quote (N.normalize UnivConstraintSet.empty Sort.type0 N.high_wrapper) = Some canonical ×
    quote (N.normalize UnivConstraintSet.empty Sort.type0 N.low_product) = Some canonical ×
    F.typing Σ E.context_pP canonical (tSort Sort.type0) ×
    F.conversion Σ E.context_pP (tUp Sort.sProp Sort.type0 E.high_wrapped_product)
      canonical (tSort Sort.type0) ×
    F.conversion Σ E.context_pP E.low_data_product canonical (tSort Sort.type0).
Proof.
  exists (tUp Sort.sProp Sort.type0 E.product). split.
  - rewrite N.high_wrapper_normalizes. exact quoted_canonical.
  - split; [rewrite N.low_product_normalizes; exact quoted_canonical | ].
    split; [apply E.mixed_canonical_sorted | ].
    split; [apply E.mixed_left_canonical | apply E.mixed_right_canonical].
Qed.
(** The left domain rises to Type1 but its product stays in Prop.
    The shared Prop product compares both presentations at Type0. *)
Lemma shared_lower_product_at_small_upper Σ :
  F.conversion Σ E.context_pP
    (tUp Sort.sProp Sort.type0
      (tProd E.name Sort.type1 Sort.sProp
        (tUp Sort.sProp Sort.type1 E.domain) (tUp Sort.sProp Sort.sProp E.family)))
    (tUp (Sort.sort_of_product Sort.sProp Sort.type0) Sort.type0
      (tProd E.name Sort.sProp Sort.type0
        (tUp Sort.sProp Sort.sProp E.domain) (tUp Sort.sProp Sort.type0 E.family)))
    (tSort Sort.type0).
Proof.
  exact (ProductCommonLift.compare_products_from_shared_lower Σ E.context_pP
    E.name E.domain E.family Sort.sProp Sort.sProp Sort.type1 Sort.sProp
    Sort.sProp Sort.type0 Sort.type0 (E.domain_sorted Σ)
    (E.family_sorted Σ Sort.sProp E.domain) I I I I I ltac:(intros v _; reflexivity)).
Qed.

(** The common domain sort is Type1, but the informative product
    uses its own small domain so the comparison stays in Type0. *)
Lemma proof_and_data_products_at_small_upper Σ :
  F.conversion Σ E.context_pP
    (tUp Sort.sProp Sort.type0 E.high_wrapped_product)
    (tUp (Sort.sort_of_product Sort.sProp Sort.type0) Sort.type0 E.low_data_product)
    (tSort Sort.type0).
Proof.
  pose proof (E.domain_sorted Σ) as domain.
  pose proof (F.ty_up Σ _ _ _ Sort.type1 domain I) as raised_domain.
  pose proof (E.family_sorted Σ Sort.sProp E.domain) as codomain.
  pose proof (F.ty_up Σ _ _ _ Sort.type0 codomain I) as raised_codomain.
  change (F.typing Σ E.context_pP E.high_lifted_domain (tSort Sort.type1))
    in raised_domain.
  change (F.typing Σ (E.context_pP ,, vass E.name Sort.sProp E.domain)
    (tUp Sort.sProp Sort.type0 E.family) (tSort Sort.type0)) in raised_codomain.
  apply (ProductCommonLift.compare_proof_and_data_products Σ E.context_pP E.name
    E.high_lifted_domain E.domain E.family (tUp Sort.sProp Sort.type0 E.family)
    Sort.type1 Sort.sProp Sort.type0 Sort.type1 Sort.type0).
  - exact raised_domain.
  - exact domain.
  - apply E.family_sorted.
  - exact codomain.
  - exact raised_codomain.
  - apply E.family_sorted.
  - apply E.family_sorted.
  - intros v _. reflexivity.
  - exact I.
  - exact (F.cv_up_refl Σ _ _ _ raised_domain).
  - exact I.
  - intros v _. reflexivity.
  - reflexivity.
  - apply F.cv_sym. exact (F.cv_up_refl Σ _ _ _ raised_codomain).
Qed.
End ProductLiftFormsTests.
