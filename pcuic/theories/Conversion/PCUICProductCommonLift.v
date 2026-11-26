(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICTyping PCUICWfUniverses
  PCUICCumulativitySpec PCUICOnFreeVars PCUICProductReflection PCUICPropTypeFunctions.
From MetaRocq.PCUIC.Conversion Require Import PCUICProductLiftForms.

(** Comparing two modified presentations of a dependent product can use a
    shared lower product. Only the actual product roots must fit under the
    comparison sort. The domain sorts need not fit there when the products
    are impredicative. *)
Module ProductCommonLift.
Module F := PropTypeFunctions.
Module N := ProductLiftForms.

Section Comparison.
Context (Σ : global_env_ext) (Γ : context).
Local Abbreviation below := (N.C.leq (leq_universe (global_ext_constraints Σ))).
Local Abbreviation root := Sort.sort_of_product.

Lemma reflect_product_lifts na A B sA sB domain_sort codomain_sort :
  F.typing Σ Γ A (tSort sA) ->
  F.typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  below sA domain_sort -> below sB codomain_sort ->
  F.conversion Σ Γ
    (tProd na domain_sort codomain_sort
      (tUp sA domain_sort A) (tUp sB codomain_sort B))
    (tUp (root sA sB) (root domain_sort codomain_sort)
      (tProd na sA sB A B)) (tSort (root domain_sort codomain_sort)).
Proof.
  intros domain codomain domain_bound codomain_bound.
  pose proof (F.ty_up Σ _ B sB codomain_sort codomain codomain_bound)
    as raised_codomain.
  pose proof (F.cv_domain Σ Γ na sA domain_sort codomain_sort A
    (tUp sB codomain_sort B) domain raised_codomain domain_bound) as pull_domain.
  pose proof (F.cv_codomain Σ Γ na sA sB codomain_sort A B
    domain codomain codomain_bound) as pull_codomain.
  pose proof (N.product_domain_monotone (global_ext_constraints Σ)
    sA domain_sort codomain_sort domain_bound) as domain_root_bound.
  pose proof (N.product_codomain_monotone (global_ext_constraints Σ)
    sA sB codomain_sort codomain_bound) as codomain_root_bound.
  eapply F.cv_trans; [exact pull_domain | ].
  eapply F.cv_trans.
  - exact (F.cv_up_congr Σ Γ _ _ _ _ pull_codomain domain_root_bound).
  - exact (F.cv_up_compose Σ Γ _ _ _ _
      (F.ty_prod Σ Γ na sA sB A B domain codomain)
      codomain_root_bound domain_root_bound).
Qed.

Lemma product_lift_to_upper na A B sA sB domain_sort codomain_sort upper :
  F.typing Σ Γ A (tSort sA) ->
  F.typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  below sA domain_sort -> below sB codomain_sort ->
  below (root domain_sort codomain_sort) upper ->
  F.conversion Σ Γ
    (tUp (root domain_sort codomain_sort) upper
      (tProd na domain_sort codomain_sort
        (tUp sA domain_sort A) (tUp sB codomain_sort B)))
    (tUp (root sA sB) upper (tProd na sA sB A B)) (tSort upper).
Proof.
  intros domain codomain domain_bound codomain_bound upper_bound.
  eapply F.cv_trans.
  - exact (F.cv_up_congr Σ Γ _ _ _ _
      (reflect_product_lifts na A B sA sB domain_sort codomain_sort
        domain codomain domain_bound codomain_bound) upper_bound).
  - apply F.cv_up_compose.
    + exact (F.ty_prod Σ Γ na sA sB A B domain codomain).
    + eapply N.below_trans.
      * apply N.product_codomain_monotone. exact codomain_bound.
      * apply N.product_domain_monotone. exact domain_bound.
    + exact upper_bound.
Qed.

Lemma compare_products_from_shared_lower na A B sA sB d1 d2 c1 c2 upper :
  F.typing Σ Γ A (tSort sA) ->
  F.typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  below sA d1 -> below sA d2 -> below sB c1 -> below sB c2 ->
  below (root d1 c1) upper -> below (root d2 c2) upper ->
  F.conversion Σ Γ
    (tUp (root d1 c1) upper (tProd na d1 c1 (tUp sA d1 A) (tUp sB c1 B)))
    (tUp (root d2 c2) upper (tProd na d2 c2 (tUp sA d2 A) (tUp sB c2 B)))
    (tSort upper).
Proof.
  intros domain codomain domain_left domain_right codomain_left codomain_right
    left_bound right_bound.
  eapply F.cv_trans.
  - exact (product_lift_to_upper na A B sA sB d1 c1 upper
      domain codomain domain_left codomain_left left_bound).
  - apply F.cv_sym.
    exact (product_lift_to_upper na A B sA sB d2 c2 upper
      domain codomain domain_right codomain_right right_bound).
Qed.
(** Impredicative comparison can compare domains in a universe above the
    requested upper sort. Both joined products still have sort [Prop]. *)
Lemma compare_proof_products na A B A' B' sA sA' domain_join upper :
  F.typing Σ Γ A (tSort sA) ->
  F.typing Σ Γ A' (tSort sA') ->
  F.typing Σ (Γ ,, vass na sA A) B (tSort Sort.sProp) ->
  F.typing Σ (Γ ,, vass na sA' A') B' (tSort Sort.sProp) ->
  F.typing Σ (Γ ,, vass na domain_join (tUp sA domain_join A)) B (tSort Sort.sProp) ->
  F.typing Σ (Γ ,, vass na domain_join (tUp sA' domain_join A')) B' (tSort Sort.sProp) ->
  below sA domain_join -> below sA' domain_join ->
  F.conversion Σ Γ (tUp sA domain_join A) (tUp sA' domain_join A') (tSort domain_join) ->
  F.conversion Σ (Γ ,, vass na domain_join (tUp sA domain_join A)) B B' (tSort Sort.sProp) ->
  below Sort.sProp upper ->
  F.conversion Σ Γ
    (tUp Sort.sProp upper (tProd na sA Sort.sProp A B))
    (tUp Sort.sProp upper (tProd na sA' Sort.sProp A' B'))
    (tSort upper).
Proof.
  intros domain domain' codomain codomain' raised raised' domain_bound domain_bound'
    equal_domains equal_codomains upper_bound.
  assert (reflect_left : F.conversion Σ Γ
    (tProd na domain_join Sort.sProp (tUp sA domain_join A) B)
    (tProd na sA Sort.sProp A B) (tSort Sort.sProp)).
  { eapply F.cv_trans.
    - exact (F.cv_domain Σ Γ na sA domain_join Sort.sProp A B domain codomain domain_bound).
    - exact (F.cv_up_refl Σ Γ _ _ (F.ty_prod Σ Γ na _ _ _ _ domain codomain)). }
  assert (reflect_right : F.conversion Σ Γ
    (tProd na domain_join Sort.sProp (tUp sA' domain_join A') B')
    (tProd na sA' Sort.sProp A' B') (tSort Sort.sProp)).
  { eapply F.cv_trans.
    - exact (F.cv_domain Σ Γ na sA' domain_join Sort.sProp A' B' domain' codomain' domain_bound').
    - exact (F.cv_up_refl Σ Γ _ _ (F.ty_prod Σ Γ na _ _ _ _ domain' codomain')). }
  apply F.cv_up_congr; [|exact upper_bound].
  eapply F.cv_trans; [exact (F.cv_sym Σ _ _ _ _ reflect_left) | ].
  eapply F.cv_trans; [|exact reflect_right].
  apply F.cv_prod.
  - exact (F.ty_prod Σ Γ na _ _ _ _
      (F.ty_up Σ Γ _ _ _ domain domain_bound) raised).
  - exact (F.ty_prod Σ Γ na _ _ _ _
      (F.ty_up Σ Γ _ _ _ domain' domain_bound') raised').
  - exact equal_domains.
  - exact equal_codomains.
Qed.
(** Use the informative product's domain for the codomain comparison.
    Transporting the proof product to that domain takes place in [Prop],
    so the domain join is independent of the upper sort of the products. *)
Lemma compare_proof_and_data_products na A A' B B' sA sA' sB' domain_join upper :
  F.typing Σ Γ A (tSort sA) ->
  F.typing Σ Γ A' (tSort sA') ->
  F.typing Σ (Γ ,, vass na sA A) B (tSort Sort.sProp) ->
  F.typing Σ (Γ ,, vass na sA' A') B (tSort Sort.sProp) ->
  F.typing Σ (Γ ,, vass na sA' A') B' (tSort sB') ->
  F.typing Σ (Γ ,, vass na domain_join (tUp sA domain_join A)) B (tSort Sort.sProp) ->
  F.typing Σ (Γ ,, vass na domain_join (tUp sA' domain_join A')) B (tSort Sort.sProp) ->
  below sA domain_join -> below sA' domain_join ->
  F.conversion Σ Γ (tUp sA domain_join A) (tUp sA' domain_join A') (tSort domain_join) ->
  below Sort.sProp upper ->
  below (root sA' sB') upper ->
  Sort.is_propositional sB' = false ->
  F.conversion Σ (Γ ,, vass na sA' A')
    (tUp Sort.sProp upper B) (tUp sB' upper B') (tSort upper) ->
  F.conversion Σ Γ
    (tUp Sort.sProp upper (tProd na sA Sort.sProp A B))
    (tUp (root sA' sB') upper (tProd na sA' sB' A' B')) (tSort upper).
Proof.
  intros domain domain' codomain swapped_codomain codomain' raised raised'
    domain_bound domain_bound' equal_domains proof_bound data_bound informative equal_codomains.
  pose proof (N.C.informative_product_absorbs _ _ _ _ informative data_bound)
    as absorption.
  assert (data_codomain_bound : below sB' upper).
  { eapply N.below_trans; [apply N.C.extends, leq_sort_product | exact data_bound]. }
  assert (root_below : below (root sA' upper) upper).
  { apply N.C.extends, eq_leq_sort. exact absorption. }
  assert (reflect : forall s body,
    F.typing Σ (Γ ,, vass na sA' A') body (tSort s) ->
    below s upper ->
    F.conversion Σ Γ (tProd na sA' upper A' (tUp s upper body))
      (tUp (root sA' s) upper (tProd na sA' s A' body)) (tSort upper)).
  { intros s body typed codomain_bound.
    pose proof (F.ty_prod Σ Γ na sA' s A' body domain' typed) as original.
    pose proof (F.ty_prod Σ Γ na sA' upper A' (tUp s upper body) domain'
      (F.ty_up Σ _ _ _ _ typed codomain_bound)) as expanded.
    pose proof (N.product_codomain_monotone (global_ext_constraints Σ)
      sA' s upper codomain_bound) as product_bound.
    eapply F.cv_trans.
    - apply F.cv_sym.
      eapply F.cv_retype.
      + eapply F.cv_trans.
        * apply F.cv_sym.
          exact (F.cv_up_reindex Σ Γ _ _ _ _ _ expanded (eq_sort_refl _)
            absorption (N.below_refl _ _) root_below).
        * exact (F.cv_up_refl Σ _ _ _ expanded).
      + exact (F.ty_sort Σ Γ upper).
      + exact (F.cv_sort Σ Γ _ _ absorption).
    - eapply F.cv_trans.
      + exact (F.cv_up_congr Σ _ _ _ _ _
          (F.cv_codomain Σ Γ na sA' s upper A' body domain' typed codomain_bound) root_below).
      + exact (F.cv_up_compose Σ _ _ _ _ _ original product_bound root_below). }
  eapply F.cv_trans.
  - exact (compare_proof_products na A B A' B sA sA' domain_join upper domain domain'
      codomain swapped_codomain raised raised' domain_bound domain_bound' equal_domains
      (F.cv_refl Σ _ _ _ raised) proof_bound).
  - eapply F.cv_trans.
    { apply F.cv_sym. exact (reflect Sort.sProp B swapped_codomain proof_bound). }
    eapply F.cv_trans; [|exact (reflect sB' B' codomain' data_codomain_bound)].
    eapply F.cv_retype.
    + apply F.cv_prod.
      * exact (F.ty_prod Σ _ _ _ _ _ _ domain'
          (F.ty_up Σ _ _ _ _ swapped_codomain proof_bound)).
      * exact (F.ty_prod Σ _ _ _ _ _ _ domain'
          (F.ty_up Σ _ _ _ _ codomain' data_codomain_bound)).
      * exact (F.cv_refl Σ _ _ _ domain').
      * exact equal_codomains.
    + exact (F.ty_sort Σ Γ upper).
    + exact (F.cv_sort Σ Γ _ _ absorption).
Qed.

End Comparison.
End ProductCommonLift.

Section SourceComparison.
Context {cf : checker_flags} {gc : GuardChecker}.
Context (Σ : global_env_ext) (Γ : context).
Local Abbreviation root := Sort.sort_of_product.
Local Abbreviation below := (leq_sort (global_ext_constraints Σ)).
Context (context_ok : wf_local Σ Γ) (context_closed : is_closed_context Γ).

Lemma source_product_lift_to_upper na A B sA sB domain_sort codomain_sort upper :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  typing Σ (Γ ,, vass na domain_sort (tUp sA domain_sort A)) B (tSort sB) ->
  wf_sort Σ sA -> wf_sort Σ sB -> wf_sort Σ domain_sort ->
  wf_sort Σ codomain_sort -> wf_sort Σ upper ->
  below sA domain_sort -> below sB codomain_sort ->
  below (root domain_sort codomain_sort) upper ->
  convSpec0 typing Σ Γ
    (tUp (root domain_sort codomain_sort) upper
      (tProd na domain_sort codomain_sort
        (tUp sA domain_sort A) (tUp sB codomain_sort B)))
    (tUp (root sA sB) upper (tProd na sA sB A B)) (tSort upper).
Proof.
  intros domain codomain codomain_under_lift wA wB wd wc wu
    domain_bound codomain_bound upper_bound.
  pose proof (wf_sort_product wA wB) as base_wf.
  pose proof (wf_sort_product wA wc) as middle_wf.
  pose proof (wf_sort_product wd wc) as raised_wf.
  assert (first_bound : below (root sA sB) (root sA codomain_sort))
    by (apply leq_sort_product_mon; [reflexivity | exact codomain_bound]).
  assert (second_bound : below (root sA codomain_sort) (root domain_sort codomain_sort))
    by (apply leq_sort_product_mon; [exact domain_bound | reflexivity]).
  pose proof (conv_up_dom typing Σ Γ na A (tUp sB codomain_sort B)
    sA domain_sort codomain_sort domain
    (type_Up Σ _ _ _ _ codomain wc codomain_bound)
    (type_Up Σ _ _ _ _ codomain_under_lift wc codomain_bound)
    wd raised_wf domain_bound) as step_domain.
  pose proof (computed_codomain_reflection Σ Γ na A B sA sB codomain_sort
    context_ok context_closed domain codomain wA wc codomain_bound) as step_codomain.
  assert (middle : convSpec0 typing Σ Γ
    (tProd na domain_sort codomain_sort (tUp sA domain_sort A) (tUp sB codomain_sort B))
    (tUp (root sA sB) (root domain_sort codomain_sort)
      (tProd na sA sB A B)) (tSort (root domain_sort codomain_sort))).
  { eapply conv_Trans; [exact context_closed | exact step_domain | ].
    eapply conv_Trans; [exact context_closed | | ].
    - exact (conv_Up typing Σ Γ _ _ _ _ _ _ middle_wf raised_wf middle_wf raised_wf
        (eq_sort_refl _) (eq_sort_refl _) second_bound second_bound step_codomain).
    - exact (conv_up_up typing Σ Γ _ _ _ _
        (type_Prod Σ Γ na _ _ _ _ domain codomain) middle_wf raised_wf
        first_bound second_bound). }
  eapply conv_Trans; [exact context_closed | | ].
  - exact (conv_Up typing Σ Γ _ _ _ _ _ _ raised_wf wu raised_wf wu
      (eq_sort_refl _) (eq_sort_refl _) upper_bound upper_bound middle).
  - apply conv_up_up.
    + exact (type_Prod Σ Γ na _ _ _ _ domain codomain).
    + exact raised_wf.
    + exact wu.
    + etransitivity; eassumption.
    + exact upper_bound.
Qed.
(** Compare componentwise lifted products using a conversion at the lower
    product root. This is the comparison step after finding lower domain
    and codomain codes. *)
Lemma source_compare_lower_products na A B A' B' sA sB d1 d2 c1 c2 upper :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  lift_typing typing Σ Γ (j_vass_s na A' sA) ->
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  typing Σ (Γ ,, vass na sA A') B' (tSort sB) ->
  typing Σ (Γ ,, vass na d1 (tUp sA d1 A)) B (tSort sB) ->
  typing Σ (Γ ,, vass na d2 (tUp sA d2 A')) B' (tSort sB) ->
  convSpec0 typing Σ Γ A A' (tSort sA) ->
  convSpec0 typing Σ (Γ ,, vass na sA A) B B' (tSort sB) ->
  wf_sort Σ sA -> wf_sort Σ sB -> wf_sort Σ d1 -> wf_sort Σ d2 ->
  wf_sort Σ c1 -> wf_sort Σ c2 -> wf_sort Σ upper ->
  below sA d1 -> below sA d2 -> below sB c1 -> below sB c2 ->
  below (root d1 c1) upper -> below (root d2 c2) upper ->
  convSpec0 typing Σ Γ
    (tUp (root d1 c1) upper (tProd na d1 c1 (tUp sA d1 A) (tUp sB c1 B)))
    (tUp (root d2 c2) upper (tProd na d2 c2 (tUp sA d2 A') (tUp sB c2 B')))
    (tSort upper).
Proof.
  intros domain1 domain2 codomain1 codomain2 raised1 raised2 equal_domains
    equal_codomains wA wB wd1 wd2 wc1 wc2 wu ld1 ld2 lc1 lc2 lu1 lu2.
  assert (base_bound : below (root sA sB) upper).
  { etransitivity; [|exact lu1].
    now apply leq_sort_product_mon. }
  pose proof (wf_sort_product wA wB) as base_wf.
  pose proof (conv_Prod typing Σ Γ na na A A' B B' sA sA sB sB
    ltac:(reflexivity) (eq_sort_refl _) wA (eq_sort_refl _) wB domain1
    equal_domains equal_codomains) as lower_equal.
  eapply conv_Trans; [exact context_closed | | ].
  - exact (source_product_lift_to_upper na A B sA sB d1 c1 upper
      domain1 codomain1 raised1 wA wB wd1 wc1 wu ld1 lc1 lu1).
  - eapply conv_Trans; [exact context_closed | | ].
    + exact (conv_Up typing Σ Γ _ _ _ _ _ _ base_wf wu base_wf wu
        (eq_sort_refl _) (eq_sort_refl _) base_bound base_bound lower_equal).
    + apply conv_Sym.
      exact (source_product_lift_to_upper na A' B' sA sB d2 c2 upper
        domain2 codomain2 raised2 wA wB wd2 wc2 wu ld2 lc2 lu2).
Qed.
End SourceComparison.
