(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses PCUICOnFreeVars PCUICCumulativitySpec.

(** Computed-root product reflection for the current conversion API.
    The primitive inward rule carries explicit root absorption. Its legacy
    API is admissible only under the current kind-preserving order. The
    computed-root rules below use the guarded primitive directly;
    Prop-to-Type is not enabled here. *)
Section Compatibility.
Context {cf : checker_flags} {gc : GuardChecker}.
Context (Σ : global_env_ext) (Γ : context).

Lemma computed_product_root_absorbs phi (s t : Sort.t) :
  eq_sort phi (Sort.sort_of_product s (Sort.sort_of_product s t))
    (Sort.sort_of_product s t).
Proof.
  destruct s, t; cbn; try reflexivity.
  unfold eq_universe, eq0_universe. intros v Hv; rewrite !val_sup; lia.
Qed.

Lemma product_domain_sorted (na : aname) A s :
  lift_typing typing Σ Γ (j_vass_s na A s) ->
  typing Σ Γ A (tSort s).
Proof.
  intros (_ & s0 & hA & b). destruct b as [[e r]]. cbn in e.
  subst s0. exact hA.
Qed.

Lemma computed_codomain_reflection na A B sA sB sB' :
  wf_local Σ Γ -> is_closed_context Γ ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  wf_sort Σ sA -> wf_sort Σ sB' ->
  leq_sort (global_ext_constraints Σ) sB sB' ->
  convSpec0 typing Σ Γ
    (tProd na sA sB' A (tUp sB sB' B))
    (tUp (Sort.sort_of_product sA sB) (Sort.sort_of_product sA sB')
      (tProd na sA sB A B))
    (tSort (Sort.sort_of_product sA sB')).
Proof.
  intros context_ok context_closed hA hB wA wB' below.
  set (root := Sort.sort_of_product sA sB').
  assert (root_wf : wf_sort Σ root) by (apply wf_sort_product; assumption).
  assert (nested_wf : wf_sort Σ (Sort.sort_of_product sA root))
    by (apply wf_sort_product; assumption).
  assert (root_below : leq_sort (global_ext_constraints Σ)
      (Sort.sort_of_product sA sB) root).
  { apply leq_sort_product_mon; [reflexivity | exact below]. }
  assert (cod_below : leq_sort (global_ext_constraints Σ) sB' root)
    by apply leq_sort_product.
  pose proof (type_Up _ _ _ _ _ hB wB' below) as lifted_B.
  pose proof (type_Prod Σ Γ na _ _ _ _ hA lifted_B) as lifted_product.
  pose proof (conv_up_refl typing Σ Γ _ root root lifted_product root_wf
    ltac:(reflexivity)) as root_refl.
  pose proof (conv_up_Prod_checked typing Σ Γ na A (tUp sB sB' B) sA sB' root
    hA lifted_B root_wf ltac:(reflexivity)
    (computed_product_root_absorbs _ _ _)) as left_expand.
  pose proof (conv_up_Prod_checked typing Σ Γ na A B sA sB root
    hA hB root_wf root_below
    (computed_product_root_absorbs _ _ _)) as right_expand.
  assert (product_compare : convSpec0 typing Σ Γ
      (tProd na sA root A (tUp sB' root (tUp sB sB' B)))
      (tProd na sA root A (tUp sB root B))
      (tSort (Sort.sort_of_product sA root))).
  { refine (conv_Prod typing Σ Γ na na A A _ _ sA sA root root
      _ _ wA _ root_wf hA _ _); try reflexivity.
    - exact (conv_Refl typing Σ Γ _ _ (product_domain_sorted _ _ _ hA)).
    - exact (conv_up_up typing Σ _ B sB sB' root hB wB' root_wf
        below cod_below). }
  assert (absorbs : eq_sort (global_ext_constraints Σ)
      (Sort.sort_of_product sA root) root).
  { unfold root; apply computed_product_root_absorbs. }
  pose proof (conv_Conv typing Σ Γ _ _ _ (tSort root) (Sort.super root)
    product_compare (type_Sort Σ Γ root context_ok root_wf)
    (conv_Sort typing Σ Γ _ _ context_ok nested_wf root_wf absorbs))
    as product_compare_root.
  eapply conv_Trans; [exact context_closed | | ].
  - exact (conv_Sym _ _ _ _ _ _ root_refl).
  - eapply conv_Trans; [exact context_closed | exact left_expand | ].
    eapply conv_Trans; [exact context_closed | exact product_compare_root | ].
    exact (conv_Sym _ _ _ _ _ _ right_expand).
Qed.

(** Inward presentation is justified only when the requested target is
    the computed product root. Unlike the legacy primitive, this API keeps
    that equation explicit; mixed Prop/Type callers may not infer it from
    the original product's universe bound. *)
Lemma guarded_codomain_inward_reflection na A B sA sB target :
  wf_local Σ Γ -> is_closed_context Γ ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  wf_sort Σ sA -> wf_sort Σ (Sort.sort_of_product sA sB) ->
  wf_sort Σ target -> leq_sort (global_ext_constraints Σ) sB target ->
  eq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA target) target ->
  convSpec0 typing Σ Γ
    (tUp (Sort.sort_of_product sA sB) target (tProd na sA sB A B))
    (tProd na sA target A (tUp sB target B)) (tSort target).
Proof.
  intros context_ok context_closed domain codomain domain_wf source_wf
    target_wf codomain_below absorbs.
  assert (computed_below : leq_sort (global_ext_constraints Σ)
    (Sort.sort_of_product sA sB) (Sort.sort_of_product sA target)).
  { apply leq_sort_product_mon; [reflexivity | exact codomain_below]. }
  assert (below : leq_sort (global_ext_constraints Σ)
    (Sort.sort_of_product sA sB) target).
  { etransitivity; [exact computed_below | ]. apply eq_leq_sort. exact absorbs. }
  exact (conv_up_Prod_checked typing Σ Γ na A B sA sB target
    domain codomain target_wf below absorbs).
Qed.

End Compatibility.
