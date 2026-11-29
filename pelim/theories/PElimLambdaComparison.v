(* Distributed under the terms of the MIT license. *)
(** Comparison of lambda and let telescopes and of their motive applications. *)
From Stdlib Require Import ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PElim Require Import PElimTyping PElimTypingProperties
  PElimAnnotatedSpine PElimSpineComparison PElimSubstitution PElimWeakening.
From MetaRocq.PElim.Syntax Require Import PElimTelescopeSubstitution.
Import PElimEnvTyping PElimLookup PElimCumulativitySpec.

Section ComparedLambdaTelescopes.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation comp := (convSpec0 scheme (typing scheme) Σ).
Local Abbreviation conv Γ t u T := (comp Γ t u T).
Local Abbreviation related := (telescope_comparison scheme Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).

Context (insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, comp Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).
Context (compare_substitute : forall Γ t u T, comp Γ t u T ->
  comparison_subst_pred scheme Σ Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

Local Lemma telescope_left_stored_sorts Γ Δ Δ' :
  related Γ Δ Δ' ->
  All (fun declaration : context_decl => wf_sort Σ declaration.(decl_sort)) Δ.
Proof. induction 1; now constructor. Qed.

Local Lemma sorted_let_subst Γ na sd value A B s :
  typed (Γ ,, vdef na sd value A) B (tSort s) ->
  typed Γ (subst0 [value] B) (tSort s).
Proof. exact (typing_subst0_definition scheme Σ substitute Γ na sd A value B (tSort s)). Qed.

(** Abstract compared terms over their own related binders. At a definition,
    compare the two differently substituted codomains before proceeding to
    the next binder. *)
Lemma cumul_telescope_lambdas Γ Δ Δ' t t' T T' s s' :
  related Γ Δ Δ' ->
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  typed (Γ ,,, Δ) T (tSort s) ->
  typed (Γ ,,, Δ') T' (tSort s') ->
  conv (Γ ,,, Δ) T T' (tSort s) ->
  conv (Γ ,,, Δ) t t' T ->
  conv Γ (it_mkLambda_or_LetIn Δ T s t) (it_mkLambda_or_LetIn Δ' T' s' t')
    (it_type_of_lambda_or_LetIn Δ (T, s)).1.
Proof.
  intro telescopes.
  induction telescopes as [|Δ Δ' na na' sd sd' A A' rest ih names sorts
    domain_sort domain_sort' binder domains|Δ Δ' na na' sd sd' A A' value value'
    rest ih names sorts domain_sort domain_sort' binder domains values] in t, t', T, T', s, s' |- *.
  - intros _ _ _ _ _ _ terms. exact terms.
  - intros result_sort result_sort' result_sorts sorted sorted' types terms.
    cbn [it_mkLambda_or_LetIn it_type_of_lambda_or_LetIn fold_left mkLambda_or_LetIn
      type_of_lambda_or_LetIn decl_body decl_name decl_sort decl_type vass].
    apply ih.
    + now apply wf_sort_product.
    + now apply wf_sort_product.
    + now apply compare_sort_product.
    + now apply type_Prod.
    + eapply type_Prod; [|exact sorted'].
      exact (All_local_env_tip (typing_wf_local _ _ _ _ _ sorted')).2.
    + eapply conv_Prod; eassumption.
    + eapply conv_Lambda; eassumption.
  - intros result_sort result_sort' result_sorts sorted sorted' types terms.
    cbn [it_mkLambda_or_LetIn it_type_of_lambda_or_LetIn fold_left mkLambda_or_LetIn
      type_of_lambda_or_LetIn decl_body decl_name decl_sort decl_type vdef].
    apply ih; [exact result_sort|exact result_sort'|exact result_sorts| | | |].
    + exact (sorted_let_subst _ _ _ _ _ _ _ sorted).
    + exact (sorted_let_subst _ _ _ _ _ _ _ sorted').
    + assert (right_value_typed : typed (Γ ,,, Δ') value' A').
      { exact (unlift_TermTyp (All_local_env_tip (typing_wf_local _ _ _ _ _ sorted')).2). }
      assert (left_value_typed : typed (Γ ,,, Δ) value A) by exact (unlift_TermTyp binder).
      assert (local_left : local (Γ ,,, Δ)).
      { exact (All_local_env_tip (typing_wf_local _ _ _ _ _ sorted)).1. }
      assert (local_right : local (Γ ,,, Δ')).
      { exact (All_local_env_tip (typing_wf_local _ _ _ _ _ sorted')).1. }
      pose proof (telescope_comparison_transport_right_to_left scheme Σ insert compare_insert
        no_constructor Γ Δ Δ' rest local_left local_right) as transport.
      assert (right_value_in_left : typed (Γ ,,, Δ) value' A')
        by exact (transport.2.1 [] _ _ right_value_typed).
      assert (right_sorted_in_left :
        typed (Γ ,,, Δ ,, vdef na' sd' value' A') T' (tSort s')).
      { exact (transport.2.1 [vdef na' sd' value' A'] _ _ sorted'). }
      assert (heads : related (Γ ,,, Δ) [vdef na sd value A] [vdef na' sd' value' A']).
      { constructor; try assumption. constructor. }
      exact (compare_terminal_after_binder scheme Σ insert compare_insert substitute compare_substitute
        no_constructor (Γ ,,, Δ) (vdef na sd value A) (vdef na' sd' value' A') [] []
        value value' T T' s s' result_sort result_sort' result_sorts heads
        (telescope_comparison_nil _ _ _) sorted right_sorted_in_left types
        left_value_typed right_value_in_left values ltac:(intros ? body_eq; now injection body_eq)).
    + eapply conv_LetIn; eassumption.
Qed.

(** Use the uncontracted product telescope as the common type of the two
    abstractions. This is the type the eliminator signature expects. *)
Lemma cumul_telescope_lambdas_at_products Γ Δ Δ' t t' T T' s s' :
  related Γ Δ Δ' ->
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  typed (Γ ,,, Δ) T (tSort s) ->
  typed (Γ ,,, Δ') T' (tSort s') ->
  conv (Γ ,,, Δ) T T' (tSort s) ->
  conv (Γ ,,, Δ) t t' T ->
  conv Γ (it_mkLambda_or_LetIn Δ T s t) (it_mkLambda_or_LetIn Δ' T' s' t')
    (it_mkProd_or_LetIn Δ s T).
Proof.
  intros telescopes result_sort result_sort' result_sorts sorted sorted' types terms.
  pose proof (telescope_left_stored_sorts _ _ _ telescopes) as valid_sorts.
  eapply conv_Conv.
  - eapply cumul_telescope_lambdas; eassumption.
  - now apply type_annotated_prod.
  - apply annotated_lambda_type_prod; [exact sorted_let_subst|exact valid_sorts|exact result_sort|exact sorted].
Qed.
End ComparedLambdaTelescopes.

Section ComparedMotiveTelescopes.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation comp := (convSpec0 scheme (typing scheme) Σ).
Local Abbreviation conv Γ t u T := (comp Γ t u T).
Local Abbreviation related := (telescope_comparison scheme Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation valid_sorts := (All (fun declaration : context_decl => wf_sort Σ declaration.(decl_sort))).

(** Binder names can differ while their annotations have the same types,
    values, sorts and relevance. *)
Lemma telescope_comparison_names Γ Δ Δ' :
  All2 same_decl_up_to_name Δ Δ' ->
  valid_sorts Δ ->
  local (Γ ,,, Δ) ->
  related Γ Δ Δ'.
Proof.
  intros names. induction names as
    [|[na [value|] A sd] [na' body' A' sd'] Δ Δ' same rest ih]; try constructor.
  all: intros sorts formed.
  all: destruct same as [same_body [same_type [same_sort relevance]]];
    cbn in same_body, same_type, same_sort; subst body' A' sd'.
  all: destruct (All_local_env_tip formed) as [formed_tail binder].
  all: inversion sorts as [|d tel sort_ok tail_sorts]; subst d tel.
  - eapply telescope_comparison_def; try eassumption; try apply eq_sort_refl.
    + now apply ih.
    + exact (conv_Refl _ _ _ _ _ _ (unlift_TypUniv binder)).
    + exact (conv_Refl _ _ _ _ _ _ (unlift_TermTyp binder)).
  - eapply telescope_comparison_ass; try eassumption; try apply eq_sort_refl.
    + now apply ih.
    + exact (conv_Refl _ _ _ _ _ _ (unlift_TypUniv binder)).
Qed.

Local Lemma comparable_telescopes_stored_sorts Γ Δ Δ' :
  related Γ Δ Δ' -> valid_sorts Δ × valid_sorts Δ'.
Proof.
  induction 1; [now split; constructor|..];
    destruct IHX as [left right]; split; now constructor.
Qed.

Local Lemma names_stored_sorts Δ Δ' :
  All2 same_decl_up_to_name Δ Δ' ->
  valid_sorts Δ -> valid_sorts Δ'.
Proof.
  intros names. induction names as [|d d' Δ Δ' same rest ih].
  - constructor.
  - intros sorts. inversion sorts as [|? ? hd tl]; subst.
    destruct same as [_ [_ [same_sort _]]].
    constructor; [now rewrite <- same_sort|now apply ih].
Qed.

Local Lemma names_symmetric Δ Δ' :
  All2 same_decl_up_to_name Δ Δ' -> All2 same_decl_up_to_name Δ' Δ.
Proof.
  intros names. eapply All2_symmetry; [|exact names].
  intros d d' [body [domain [sort relevance]]].
  unfold same_decl_up_to_name, eq_binder_annot in *.
  repeat split; symmetry; assumption.
Qed.

Local Lemma same_names_subst_telescope values cutoff tel tel' :
  All2 same_decl_up_to_name tel tel' ->
  All2 same_decl_up_to_name (subst_telescope values cutoff tel) (subst_telescope values cutoff tel').
Proof.
  intros names. induction names in cutoff |- *; [constructor|].
  rw !subst_telescope_cons. constructor.
  - now apply same_decl_subst.
  - now apply IHnames.
Qed.

(** Renaming telescope binders preserves a checked argument walk. *)
Lemma ctx_inst_rename_telescope P Γ args tel tel' :
  ctx_inst P Γ args tel ->
  All2 same_decl_up_to_name tel tel' ->
  ctx_inst P Γ args tel'.
Proof.
  intros walk. induction walk in tel' |- *; intro names; depelim names.
  - constructor.
  - destruct y as [name body A sd].
    destruct s0 as [same_body [same_domain [same_sort _]]].
    cbn in same_body, same_domain, same_sort. subst body A sd.
    constructor; [exact t0|].
    apply IHwalk. now apply same_names_subst_telescope.
  - destruct y as [name body A sd].
    destruct s0 as [same_body [same_domain [same_sort _]]].
    cbn in same_body, same_domain, same_sort. subst body A sd.
    constructor. apply IHwalk. now apply same_names_subst_telescope.
Qed.

(** The same binder renaming preserves comparison of actual arguments. *)
Lemma cumul_ctx_inst_rename_telescope P Γ args args' tel tel' :
  conv_ctx_inst P Γ args args' tel ->
  All2 same_decl_up_to_name tel tel' ->
  conv_ctx_inst P Γ args args' tel'.
Proof.
  intros walk. induction walk in tel' |- *; intro names; depelim names.
  - constructor.
  - destruct y as [name body A sd].
    destruct s0 as [same_body [same_domain [same_sort _]]].
    cbn in same_body, same_domain, same_sort. subst body A sd.
    constructor; [exact c|].
    apply IHwalk. now apply same_names_subst_telescope.
  - destruct y as [name body A sd].
    destruct s0 as [same_body [same_domain [same_sort _]]].
    cbn in same_body, same_domain, same_sort. subst body A sd.
    constructor. apply IHwalk. now apply same_names_subst_telescope.
Qed.

Local Lemma compare_motive_result_sorts Γ s s' :
  local Γ -> wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  conv Γ (tSort s) (tSort s') (tSort (Sort.super s)).
Proof.
  intros formed left_sort right_sort sorted.
  eapply comparison_at_comparable_sort.
  - now apply wf_sort_super.
  - now apply wf_sort_super.
  - apply compare_sort_super. now symmetry.
  - now apply conv_Sort.
Qed.

Context (insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, comp Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).
Context (compare_substitute : forall Γ t u T, comp Γ t u T ->
  comparison_subst_pred scheme Σ Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** Compare the two focused motives, which use names from the source matches,
    at the product type built with the original names of the declaration. *)
Lemma cumul_focused_motives Γ raw raw' named named' body body' s s' :
  related Γ raw raw' ->
  All2 same_decl_up_to_name raw named ->
  All2 same_decl_up_to_name raw' named' ->
  local (Γ ,,, raw) ->
  local (Γ ,,, raw') ->
  local (Γ ,,, named') ->
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  conv (Γ ,,, named) body body' (tSort s) ->
  related Γ named named' ×
  conv Γ (it_mkLambda_or_LetIn named (tSort s) (Sort.super s) body)
    (it_mkLambda_or_LetIn named' (tSort s') (Sort.super s') body')
    (it_mkProd_or_LetIn named (Sort.super s) (tSort s)) ×
  conv Γ (it_mkLambda_or_LetIn named (tSort s) (Sort.super s) body)
    (it_mkLambda_or_LetIn named' (tSort s') (Sort.super s') body')
    (it_mkProd_or_LetIn raw (Sort.super s) (tSort s)).
Proof.
  intros raw_contexts left_names right_names raw_local raw_local' named_local'
    result_sort result_sort' sorts bodies.
  pose proof (cumulSpec0_wf_local _ _ _ _ _ _ bodies) as named_local.
  destruct (comparable_telescopes_stored_sorts _ _ _ raw_contexts) as [raw_sorts raw_sorts'].
  pose proof (names_stored_sorts _ _ left_names raw_sorts) as named_sorts.
  assert (remove_names : related Γ named raw).
  { apply telescope_comparison_names; try assumption. now apply names_symmetric. }
  assert (give_names' : related Γ raw' named').
  { now apply telescope_comparison_names. }
  assert (named_contexts : related Γ named named').
  { eapply (telescope_comparison_trans scheme Σ insert compare_insert no_constructor).
    - exact remove_names.
    - eapply (telescope_comparison_trans scheme Σ insert compare_insert no_constructor);
        eassumption. }
  assert (named_type : typed (Γ ,,, named) (tSort s) (tSort (Sort.super s))) by now apply type_Sort.
  assert (named_type' : typed (Γ ,,, named') (tSort s') (tSort (Sort.super s'))) by now apply type_Sort.
  pose proof (wf_sort_super s result_sort) as super_valid.
  pose proof (wf_sort_super s' result_sort') as super_valid'.
  assert (supers : compare_sort Σ Conv (Sort.super s) (Sort.super s')) by now apply compare_sort_super.
  assert (returned_sorts : conv (Γ ,,, named) (tSort s) (tSort s') (tSort (Sort.super s))).
  { now apply compare_motive_result_sorts. }
  pose proof (cumul_telescope_lambdas_at_products scheme Σ insert compare_insert substitute compare_substitute
    no_constructor Γ named named' body body' (tSort s) (tSort s') (Sort.super s) (Sort.super s')
    named_contexts super_valid super_valid' supers named_type named_type' returned_sorts bodies)
    as motives.
  split; [exact named_contexts|]. split; [exact motives|].
  eapply conv_Conv; [exact motives| |].
  - apply type_annotated_prod; [exact raw_sorts|exact super_valid|now apply type_Sort].
  - rw (same_decls_sort_of_prod raw named (Sort.super s) left_names).
    eapply cumul_telescope_products; try eassumption; [apply eq_sort_refl|].
    now apply conv_Refl.
Qed.
(** Applying compared motives to the indices and scrutinee compares the
    result types used in the unused motives of a mutual eliminator. *)
Lemma cumul_focused_motive_results Γ raw raw' named named' body body' s s' args args' :
  related Γ named named' ->
  All2 same_decl_up_to_name raw named ->
  All2 same_decl_up_to_name raw' named' ->
  local (Γ ,,, named) ->
  local (Γ ,,, named') ->
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  ctx_inst typed Γ args (List.rev raw) ->
  ctx_inst typed Γ args' (List.rev raw') ->
  conv_ctx_inst (fun Δ t u T => conv Δ t u T) Γ args args' (List.rev raw) ->
  let motive := it_mkLambda_or_LetIn named (tSort s) (Sort.super s) body in
  let motive' := it_mkLambda_or_LetIn named' (tSort s') (Sort.super s') body' in
  conv Γ motive motive' (it_mkProd_or_LetIn named (Sort.super s) (tSort s)) ->
  conv Γ (mkApps motive (app_spine named (Sort.super s) (tSort s) args))
    (mkApps motive' (app_spine named' (Sort.super s') (tSort s') args')) (tSort s).
Proof.
  intros named_contexts names names' local_named local_named' result_sort result_sort'
    sorts raw_walk raw_walk' raw_compare motive motive' heads.
  assert (wf_s : wf_sort Σ (Sort.super s)) by now apply wf_sort_super.
  assert (wf_s' : wf_sort Σ (Sort.super s')) by now apply wf_sort_super.
  assert (supers : compare_sort Σ Conv (Sort.super s) (Sort.super s')) by now apply compare_sort_super.
  assert (left_sorted : typed (Γ ,,, named) (tSort s) (tSort (Sort.super s))) by now apply type_Sort.
  assert (right_sorted : typed (Γ ,,, named') (tSort s') (tSort (Sort.super s'))) by now apply type_Sort.
  assert (terminals : conv (Γ ,,, named) (tSort s) (tSort s') (tSort (Sort.super s))).
  { now apply compare_motive_result_sorts. }
  assert (walk : ctx_inst typed Γ args (List.rev named)).
  { eapply ctx_inst_rename_telescope; [exact raw_walk|now apply All2_rev]. }
  assert (walk' : ctx_inst typed Γ args' (List.rev named')).
  { eapply ctx_inst_rename_telescope; [exact raw_walk'|now apply All2_rev]. }
  assert (arguments : conv_ctx_inst (fun Δ t u T => conv Δ t u T) Γ args args' (List.rev named)).
  { eapply cumul_ctx_inst_rename_telescope; [exact raw_compare|now apply All2_rev]. }
  destruct (cumul_app_spine_related scheme Σ insert compare_insert substitute compare_substitute
    no_constructor Γ _ _ _ _ _ _ _ _ _ _ wf_s wf_s' supers named_contexts left_sorted
    right_sorted terminals walk walk' arguments heads) as [values [_ computed]].
  exact computed.
Qed.
End ComparedMotiveTelescopes.
