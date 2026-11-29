(* Distributed under the terms of the MIT license. *)
(** Congruence of checked telescope substitutions. *)
From Stdlib Require Import Lia ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PElim Require Import PElimTyping PElimTypingProperties PElimWeakening
  PElimLiftSubst PElimSubstitution PElimAnnotatedSpine PElimContextConversion.
From MetaRocq.PElim.Syntax Require Import PElimTelescopeSubstitution.
Import PElimEnvTyping PElimCumulativitySpec PElimLookup.

(** A substitution on the ambient context acts on every entry produced by
    a spine walk, including the values obtained from its definition binders. *)
Lemma spine_substitution_commute_subst tel args acc τ values k :
  spine_substitution tel args acc = Some τ ->
  spine_substitution (subst_telescope values (#|acc| + k) tel)
    (map (subst values k) args) (map (subst values k) acc) =
  Some (map (subst values k) τ).
Proof.
  induction tel as [|[na [body|] A s] tel ih] in args, acc, τ |- *.
  - destruct args; cbn; [|discriminate]. intros [= <-]. reflexivity.
  - cbn [spine_substitution decl_body]. intro found.
    rw subst_telescope_cons. cbn [spine_substitution subst_decl map_decl decl_body].
    pose proof (ih _ _ _ found) as moved.
    cbn [length map] in moved.
    rw (distr_subst values acc body k) in moved.
    exact moved.
  - destruct args as [|arg args]; [discriminate|].
    cbn [spine_substitution decl_body]. intro found.
    rw subst_telescope_cons. cbn [map spine_substitution subst_decl map_decl decl_body].
    exact (ih _ _ _ found).
Qed.

Section CheckedSubstitution.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing scheme Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).

(** Substitute all arguments of a checked spine into a judgment under its
    original telescope. Each intermediate telescope is checked by local
    substitution, including those with definition binders. *)
Lemma typing_subst_spine Γ args tel t T :
  ctx_inst typed Γ args tel ->
  typed (List.rev tel ++ Γ) t T ->
  ∑ τ, spine_substitution tel args [] = Some τ ×
    typed Γ (subst0 τ t) (subst0 τ T).
Proof.
  intro walk. induction walk as [|na sd A arg args tel arg_typed walk ih|
    na sd value A args tel walk ih] in t, T |- *.
  - cbn. intros checked. exists []. now rw !subst_empty.
  - intro checked.
    assert (original : local (List.rev tel ++ vass na sd A :: Γ)).
    { pose proof (typing_wf_local _ _ _ _ _ checked) as w. cbn [List.rev] in w.
      now rw -app_assoc in w. }
    pose proof (wf_local_subst_singleton _ _ substitute Γ (List.rev tel)
      (vass na sd A) arg arg_typed ltac:(discriminate) original) as formed.
    pose proof (substitute _ _ _ checked Γ (List.rev tel)
      (vass na sd A) arg ltac:(cbn [List.rev]; now rw -app_assoc)
      arg_typed ltac:(discriminate) formed) as moved.
    rw -rev_subst_telescope List.length_rev in moved.
    destruct (ih _ _ moved) as [entries [made instantiate]].
    exists (entries ++ [arg]). split.
    + cbn [spine_substitution decl_body].
      pose proof (spine_substitution_substituted_telescope tel args [] [arg]) as commutes.
      now rw /= made in commutes.
    + destruct (spine_substitution_lengths _ _ _ _ made) as [_ count].
      rw Nat.add_0_r /subst_telescope mapi_length in count.
      now rw !subst_app_simpl count !Nat.add_0_l.
  - intro checked.
    assert (original : local (List.rev tel ++ vdef na sd value A :: Γ)).
    { pose proof (typing_wf_local _ _ _ _ _ checked) as w. cbn [List.rev] in w.
      now rw -app_assoc in w. }
    pose proof (All_local_env_app_inv original).1 as base.
    pose proof (All_local_env_tip base).2.1 as value_typed.
    assert (stored : forall body, decl_body (vdef na sd value A) = Some body -> value = body).
    { intros body same. now injection same. }
    pose proof (wf_local_subst_singleton _ _ substitute Γ (List.rev tel)
      (vdef na sd value A) value value_typed stored original) as formed.
    pose proof (substitute _ _ _ checked Γ (List.rev tel)
      (vdef na sd value A) value ltac:(cbn [List.rev]; now rw -app_assoc)
      value_typed stored formed) as moved.
    rw -rev_subst_telescope List.length_rev in moved.
    destruct (ih _ _ moved) as [entries [made instantiate]].
    exists (entries ++ [value]). split.
    + cbn [spine_substitution decl_body vdef]. rw subst_empty.
      pose proof (spine_substitution_substituted_telescope tel args [] [value]) as commutes.
      now rw /= made in commutes.
    + destruct (spine_substitution_lengths _ _ _ _ made) as [_ count].
      rw Nat.add_0_r /subst_telescope mapi_length in count.
      now rw !subst_app_simpl count !Nat.add_0_l.
Qed.
End CheckedSubstitution.

Section PairedSubstitutions.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (PElimTyping.typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation valid_sorts := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).

Context (insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

Local Lemma ctx_inst_ambient P Q Γ Γ' args tel :
  ctx_inst P Γ args tel ->
  (forall t T, P Γ t T -> Q Γ' t T) ->
  ctx_inst Q Γ' args tel.
Proof. intros walk move; induction walk; constructor; auto. Qed.

Local Lemma substituting_lifted_arguments value args :
  map (subst0 [value]) (map (lift0 1) args) = args.
Proof.
  rw map_map. transitivity (map (fun t => t) args); [|apply map_id].
  apply map_ext. exact (subst_lift_cancel [value] 0).
Qed.

Local Lemma substituted_telescope_sort_valid value tel :
  valid_sorts tel -> valid_sorts (subst_telescope [value] 0 tel).
Proof.
  generalize 0. intros k valid.
  induction valid in k |- *; [constructor|].
  rw subst_telescope_cons. now constructor.
Qed.

(** Compare two substitutions which differ only at the oldest definition.
    First restore the checked applications above the definition, then
    substitute each of its convertible values. *)
Lemma compared_spine_subst_oldest_definition Γ na sd A value replacement tel args B s :
  wf_sort Σ sd -> wf_sort Σ s ->
  valid_sorts tel ->
  typed Γ replacement A -> compared Γ value replacement A ->
  typed (List.rev tel ++ vdef na sd value A :: Γ) B (tSort s) ->
  ctx_inst typed Γ args (subst_telescope [value] 0 tel) ->
  ∑ values values',
    spine_substitution tel args [value] = Some values ×
    spine_substitution tel args [replacement] = Some values' ×
    ctx_inst typed Γ args (subst_telescope [replacement] 0 tel) ×
    compared Γ (subst0 values B) (subst0 values' B) (tSort s).
Proof.
  intros domain_sort result_sort tel_sorts replacement_typed values B_typed left_walk.
  pose (left := vdef na sd value A).
  pose (right := vdef na sd replacement A).
  pose proof (typing_wf_local _ _ _ _ _ B_typed) as formed.
  pose proof (All_local_env_app_inv formed).1 as left_formed.
  assert (right_formed : local (right :: Γ)).
  { destruct (All_local_env_tip left_formed) as [outer [_ sorting]].
    apply localenv_cons_def; [exact outer|exact (replacement_typed, sorting)]. }
  assert (restored : ctx_inst typed (left :: Γ) (map (lift0 1) args) tel).
  { apply (ctx_inst_of_substituted_definition scheme
      Σ insert substitute Γ na sd value A); try assumption.
    intros T q sort_valid sorted.
    split.
    - pose proof (typing_subst0_definition _ _ substitute Γ na sd A value T (tSort q)
        sorted) as reduced.
      exact (insert _ _ _ reduced Γ [] left eq_refl left_formed).
    - eapply unfold_newest_definition_sorted; eassumption. }
  assert (restored_right : ctx_inst typed (right :: Γ) (map (lift0 1) args) tel).
  { eapply ctx_inst_ambient; [exact restored|].
    intros t T checked.
    eapply (definition_context_change_typing_comparison _ _ compare_insert no_constructor).1;
      [exact checked|now constructor|exact right_formed]. }
  assert (right_walk : ctx_inst typed Γ args (subst_telescope [replacement] 0 tel)).
  { rewrite <- (substituting_lifted_arguments replacement args).
    eapply ctx_inst_subst_transport; [|exact restored_right].
    intros t T checked. exact (typing_subst0_definition _ _ substitute Γ na sd A replacement t T checked). }
  destruct (typing_subst_spine scheme Σ substitute
    _ _ _ _ _ restored B_typed) as [entries [entries_at instantiated]].
  change (typed (left :: Γ) (subst0 entries B) (tSort s)) in instantiated.
  pose proof (definition_context_change_subst0_sorted
    scheme Σ compare_insert no_constructor
    Γ na sd A (subst0 entries B) s value replacement
    domain_sort result_sort replacement_typed values instantiated) as comparison.
  assert (rewrite_entries : forall v,
    spine_substitution tel args [v] =
    Some (map (subst0 [v]) entries ++ [v])).
  { intros v.
    pose proof (spine_substitution_commute_subst _ _ _ _ [v] 0 entries_at) as commutes.
    cbn [length Nat.add map] in commutes.
    rw substituting_lifted_arguments in commutes.
    pose proof (spine_substitution_substituted_telescope tel args [] [v]) as computed.
    now rw /= commutes in computed. }
  exists (map (subst0 [value]) entries ++ [value]),
    (map (subst0 [replacement]) entries ++ [replacement]).
  repeat split; try apply rewrite_entries; try exact right_walk.
  destruct (spine_substitution_lengths _ _ _ _ entries_at) as [_ entry_length].
  rw Nat.add_0_r in entry_length.
  rw !subst_app_simpl !Nat.add_0_l !length_map.
  now rw !distr_subst !Nat.add_0_r in comparison.
Qed.
(** Remove the oldest checked binder from a typing derivation under a
    telescope while preserving the context for the remaining binders. *)
Local Lemma typing_subst_oldest Γ binder tel value t T :
  typed Γ value binder.(decl_type) ->
  (forall b, binder.(decl_body) = Some b -> value = b) ->
  typed (List.rev tel ++ binder :: Γ) t T ->
  typed (List.rev (subst_telescope [value] 0 tel) ++ Γ)
    (subst [value] #|tel| t) (subst [value] #|tel| T).
Proof.
  intros checked_value stores checked.
  pose proof (typing_wf_local _ _ _ _ _ checked) as formed.
  pose proof (wf_local_subst_singleton _ _ substitute Γ (List.rev tel)
    binder value checked_value stores formed) as removed.
  pose proof (substitute _ _ _ checked Γ (List.rev tel) binder value eq_refl
    checked_value stores removed) as moved.
  now rw -rev_subst_telescope List.length_rev in moved.
Qed.

(** Comparison of two complete instantiations of one telescope. An earlier
    argument changes the expected types of later ones. Each comparison is
    checked at the type instantiated by its predecessors on the left. *)
Lemma compared_spine_substitutions Γ tel args args' B s :
  wf_sort Σ s ->
  valid_sorts tel ->
  typed (List.rev tel ++ Γ) B (tSort s) ->
  conv_ctx_inst (fun Δ t u A => typed Δ t A × typed Δ u A × compared Δ t u A)
    Γ args args' tel ->
  ∑ values values',
    spine_substitution tel args [] = Some values ×
    spine_substitution tel args' [] = Some values' ×
    ctx_inst typed Γ args tel × ctx_inst typed Γ args' tel ×
    compared Γ (subst0 values B) (subst0 values' B) (tSort s).
Proof.
  intros result_sort tel_sorts sorted arguments.
  induction arguments as [|na sd A arg arg' args args' tel arg_comparison arguments ih|
    na sd value A args args' tel arguments ih] in B, sorted, tel_sorts |- *.
  - exists [], []. repeat split; try constructor.
    rw !subst_empty. now apply conv_Refl.
  - destruct arg_comparison as [arg_typed [arg_typed' compared_args]].
    assert (domain_sort : wf_sort Σ sd) by now depelim tel_sorts.
    assert (tail_sorts : valid_sorts tel) by now depelim tel_sorts.
    assert (B_under_head : typed (List.rev tel ++ vass na sd A :: Γ) B (tSort s)).
    { cbn [List.rev] in sorted. now rw -app_assoc in sorted. }
    pose proof (typing_subst_oldest Γ (vass na sd A) tel arg B (tSort s)
      arg_typed ltac:(discriminate) B_under_head) as first_substituted.
    change (typed (List.rev (subst_telescope [arg] 0 tel) ++ Γ)
      (subst [arg] #|tel| B) (tSort s)) in first_substituted.
    destruct (ih _ (substituted_telescope_sort_valid arg _ tail_sorts) first_substituted)
      as [tail_values [intermediate [tail_at [intermediate_at [left_walk [bridge_walk bridge]]]]]].
    pose proof (assumption_to_definition_typing scheme
      Σ insert compare_insert no_constructor Γ (List.rev tel) na sd A arg B (tSort s)
      arg_typed B_under_head) as definition_sorted.
    destruct (compared_spine_subst_oldest_definition Γ na sd A arg arg' tel args' B s
      domain_sort result_sort tail_sorts arg_typed' compared_args definition_sorted bridge_walk)
      as [bridge_full [right_full [bridge_at [right_at [right_walk last]]]]].
    pose proof (spine_substitution_substituted_telescope tel args' [] [arg]) as combine_bridge.
    cbn [length] in combine_bridge. rw intermediate_at /= bridge_at in combine_bridge.
    injection combine_bridge as ->.
    exists (tail_values ++ [arg]), right_full.
    pose proof (spine_substitution_substituted_telescope tel args [] [arg]) as combine_left.
    cbn [length] in combine_left. rw tail_at /= in combine_left.
    repeat split; try assumption; try now constructor.
    destruct (spine_substitution_lengths _ _ _ _ tail_at) as [_ left_length].
    destruct (spine_substitution_lengths _ _ _ _ intermediate_at) as [_ middle_length].
    rw Nat.add_0_r /subst_telescope mapi_length in left_length, middle_length.
    eapply conv_Trans; [exact (typing_wf_local _ _ _ _ _ arg_typed)| |exact last].
    now rw !subst_app_simpl !Nat.add_0_l left_length middle_length.
  - assert (tail_sorts : valid_sorts tel) by now depelim tel_sorts.
    assert (B_under_head : typed (List.rev tel ++ vdef na sd value A :: Γ) B (tSort s)).
    { cbn [List.rev] in sorted. now rw -app_assoc in sorted. }
    pose proof (typing_wf_local _ _ _ _ _ B_under_head) as formed.
    pose proof (All_local_env_app_inv formed).1 as base.
    pose proof (All_local_env_tip base).2.1 as value_typed.
    assert (stored : forall body, decl_body (vdef na sd value A) = Some body -> value = body).
    { intros body same. now injection same. }
    pose proof (typing_subst_oldest Γ (vdef na sd value A) tel value B (tSort s)
      value_typed stored B_under_head) as first_substituted.
    change (typed (List.rev (subst_telescope [value] 0 tel) ++ Γ)
      (subst [value] #|tel| B) (tSort s)) in first_substituted.
    destruct (ih _ (substituted_telescope_sort_valid value _ tail_sorts) first_substituted)
      as [tail_values [tail_values' [tail_at [tail_at' [left_walk [right_walk comparison]]]]]].
    exists (tail_values ++ [value]), (tail_values' ++ [value]).
    pose proof (spine_substitution_substituted_telescope tel args [] [value]) as combine_left.
    pose proof (spine_substitution_substituted_telescope tel args' [] [value]) as combine_right.
    cbn [length] in combine_left, combine_right; rw tail_at /= in combine_left; rw tail_at' /= in combine_right.
    cbn [spine_substitution decl_body vdef]. rw subst_empty.
    repeat split; try eassumption; try now constructor.
    destruct (spine_substitution_lengths _ _ _ _ tail_at) as [_ left_length].
    destruct (spine_substitution_lengths _ _ _ _ tail_at') as [_ right_length].
    rw Nat.add_0_r /subst_telescope mapi_length in left_length, right_length.
    now rw !subst_app_simpl !Nat.add_0_l left_length right_length.
Qed.
End PairedSubstitutions.

Section ComparisonSubstitution.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing scheme Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).

Context (substitute_comparison : forall Γ t u T, compared Γ t u T ->
  comparison_subst_pred scheme Σ Γ t u T).

(** Apply a checked telescope substitution to a comparison in the telescope. *)
Lemma comparison_subst_spine Γ args tel t u T :
  ctx_inst typed Γ args tel ->
  compared (List.rev tel ++ Γ) t u T ->
  ∑ τ, spine_substitution tel args [] = Some τ ×
    compared Γ (subst0 τ t) (subst0 τ u) (subst0 τ T).
Proof.
  intro walk. induction walk as [|na sd A arg args tel arg_typed walk ih|
    na sd value A args tel walk ih] in t, u, T |- *.
  - cbn. intros checked. exists []. now rw !subst_empty.
  - intro checked.
    assert (original : local (List.rev tel ++ vass na sd A :: Γ)).
    { pose proof (cumulSpec0_wf_local _ _ _ _ _ _ checked) as w. cbn [List.rev] in w.
      now rw -app_assoc in w. }
    pose proof (wf_local_subst_singleton _ _ substitute Γ (List.rev tel)
      (vass na sd A) arg arg_typed ltac:(discriminate) original) as formed.
    pose proof (substitute_comparison _ _ _ _ checked Γ (List.rev tel)
      (vass na sd A) arg ltac:(cbn [List.rev]; now rw -app_assoc)
      arg_typed ltac:(discriminate) formed) as moved.
    rw -rev_subst_telescope List.length_rev in moved.
    destruct (ih _ _ _ moved) as [entries [made instantiate]].
    exists (entries ++ [arg]). split.
    + cbn [spine_substitution decl_body].
      pose proof (spine_substitution_substituted_telescope tel args [] [arg]) as commutes.
      now rw /= made in commutes.
    + destruct (spine_substitution_lengths _ _ _ _ made) as [_ count].
      rw Nat.add_0_r /subst_telescope mapi_length in count.
      now rw !subst_app_simpl count !Nat.add_0_l.
  - intro checked.
    assert (original : local (List.rev tel ++ vdef na sd value A :: Γ)).
    { pose proof (cumulSpec0_wf_local _ _ _ _ _ _ checked) as w. cbn [List.rev] in w.
      now rw -app_assoc in w. }
    pose proof (All_local_env_app_inv original).1 as base.
    pose proof (All_local_env_tip base).2.1 as value_typed.
    assert (stored : forall body, decl_body (vdef na sd value A) = Some body -> value = body).
    { intros body same. now injection same. }
    pose proof (wf_local_subst_singleton _ _ substitute Γ (List.rev tel)
      (vdef na sd value A) value value_typed stored original) as formed.
    pose proof (substitute_comparison _ _ _ _ checked Γ (List.rev tel)
      (vdef na sd value A) value ltac:(cbn [List.rev]; now rw -app_assoc)
      value_typed stored formed) as moved.
    rw -rev_subst_telescope List.length_rev in moved.
    destruct (ih _ _ _ moved) as [entries [made instantiate]].
    exists (entries ++ [value]). split.
    + cbn [spine_substitution decl_body vdef]. rw subst_empty.
      pose proof (spine_substitution_substituted_telescope tel args [] [value]) as commutes.
      now rw /= made in commutes.
    + destruct (spine_substitution_lengths _ _ _ _ made) as [_ count].
      rw Nat.add_0_r /subst_telescope mapi_length in count.
      now rw !subst_app_simpl count !Nat.add_0_l.
Qed.
End ComparisonSubstitution.

Section TypedDefinitionExpansion.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (PElimTyping.typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).

Context (insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** Two convertible values can instantiate one checked let body. The
    comparison retains the result type computed with the left value. *)
Lemma definition_context_change_subst0_typed Γ na sd A value replacement t T s :
  wf_sort Σ sd ->
  wf_sort Σ s ->
  typed Γ replacement A ->
  compared Γ value replacement A ->
  typed (vdef na sd value A :: Γ) T (tSort s) ->
  typed (vdef na sd value A :: Γ) t T ->
  compared Γ (subst0 [value] t) (subst0 [replacement] t) (subst0 [value] T).
Proof.
  intros domain_sort result_sort replacement_typed values sorted body_typed.
  destruct (All_local_env_tip (typing_wf_local _ _ _ _ _ sorted)) as [formed binder].
  assert (right_binder : lift_typing1 typed Γ
    (Judge (Some replacement) A (Some sd) (Some na.(binder_relevance)))).
  { exact (replacement_typed, binder.2). }
  assert (right_formed : local (vdef na sd replacement A :: Γ)).
  { now apply localenv_cons_def. }
  assert (right_sorted : typed (vdef na sd replacement A :: Γ) T (tSort s)).
  { eapply (definition_context_change_typing_comparison _ _ compare_insert no_constructor).1;
      [exact sorted|now constructor|exact right_formed]. }
  assert (right_body : typed (vdef na sd replacement A :: Γ) t T).
  { eapply (definition_context_change_typing_comparison _ _ compare_insert no_constructor).1;
      [exact body_typed|now constructor|exact right_formed]. }
  pose proof (typing_subst0_definition _ _ substitute Γ na sd A value T (tSort s) sorted)
    as left_sorted.
  pose proof (definition_context_change_subst0_sorted _ _ compare_insert no_constructor
    Γ na sd A T s value replacement domain_sort result_sort replacement_typed values sorted)
    as compared_types.
  assert (lets : compared Γ (tLetIn na sd value A t T) (tLetIn na sd replacement A t T)
    (subst0 [value] T)).
  { eapply conv_LetIn.
    - reflexivity.
    - apply eq_sort_refl.
    - exact domain_sort.
    - exact binder.
    - exact values.
    - exact (conv_Refl _ _ _ _ _ _ (unlift_TypUniv binder)).
    - now apply conv_Refl.
    - now apply conv_Refl. }
  eapply conv_Trans; [exact formed| |].
  - apply conv_Sym. eapply conv_zeta with (sB := s); eassumption.
  - eapply conv_Trans; [exact formed|exact lets|].
    eapply conv_Conv with (s := s).
    + eapply conv_zeta with (sB := s); eassumption.
    + exact left_sorted.
    + now apply conv_Sym.
Qed.

(** Unfold the newest definition in the term, retaining its original type.
    A copy of the binder lets native zeta compare the let variable and value. *)
Lemma unfold_newest_definition_typed Γ na sd A value t T s :
  wf_sort Σ sd ->
  wf_sort Σ s ->
  typed (vdef na sd value A :: Γ) T (tSort s) ->
  typed (vdef na sd value A :: Γ) t T ->
  compared (vdef na sd value A :: Γ) t
    (lift0 1 (subst0 [value] t)) T.
Proof.
  intros domain_sort sorted_s sorted checked.
  pose (d := vdef na sd value A).
  pose (scope := d :: Γ).
  pose proof (typing_wf_local _ _ _ _ _ sorted) as formed.
  pose proof (wf_local_insert_context _ _ insert Γ [d] [d] formed formed) as copied.
  pose proof (insert _ _ _ sorted Γ [d] d eq_refl copied) as copied_type.
  pose proof (insert _ _ _ checked Γ [d] d eq_refl copied) as copied_checked.
  change (typed (vdef na sd (lift0 1 value) (lift0 1 A) :: scope)
    (lift 1 1 T) (tSort s)) in copied_type.
  change (typed (vdef na sd (lift0 1 value) (lift0 1 A) :: scope)
    (lift 1 1 t) (lift 1 1 T)) in copied_checked.
  assert (rel_typed : typed scope (tRel 0) (lift0 1 A)).
  { now eapply type_Rel with (decl := d). }
  assert (unfolded : compared scope (tRel 0) (lift0 1 value) (lift0 1 A)).
  { eapply conv_rel with (decl := d); eassumption || reflexivity. }
  assert (alias_local : local (vdef na sd (tRel 0) (lift0 1 A) :: scope)).
  { destruct (All_local_env_tip (typing_wf_local _ _ _ _ _ copied_type)) as [_ [_ sorting]].
    apply localenv_cons_def; [exact formed|exact (rel_typed, sorting)]. }
  assert (alias_body : typed (vdef na sd (tRel 0) (lift0 1 A) :: scope)
    (lift 1 1 t) (lift 1 1 T)).
  { eapply (definition_context_change_typing_comparison _ _ compare_insert no_constructor).1;
      [exact copied_checked|constructor; now apply conv_Sym|exact alias_local]. }
  assert (alias_type : typed (vdef na sd (tRel 0) (lift0 1 A) :: scope)
    (lift 1 1 T) (tSort s)).
  { eapply (definition_context_change_typing_comparison _ _ compare_insert no_constructor).1;
      [exact copied_type|constructor; now apply conv_Sym|exact alias_local]. }
  pose proof (typing_lift_prefix _ _ insert Γ [d] value A formed
    (All_local_env_tip formed).2.1) as stored.
  pose proof (definition_context_change_subst0_typed scope na sd (lift0 1 A)
    (tRel 0) (lift0 1 value) (lift 1 1 t) (lift 1 1 T) s domain_sort sorted_s
    stored unfolded alias_type alias_body) as equal_substitutions.
  assert (alias_eq : forall u, subst0 [tRel 0] (lift 1 1 u) = u).
  { intro u. exact (eq_trans (subst_lift_oldest_assumption u 0 0) (lift_zero 0 u)). }
  rw !alias_eq -(distr_lift_subst t [value] 1 0) in equal_substitutions.
  exact equal_substitutions.
Qed.
End TypedDefinitionExpansion.

Lemma subst_lift_all_local_variables n t :
  subst0 (map tRel (seq 0 n)) (lift n n t) = t.
Proof.
  induction n as [|n ih].
  - cbn [seq map]. now rw subst_empty lift_zero.
  - rw seq_S map_app subst_app_simpl length_map length_seq Nat.add_0_l.
    cbn [map Nat.add]. now rw subst_lift_oldest_assumption.
Qed.

Section FullVariableInstantiation.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (PElimTyping.typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation valid_sorts := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).

Context (insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** A full instantiation supplies an argument for each binder. For a
    definition binder its argument compares with the stored value. *)
Inductive full_ctx_inst (Γ : context) : list term -> context -> Type :=
| full_ctx_inst_nil : full_ctx_inst Γ [] []
| full_ctx_inst_cons d arg args tel :
    typed Γ arg d.(decl_type) ->
    (forall body, d.(decl_body) = Some body -> compared Γ arg body d.(decl_type)) ->
    full_ctx_inst Γ args (subst_telescope [arg] 0 tel) ->
    full_ctx_inst Γ (arg :: args) (d :: tel).

Derive Signature for full_ctx_inst.

Lemma full_ctx_inst_length Γ args tel :
  full_ctx_inst Γ args tel -> #|args| = #|tel|.
Proof.
  induction 1; [reflexivity|].
  now cbn [length]; rw IHX /subst_telescope mapi_length.
Qed.

Local Lemma rev_lift_context_tel n k tel :
  List.rev (lift_context n k tel) = lift_telescope n k (List.rev tel).
Proof.
  pose proof (rev_lift_telescope n k (List.rev tel)) as reversed.
  rw (List.rev_involutive tel) in reversed.
  exact (eq_trans (f_equal (@List.rev context_decl) (eq_sym reversed)) (List.rev_involutive _)).
Qed.

Lemma full_ctx_inst_self Γ Δ :
  local (Δ ++ Γ) ->
  full_ctx_inst (Δ ++ Γ) (List.rev (map tRel (seq 0 #|Δ|)))
    (List.rev (lift_context #|Δ| 0 Δ)).
Proof.
  revert Γ. induction Δ as [|decl Δ ih] using rev_ind; intros Γ formed.
  - constructor.
  - rewrite <- app_assoc in formed |- *.
    rw List.length_app /= Nat.add_1_r seq_S map_app !List.rev_app_distr /=.
    rw lift_context_oldest List.rev_app_distr /=.
    assert (lookup : nth_error (Δ ++ decl :: Γ) #|Δ| = Some decl).
    { now rw nth_error_app_ge // Nat.sub_diag. }
    eapply full_ctx_inst_cons.
    + eapply type_Rel with (decl := decl); eassumption.
    + intros body stored.
      assert (lifted_value : (lift_decl (S #|Δ|) 0 decl).(decl_body) =
        option_map (lift0 (S #|Δ|)) decl.(decl_body)) by reflexivity.
      rw lifted_value in stored.
      destruct decl.(decl_body) as [original|] eqn:found; [|discriminate].
      cbn in stored. injection stored as <-.
      eapply conv_rel with (decl := decl); eassumption.
    + now rw rev_lift_context_tel subst_lift_telescope_oldest_assumption -rev_lift_context_tel.
Qed.

(** Change an activated local definition while retaining the remaining
    declarations and their annotations. *)
Local Lemma full_change_definition_formation Γ tel na sd A value replacement :
  typed Γ replacement A ->
  compared Γ value replacement A ->
  local (tel ++ vdef na sd value A :: Γ) ->
  local (tel ++ vdef na sd replacement A :: Γ).
Proof.
  intros replacement_typed compared_values.
  induction tel as [|decl tel ih]; cbn [app].
  - intros formed. destruct (All_local_env_tip formed) as [base [_ sorting]].
    apply localenv_cons_def; [exact base|exact (replacement_typed, sorting)].
  - intro formed. destruct (All_local_env_tip formed) as [tail head].
    specialize (ih tail). apply All_local_env_snoc; [exact ih|].
    eapply lift_typing_impl; [exact head|].
    intros t T checked.
    apply (definition_context_change_typing_comparison _ _ compare_insert no_constructor).1
      with (Γ := tel ++ vdef na sd value A :: Γ); try eassumption.
    assert (under_tail : forall suffix,
      definition_context_change scheme Σ
        (suffix ++ vdef na sd value A :: Γ) (suffix ++ vdef na sd replacement A :: Γ)).
    { intro suffix. induction suffix; cbn; now constructor. }
    exact (under_tail tel).
Qed.

Local Lemma full_subst_subst_telescope_at_zero outer inner tel :
  subst_telescope outer 0 (subst_telescope inner 0 tel) =
  subst_telescope (map (subst0 outer) inner) 0 (subst_telescope outer #|inner| tel).
Proof.
  apply rev_inj. rw !rev_subst_telescope.
  pose proof (subst_subst_context outer 0 inner (List.rev tel)) as commute.
  now rw Nat.add_0_r in commute.
Qed.

Local Lemma full_subst_telescope_valid_sorts values k tel :
  valid_sorts tel -> valid_sorts (subst_telescope values k tel).
Proof. induction 1 in k |- *; [constructor|]. rw subst_telescope_cons. now constructor. Qed.

(** Lift a full variable instantiation back over an activated let. Its
    explicit arguments stay unchanged after substituting the value again. *)
Lemma full_ctx_inst_of_substituted_definition Γ na sd A value tel args :
  wf_sort Σ sd ->
  local (List.rev tel ++ vdef na sd value A :: Γ) ->
  valid_sorts tel ->
  full_ctx_inst Γ args (subst_telescope [value] 0 tel) ->
  full_ctx_inst (vdef na sd value A :: Γ) (map (lift0 1) args) tel.
Proof.
  intro domain_sort.
  pose (d := vdef na sd value A).
  remember #|tel| as size eqn:measured.
  revert tel args measured.
  induction size as [size smaller] using (well_founded_induction_type lt_wf).
  intros [|[name body B s] tel] args measured formed sorts walk.
  - cbn in walk. depelim walk. constructor.
  - rw subst_telescope_cons in walk.
    depelim walk.
    cbn [List.rev] in formed. rw -app_assoc in formed.
    assert (local_head : local (mkdecl name body B s :: d :: Γ)).
    { change (local (List.rev tel ++ mkdecl name body B s :: d :: Γ)) in formed.
      exact (All_local_env_app_inv formed).1. }
    pose proof (unlift_TypUniv (All_local_env_tip local_head).2) as domain_typed.
    pose proof (All_local_env_tip local_head).1 as local_base.
    assert (sort_wellformed : wf_sort Σ s) by now inversion sorts.
    depelim sorts.
    assert (related : compared (d :: Γ) B (lift0 1 (subst0 [value] B)) (tSort s)).
    { eapply unfold_newest_definition_sorted; eassumption. }
    assert (related_back : compared (d :: Γ) (lift0 1 (subst0 [value] B)) B (tSort s)).
    { now apply conv_Sym. }
    assert (arg_typed : typed (d :: Γ) (lift0 1 arg) B).
    { eapply type_Conv; [|exact domain_typed|exact related_back].
      eapply (insert _ _ _ t Γ [] d eq_refl); exact local_base. }
    assert (argument_comparison : forall given,
      body = Some given -> compared (d :: Γ) (lift0 1 arg) given B).
    { intros given stored. subst body.
      assert (old_comp : compared Γ arg (subst0 [value] given) (subst0 [value] B)).
      { exact (c _ eq_refl). }
      assert (lifted_comp : compared (d :: Γ) (lift0 1 arg)
        (lift0 1 (subst0 [value] given)) B).
      { eapply conv_Conv; [|exact domain_typed|exact related_back].
        exact (compare_insert _ _ _ _ old_comp Γ [] d eq_refl local_base). }
      assert (given_typed : typed (d :: Γ) given B).
      { exact (unlift_TermTyp (All_local_env_tip local_head).2). }
      eapply conv_Trans; [exact local_base|exact lifted_comp|].
      apply conv_Sym. eapply unfold_newest_definition_typed; eassumption. }
    change (full_ctx_inst (d :: Γ) (lift0 1 arg :: map (lift0 1) args0)
      (mkdecl name body B s :: tel)).
    constructor; [exact arg_typed|exact argument_comparison|].
    assert (next_size : #|subst_telescope [lift0 1 arg] 0 tel| < size).
    { unfold subst_telescope. rw mapi_length. cbn in measured. lia. }
    apply (smaller _ next_size _ args0 eq_refl).
    + rw rev_subst_telescope.
      destruct body as [given|].
      * eapply wf_local_subst_singleton with (binder := vdef name s (lift0 1 arg) B);
          [exact substitute|exact arg_typed| |].
        { intros ? stored. now injection stored. }
        eapply full_change_definition_formation; [exact arg_typed| |exact formed].
        apply conv_Sym. exact (argument_comparison _ eq_refl).
      * eapply wf_local_subst_singleton with (binder := vass name s B);
          [exact substitute|exact arg_typed|discriminate|exact formed].
    + now apply full_subst_telescope_valid_sorts.
    + rw full_subst_subst_telescope_at_zero. cbn [map length].
      rw subst_lift_cancel. exact walk.
Qed.

Local Lemma local_definition_change_relation Γ Γ' tel :
  definition_context_change scheme Σ Γ Γ' ->
  definition_context_change scheme Σ (tel ++ Γ) (tel ++ Γ').
Proof. intro related. induction tel; cbn; [exact related|now constructor]. Qed.

(** A full instantiation substitutes every entry, using context conversion at
    a definition before removing it when its supplied value is convertible. *)
Lemma typing_subst_full_walk Γ tel args t T :
  full_ctx_inst Γ args tel ->
  typed (List.rev tel ++ Γ) t T ->
  typed Γ (subst0 (List.rev args) t) (subst0 (List.rev args) T).
Proof.
  intro walk. induction walk as [|decl arg args tel arg_typed arg_def walk ih] in t, T |- *.
  - cbn [List.rev app]. now rw !subst_empty.
  - intro checked.
    assert (original : local (List.rev tel ++ decl :: Γ)).
    { pose proof (typing_wf_local _ _ _ _ _ checked) as w. cbn [List.rev] in w.
      now rw -app_assoc in w. }
    assert (substituted : typed
      (List.rev (subst_telescope [arg] 0 tel) ++ Γ)
      (subst [arg] #|tel| t) (subst [arg] #|tel| T)).
    { destruct decl as [na [body|] A sd].
      - assert (equal_values : compared Γ body arg A).
        { apply conv_Sym. exact (arg_def body eq_refl). }
        pose proof (full_change_definition_formation Γ (List.rev tel) na sd A body arg
          arg_typed equal_values original) as changed.
        assert (moved : typed (List.rev tel ++ vdef na sd arg A :: Γ) t T).
        { eapply (definition_context_change_typing_comparison _ _ compare_insert no_constructor).1;
          [| |exact changed].
          - cbn [List.rev] in checked. now rw -app_assoc in checked.
          - apply local_definition_change_relation. now constructor. }
        assert (stores : forall given, decl_body (vdef na sd arg A) = Some given -> arg = given).
        { intros ? same. now injection same. }
        pose proof (wf_local_subst_singleton _ _ substitute Γ (List.rev tel)
          (vdef na sd arg A) arg arg_typed stores changed) as formed.
        pose proof (substitute _ _ _ moved Γ (List.rev tel)
          (vdef na sd arg A) arg eq_refl arg_typed stores formed) as removed.
        now rw -rev_subst_telescope List.length_rev in removed.
      - pose proof (wf_local_subst_singleton _ _ substitute Γ (List.rev tel)
          (vass na sd A) arg arg_typed ltac:(discriminate) original) as formed.
        pose proof (substitute _ _ _ checked Γ (List.rev tel)
          (vass na sd A) arg ltac:(cbn [List.rev]; now rw -app_assoc)
          arg_typed ltac:(discriminate) formed) as removed.
        now rw -rev_subst_telescope List.length_rev in removed. }
    pose proof (ih _ _ substituted) as instantiated.
    pose proof (full_ctx_inst_length _ _ _ walk) as count.
    rw /subst_telescope mapi_length in count.
    cbn [List.rev]. now rw !subst_app_simpl !Nat.add_0_l List.length_rev count.
Qed.

Local Lemma subst_copied_context_value n value t :
  subst0 [lift0 n value]
    (subst0 (map (lift0 1) (map tRel (seq 0 n))) (lift n (S n) t)) =
  subst [value] n t.
Proof.
  rw distr_subst length_map length_map length_seq Nat.add_0_r.
  assert (variables : map (subst0 [lift0 n value]) (map (lift0 1) (map tRel (seq 0 n))) =
    map tRel (seq 0 n)).
  { rw map_map. transitivity (map (fun t => t) (map tRel (seq 0 n))); [|apply map_id].
    apply map_ext. exact (subst_lift_cancel [lift0 n value] 0). }
  rw variables.
  pose proof (distr_lift_subst_rec t [value] n n 0) as commute.
  cbn [length map] in commute. rw !Nat.add_0_r Nat.add_1_r in commute.
  rw -commute. apply subst_lift_all_local_variables.
Qed.

Local Lemma full_valid_sorts_of_lift n k tel :
  valid_sorts tel -> valid_sorts (lift_context n k tel).
Proof.
  induction 1 as [|decl tel sort0 rest ih]; [constructor|].
  rw lift_context_cons. now constructor.
Qed.

(** Change the oldest argument while every newer binder keeps its original
    name and position. Full instantiation by those binders' variables lets
    the two endpoints retain their original syntax, including their lets. *)
Lemma compared_subst_definition_under_telescope Γ Δ na sd A value replacement t T s :
  wf_sort Σ sd ->
  wf_sort Σ s ->
  valid_sorts Δ ->
  typed Γ replacement A ->
  compared Γ value replacement A ->
  typed (Δ ++ vdef na sd value A :: Γ) T (tSort s) ->
  typed (Δ ++ vdef na sd value A :: Γ) t T ->
  compared (subst_context [value] 0 Δ ++ Γ)
    (subst [value] #|Δ| t) (subst [replacement] #|Δ| t)
    (subst [value] #|Δ| T).
Proof.
  intros domain_sort result_sort Δ_sorts replacement_typed values sorted checked.
  pose (d := vdef na sd value A).
  pose proof (typing_wf_local _ _ _ _ _ sorted) as raw_formed.
  pose proof (All_local_env_app_inv raw_formed).1 as base_def.
  pose proof (unlift_TermTyp (All_local_env_tip base_def).2) as value_typed.
  assert (stores : forall given, d.(decl_body) = Some given -> value = given).
  { intros given same. now injection same. }
  pose (left := subst_context [value] 0 Δ).
  pose (scope := left ++ Γ).
  assert (formed : local scope).
  { exact (wf_local_subst_singleton _ _ substitute Γ Δ d value
      value_typed stores raw_formed). }
  assert (len : #|left| = #|Δ|) by (unfold left, subst_context; apply fold_context_k_length).
  assert (raw : local ((Δ ++ [d]) ++ Γ)) by (now rw -app_assoc).
  pose (depth := #|Δ|).
  pose (copy := lift_context depth 1 Δ).
  pose (d_copy := vdef na sd (lift0 depth value) (lift0 depth A)).
  pose (t_copy := lift depth (S depth) t).
  pose (T_copy := lift depth (S depth) T).
  assert (inserted : local (copy ++ d_copy :: scope)).
  { pose proof (wf_local_insert_context _ _ insert Γ (Δ ++ [d]) left raw formed) as extended.
    rw len lift_context_oldest -app_assoc in extended.
    exact extended. }
  assert (checked_copy : typed (copy ++ d_copy :: scope) t_copy T_copy).
  { assert (at_raw : typed ((Δ ++ [d]) ++ Γ) t T) by (now rw -app_assoc).
    pose proof (typing_insert_context _ _ insert Γ (Δ ++ [d]) left t T at_raw formed) as moved.
    rw len length_app /= Nat.add_1_r lift_context_oldest -app_assoc in moved.
    exact moved. }
  assert (sorted_copy : typed (copy ++ d_copy :: scope) T_copy (tSort s)).
  { assert (at_raw : typed ((Δ ++ [d]) ++ Γ) T (tSort s)) by (now rw -app_assoc).
    pose proof (typing_insert_context _ _ insert Γ (Δ ++ [d]) left T (tSort s) at_raw formed) as moved.
    rw len length_app /= Nat.add_1_r lift_context_oldest -app_assoc in moved.
    exact moved. }
  pose (vars := map tRel (seq 0 depth)).
  assert (full_vars : full_ctx_inst scope (List.rev vars)
      (subst_telescope [lift0 depth value] 0 (List.rev copy))).
  { pose proof (full_ctx_inst_self Γ left formed) as identity.
    unfold vars, copy, depth. rw len in identity.
    assert (reverse_subst : List.rev left = subst_telescope [value] 0 (List.rev Δ)).
    { pose proof (rev_subst_telescope [value] 0 (List.rev Δ)) as reverse_eq.
      rw (List.rev_involutive Δ) in reverse_eq.
      exact (eq_trans (f_equal (@List.rev context_decl) (eq_sym reverse_eq)) (List.rev_involutive _)). }
    rw rev_lift_context_tel reverse_subst lift_subst_telescope in identity.
    now rw rev_lift_context_tel. }
  assert (copy_sorts : valid_sorts copy) by now apply full_valid_sorts_of_lift.
  assert (restored_vars : full_ctx_inst (d_copy :: scope)
    (map (lift0 1) (List.rev vars)) (List.rev copy)).
  { eapply full_ctx_inst_of_substituted_definition; [exact domain_sort| | |exact full_vars].
    - now rw List.rev_involutive.
    - now apply All_rev. }
  rw -(List.rev_involutive copy) in checked_copy, sorted_copy.
  pose proof (typing_subst_full_walk _ _ _ _ _ restored_vars checked_copy) as checked'.
  pose proof (typing_subst_full_walk _ _ _ _ _ restored_vars sorted_copy) as sorted'.
  rw map_rev List.rev_involutive in checked', sorted'.
  change (typed (d_copy :: scope) (subst0 (map (lift0 1) vars) T_copy) (tSort s)) in sorted'.
  assert (lift_replacement : typed scope (lift0 depth replacement) (lift0 depth A)).
  { pose proof (typing_lift_prefix _ _ insert Γ left replacement A formed replacement_typed) as moved.
    now rw len in moved. }
  assert (lift_values : compared scope (lift0 depth value) (lift0 depth replacement) (lift0 depth A)).
  { assert (lift_comparison : forall prefix,
      local (prefix ++ Γ) ->
      compared (prefix ++ Γ) (lift0 #|prefix| value)
        (lift0 #|prefix| replacement) (lift0 #|prefix| A)).
    { induction prefix as [|decl prefix ih].
      - cbn [length app]. now rw !lift_zero.
      - intro entered.
        pose proof (ih (All_local_env_tip entered).1) as smaller.
        pose proof (compare_insert _ _ _ _ smaller (prefix ++ Γ) [] decl eq_refl entered) as moved.
        cbn [length] in moved |- *.
        now rw !(simpl_lift _ #|prefix| 0 1 0 ltac:(lia) ltac:(lia)) in moved. }
    pose proof (lift_comparison left formed) as moved. now rw len in moved. }
  pose proof (definition_context_change_subst0_typed _ _ compare_insert substitute no_constructor
    scope na sd (lift0 depth A) (lift0 depth value) (lift0 depth replacement)
    (subst0 (map (lift0 1) vars) t_copy) (subst0 (map (lift0 1) vars) T_copy)
    s domain_sort result_sort lift_replacement lift_values sorted' checked') as converted.
  unfold vars, t_copy, T_copy, depth in converted.
  now rw !subst_copied_context_value in converted.
Qed.
End FullVariableInstantiation.
