(* Distributed under the terms of the MIT license. *)
(** Closure and naturality of the canonical empty eliminator signature. *)
From Stdlib Require Import Lia ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.PElim Require Import PElimEnvironmentTyping PElimEliminators.
From MetaRocq.PElim.Syntax Require Import PElimLiftSubst PElimTelescopeSubstitution PElimClosed PElimUnivSubst.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
Import PElimEnvironment.

Lemma motive_context_length ind mib u s :
  #|PElimEmptySignature.motive_context ind mib u s| = #|mib.(ind_bodies)|.
Proof. unfold PElimEmptySignature.motive_context. now len. Qed.

(** The supplied-argument count excludes parameter and index definitions. *)
Lemma eliminator_context_assumptions ind mib idecl u s :
  context_assumptions (PElimEmptySignature.eliminator_context ind mib idecl u s) =
  context_assumptions mib.(ind_params) + #|mib.(ind_bodies)| +
    context_assumptions idecl.(ind_indices) + 1.
Proof.
  unfold PElimEmptySignature.eliminator_context, PElimEmptySignature.argument_context.
  rewrite !context_assumptions_app context_assumptions_lift_context.
  cbn [context_assumptions decl_body].
  rewrite !context_assumptions_subst_instance.
  assert (motives : context_assumptions (PElimEmptySignature.motive_context ind mib u s) =
    #|mib.(ind_bodies)|).
  { unfold PElimEmptySignature.motive_context. rewrite context_assumptions_rev.
    assert (walk : forall (f : nat -> one_inductive_body -> context_decl) bodies n,
      (forall i component, (f i component).(decl_body) = None) ->
      context_assumptions (mapi_rec f bodies n) = #|bodies|).
    { intros f bodies. induction bodies as [|component bodies ih]; intros n assumptions; cbn; auto.
      rewrite assumptions. f_equal. now apply ih. }
    apply walk. reflexivity. }
  rw motives. cbn [vass decl_body]. lia.
Qed.

Lemma argument_context_closed ind mib idecl u :
  closedn_ctx 0 (mib.(ind_params) ,,, idecl.(ind_indices)) ->
  closedn_ctx #|subst_instance u mib.(ind_params)|
    (PElimEmptySignature.argument_context ind mib idecl u).
Proof.
  intro closed.
  assert (instantiated : closedn_ctx 0
    (subst_instance u mib.(ind_params) ,,, subst_instance u idecl.(ind_indices))).
  { rw -subst_instance_app_ctx closedn_subst_instance_context. exact closed. }
  rewrite closedn_ctx_app in instantiated.
  apply andb_true_iff in instantiated as [_ indices].
  unfold PElimEmptySignature.argument_context.
  rewrite closedn_ctx_cons. apply andb_true_iff. split; [exact indices|].
  cbn [test_decl decl_body decl_type].
  replace (#|subst_instance u mib.(ind_params)| + #|subst_instance u idecl.(ind_indices)|)
    with #|subst_instance u mib.(ind_params) ,,, subst_instance u idecl.(ind_indices)|
    by (unfold app_context; len; lia).
  apply closedn_to_extended_list.
Qed.

Lemma closed_motive_context ind mib u s :
  (forall component, In component mib.(ind_bodies) ->
    closedn_ctx 0 (mib.(ind_params) ,,, component.(ind_indices))) ->
  closedn_ctx #|subst_instance u mib.(ind_params)| (PElimEmptySignature.motive_context ind mib u s).
Proof.
  intro components. unfold PElimEmptySignature.motive_context.
  revert components. generalize (ind_bodies mib). intro bodies.
  induction bodies using rev_ind; intro components; [reflexivity|].
  rw mapi_app rev_app_distr. cbn [List.rev app].
  rewrite closedn_ctx_cons.
  apply andb_true_iff. split.
  - apply IHbodies. intros component found. apply components. apply in_or_app. now left.
  - len.
    unfold closed_decl, test_decl. cbn [vass decl_body decl_type].
    rw closedn_it_mkProd_or_LetIn. cbn [closedn andb]. rw andb_true_r.
    rewrite Nat.add_comm.
    change (is_true (closedn_ctx (#|bodies| + #|mib.(ind_params)|)
      (lift_context #|bodies| 0
        (PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) #|bodies|) mib x u)))).
    apply closedn_ctx_lift.
    pose proof (argument_context_closed (mkInd ind.(inductive_mind) #|bodies|) mib x u
      (components x ltac:(apply in_or_app; right; now left))) as closed.
    now rw subst_instance_length in closed.
Qed.

Lemma eliminator_context_closed ind mib idecl u s :
  In idecl mib.(ind_bodies) ->
  (forall component, In component mib.(ind_bodies) ->
    closedn_ctx 0 (mib.(ind_params) ,,, component.(ind_indices))) ->
  closedn_ctx 0 (PElimEmptySignature.eliminator_context ind mib idecl u s).
Proof.
  intros selected components. unfold PElimEmptySignature.eliminator_context.
  pose proof (closed_motive_context ind mib u s components) as motives.
  pose proof (argument_context_closed ind mib idecl u (components _ selected)) as arguments.
  assert (uniform_closed : closedn_ctx 0 (subst_instance u mib.(ind_params))).
  { pose proof (components _ selected) as selected_closed.
    rewrite closedn_ctx_app in selected_closed.
    apply andb_true_iff in selected_closed as [params_closed _].
    now rewrite closedn_subst_instance_context. }
  change (closedn_ctx 0 (subst_instance u mib.(ind_params) ,,,
    PElimEmptySignature.motive_context ind mib u s ,,,
    lift_context #|PElimEmptySignature.motive_context ind mib u s| 0
      (PElimEmptySignature.argument_context ind mib idecl u))).
  rewrite !closedn_ctx_app uniform_closed motives. cbn [andb Nat.add].
  rw /app_context length_app.
  apply closedn_ctx_lift. exact arguments.
Qed.

Lemma apply_motive_closed ind mib idecl u s depth args k :
  ind.(inductive_ind) < #|mib.(ind_bodies)| ->
  closedn_ctx 0 (mib.(ind_params) ,,, idecl.(ind_indices)) ->
  depth + #|mib.(ind_bodies)| + #|subst_instance u mib.(ind_params)| <= k ->
  forallb (closedn k) args ->
  closedn k (PElimEmptySignature.apply_motive ind mib idecl u s depth args).
Proof.
  intros selected telescopes enough values. unfold PElimEmptySignature.apply_motive.
  rewrite closedn_mkApps. apply andb_true_iff. split.
  - cbn. apply Nat.ltb_lt. lia.
  - apply closedn_app_spine; [|reflexivity|exact values].
    eapply closedn_ctx_upwards; [|exact enough].
    apply closedn_ctx_lift. now apply argument_context_closed.
Qed.


(** The empty eliminator signature is closed when all arity telescopes are closed. *)
Lemma empty_eliminator_signature_closed ind mib idecl u s :
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  (forall component, In component mib.(ind_bodies) ->
    closedn_ctx 0 (mib.(ind_params) ,,, component.(ind_indices))) ->
  closedn 0 (PElimEmptySignature.eliminator_type ind mib idecl u s).
Proof.
  intros selected components.
  pose proof (nth_error_In _ _ selected) as member.
  assert (bound : ind.(inductive_ind) < #|mib.(ind_bodies)|).
  { apply nth_error_Some. now rw selected. }
  unfold PElimEmptySignature.eliminator_type.
  rewrite closedn_it_mkProd_or_LetIn (eliminator_context_closed ind mib idecl u s member components).
  cbn [andb Nat.add]. unfold PElimEmptySignature.result_type.
  set (args := PElimEmptySignature.argument_context ind mib idecl u).
  assert (size : #|PElimEmptySignature.eliminator_context ind mib idecl u s| =
    #|args| + #|mib.(ind_bodies)| + #|subst_instance u mib.(ind_params)|).
  { unfold PElimEmptySignature.eliminator_context, args.
    rw !length_app lift_context_length motive_context_length. lia. }
  rw size. apply apply_motive_closed; [exact bound|now apply components|lia|].
  eapply forallb_impl; [|apply closedn_to_extended_list].
  intros value _ closed. eapply closedn_upwards; [exact closed|lia].
Qed.

Lemma expanded_motive_arguments_closed ind mib component u :
  closedn_ctx 0 (mib.(ind_params) ,,, component.(ind_indices)) ->
  closedn_ctx (context_assumptions mib.(ind_params))
    (expand_lets_ctx (subst_instance u mib.(ind_params))
      (PElimEmptySignature.argument_context ind mib component u)).
Proof.
  intro arity.
  rewrite -(context_assumptions_subst_instance u mib.(ind_params)).
  pose proof (closedn_ctx_expand_lets 0 (subst_instance u mib.(ind_params))
    (PElimEmptySignature.argument_context ind mib component u)) as expand.
  apply expand.
  - rewrite closedn_subst_instance_context. rw closedn_ctx_app in arity.
    now apply andb_true_iff in arity as [? _].
  - now apply argument_context_closed.
Qed.

Lemma motive_arguments_lift ind mib component u params n k :
  closedn_ctx 0 (mib.(ind_params) ,,, component.(ind_indices)) ->
  #|params| = context_assumptions mib.(ind_params) ->
  motive_arguments ind mib component u (map (lift n k) params) =
  lift_context n k (motive_arguments ind mib component u params).
Proof.
  intros arity count. unfold motive_arguments.
  rw lift_subst_context List.length_rev -(map_rev (lift n k) params).
  f_equal. symmetry. apply lift_context_closed.
  eapply closedn_ctx_upwards; [now apply expanded_motive_arguments_closed|lia].
Qed.

Lemma motive_arguments_subst ind mib component u params σ k :
  closedn_ctx 0 (mib.(ind_params) ,,, component.(ind_indices)) ->
  #|params| = context_assumptions mib.(ind_params) ->
  motive_arguments ind mib component u (map (subst σ k) params) =
  subst_context σ k (motive_arguments ind mib component u params).
Proof.
  intros arity count. unfold motive_arguments.
  rw subst_subst_context List.length_rev -(map_rev (subst σ k) params).
  f_equal. symmetry. apply subst_context_closed.
  eapply closedn_ctx_upwards; [now apply expanded_motive_arguments_closed|lia].
Qed.

Local Lemma subst_instance_decl_map v (Γ : context) :
  subst_instance v Γ = map (subst_instance v) Γ.
Proof. reflexivity. Qed.

Lemma argument_context_universes ind mib idecl u v :
  subst_instance v (PElimEmptySignature.argument_context ind mib idecl u) =
  PElimEmptySignature.argument_context ind mib idecl (subst_instance v u).
Proof.
  unfold PElimEmptySignature.argument_context.
  rw subst_instance_context_cons subst_instance_context_compose. f_equal.
  change (vass (mkBindAnn (nNamed "x") idecl.(ind_relevance)) (subst_instance_sort v (subst_instance_sort u idecl.(ind_sort)))
      (tInd ind (subst_instance v u)
        (map (subst_instance v) (to_extended_list
          (subst_instance u mib.(ind_params) ,,, subst_instance u idecl.(ind_indices))))) =
    vass (mkBindAnn (nNamed "x") idecl.(ind_relevance)) (subst_instance_sort (subst_instance v u) idecl.(ind_sort))
      (tInd ind (subst_instance v u) (to_extended_list
        (subst_instance (subst_instance v u) mib.(ind_params) ,,,
         subst_instance (subst_instance v u) idecl.(ind_indices))))).
  now rw PCUICUnivSubstitutionConv.subst_instance_univ_two
    subst_instance_to_extended_list subst_instance_app_ctx !subst_instance_context_compose.
Qed.

Lemma motive_context_universes ind mib u s v :
  subst_instance v (PElimEmptySignature.motive_context ind mib u s) =
  PElimEmptySignature.motive_context ind mib (subst_instance v u) (subst_instance_sort v s).
Proof.
  unfold PElimEmptySignature.motive_context.
  rw subst_instance_rev_context subst_instance_decl_map map_mapi. f_equal.
  apply mapi_ext. intros j component.
  set (args := lift_context j 0 (PElimEmptySignature.argument_context
    (mkInd ind.(inductive_mind) j) mib component u)).
  set (args' := lift_context j 0 (PElimEmptySignature.argument_context
    (mkInd ind.(inductive_mind) j) mib component (subst_instance v u))).
  change (vass (mkBindAnn (nNamed "P") Relevant) (subst_instance_sort v (it_sort_of_prod args (Sort.super s)))
    (subst_instance v (it_mkProd_or_LetIn args (Sort.super s) (tSort s))) =
    vass (mkBindAnn (nNamed "P") Relevant) (it_sort_of_prod args' (Sort.super (subst_instance_sort v s)))
      (it_mkProd_or_LetIn args' (Sort.super (subst_instance_sort v s))
        (tSort (subst_instance_sort v s)))).
  rw subst_instance_it_sort_of_prod subst_instance_it_mkProd_or_LetIn
    PCUICUnivSubstitutionConv.subst_instance_univ_super /args
    subst_instance_context_lift argument_context_universes.
  reflexivity.
Qed.

Lemma eliminator_context_universes ind mib idecl u s v :
  subst_instance v (PElimEmptySignature.eliminator_context ind mib idecl u s) =
  PElimEmptySignature.eliminator_context ind mib idecl (subst_instance v u)
    (subst_instance_sort v s).
Proof.
  unfold PElimEmptySignature.eliminator_context.
  change (subst_instance v (subst_instance u mib.(ind_params) ,,,
      PElimEmptySignature.motive_context ind mib u s ,,,
      lift_context #|PElimEmptySignature.motive_context ind mib u s| 0
        (PElimEmptySignature.argument_context ind mib idecl u)) =
    subst_instance (subst_instance v u) mib.(ind_params) ,,,
      PElimEmptySignature.motive_context ind mib (subst_instance v u) (subst_instance_sort v s) ,,,
      lift_context #|PElimEmptySignature.motive_context ind mib
        (subst_instance v u) (subst_instance_sort v s)| 0
        (PElimEmptySignature.argument_context ind mib idecl (subst_instance v u))).
  rw !subst_instance_app_ctx subst_instance_context_compose subst_instance_context_lift
    argument_context_universes motive_context_universes !motive_context_length.
  reflexivity.
Qed.

Lemma apply_motive_universes ind mib idecl u s depth values v :
  subst_instance v (PElimEmptySignature.apply_motive ind mib idecl u s depth values) =
  PElimEmptySignature.apply_motive ind mib idecl (subst_instance v u)
    (subst_instance_sort v s) depth (map (subst_instance v) values).
Proof.
  unfold PElimEmptySignature.apply_motive.
  rw subst_instance_mkApps subst_instance_app_spine subst_instance_context_lift
    argument_context_universes PCUICUnivSubstitutionConv.subst_instance_univ_super.
  reflexivity.
Qed.

Lemma result_type_universes ind mib idecl u s v :
  subst_instance v (PElimEmptySignature.result_type ind mib idecl u s) =
  PElimEmptySignature.result_type ind mib idecl (subst_instance v u) (subst_instance_sort v s).
Proof.
  unfold PElimEmptySignature.result_type.
  rw apply_motive_universes subst_instance_to_extended_list argument_context_universes.
  f_equal.
  now rw -(argument_context_universes ind mib idecl u v) subst_instance_length.
Qed.

Lemma motive_arguments_universes ind mib idecl u params v :
  subst_instance v (motive_arguments ind mib idecl u params) =
  motive_arguments ind mib idecl (subst_instance v u) (map (subst_instance v) params).
Proof.
  unfold motive_arguments.
  now rw subst_instance_context_subst subst_instance_expand_lets_ctx
    subst_instance_context_compose argument_context_universes map_rev.
Qed.

(** A canonical application is stable under lifting its ambient context. *)
Lemma lift_empty_case_application ind mib idecl u s names params indices body scrutinee n k :
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  mib.(ind_bodies) = [idecl] ->
  closedn_ctx 0 (mib.(ind_params) ,,, idecl.(ind_indices)) ->
  #|params| = context_assumptions mib.(ind_params) ->
  #|names| = #|motive_arguments ind mib idecl u params| ->
  lift n k (empty_case_application ind mib idecl u s names params indices body scrutinee) =
  empty_case_application ind mib idecl u s names (map (lift n k) params)
    (map (lift n k) indices) (lift n (#|names| + k) body) (lift n k scrutinee).
Proof.
  intros selected singleton closed params_count name_count.
  assert (all_closed : forall component, In component mib.(ind_bodies) ->
      closedn_ctx 0 (mib.(ind_params) ,,, component.(ind_indices))).
  { intros component member. rewrite singleton in member. destruct member as [<-|[]].
    exact closed. }
  pose proof (empty_eliminator_signature_closed ind mib idecl u s selected all_closed) as signature.
  unfold PElimEmptySignature.eliminator_type in signature.
  rewrite closedn_it_mkProd_or_LetIn in signature.
  apply andb_true_iff in signature as [closed_tel closed_result].
  cbn [Nat.add] in closed_result.
  unfold empty_case_application.
  rewrite lift_mkApps lift_app_spine.
  assert (closed_tel_cut : closedn_ctx k (PElimEmptySignature.eliminator_context ind mib idecl u s)).
  { eapply closedn_ctx_upwards; [exact closed_tel|lia]. }
  rewrite (lift_context_closed n k _ closed_tel_cut).
  assert (result : lift n (#|PElimEmptySignature.eliminator_context ind mib idecl u s| + k)
      (PElimEmptySignature.result_type ind mib idecl u s) =
    PElimEmptySignature.result_type ind mib idecl u s).
  { apply lift_closed. eapply closedn_upwards; [exact closed_result|lia]. }
  rewrite result !map_app (motive_arguments_lift ind mib idecl u params n k closed params_count).
  rewrite -(lift_context_set_names n k names _ name_count).
  cbn [map lift].
  now rewrite lift_it_mkLambda_or_LetIn map2_length -name_count Nat.min_id.
Qed.

(** Substitution acts on a canonical application through its supplied arguments. *)
Lemma subst_empty_case_application ind mib idecl u s names params indices body scrutinee σ k :
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  mib.(ind_bodies) = [idecl] ->
  closedn_ctx 0 (mib.(ind_params) ,,, idecl.(ind_indices)) ->
  #|params| = context_assumptions mib.(ind_params) ->
  #|names| = #|motive_arguments ind mib idecl u params| ->
  subst σ k (empty_case_application ind mib idecl u s names params indices body scrutinee) =
  empty_case_application ind mib idecl u s names (map (subst σ k) params)
    (map (subst σ k) indices) (subst σ (#|names| + k) body) (subst σ k scrutinee).
Proof.
  intros selected singleton closed params_count name_count.
  assert (all_closed : forall component, In component mib.(ind_bodies) ->
      closedn_ctx 0 (mib.(ind_params) ,,, component.(ind_indices))).
  { intros component member. rewrite singleton in member. destruct member as [<-|[]].
    exact closed. }
  pose proof (empty_eliminator_signature_closed ind mib idecl u s selected all_closed) as signature.
  unfold PElimEmptySignature.eliminator_type in signature.
  rewrite closedn_it_mkProd_or_LetIn in signature.
  apply andb_true_iff in signature as [closed_tel closed_result].
  cbn [Nat.add] in closed_result.
  unfold empty_case_application.
  rewrite subst_mkApps subst_app_spine.
  assert (closed_tel_cut : closedn_ctx k (PElimEmptySignature.eliminator_context ind mib idecl u s)).
  { eapply closedn_ctx_upwards; [exact closed_tel|lia]. }
  rewrite (subst_context_closed σ k _ closed_tel_cut).
  assert (result : subst σ (#|PElimEmptySignature.eliminator_context ind mib idecl u s| + k)
      (PElimEmptySignature.result_type ind mib idecl u s) =
    PElimEmptySignature.result_type ind mib idecl u s).
  { apply subst_closedn. eapply closedn_upwards; [exact closed_result|lia]. }
  rewrite result !map_app (motive_arguments_subst ind mib idecl u params σ k closed params_count).
  rewrite -(subst_context_set_names σ k names _ name_count).
  cbn [map subst].
  now rewrite subst_it_mkLambda_or_LetIn map2_length -name_count Nat.min_id.
Qed.

(** Universe instantiation changes both the declaration signature and the
    supplied arguments at the same instance. *)
Lemma subst_instance_empty_case_application ind mib idecl u s names params indices body scrutinee v :
  subst_instance v (empty_case_application ind mib idecl u s names params indices body scrutinee) =
  empty_case_application ind mib idecl (subst_instance v u) (subst_instance_sort v s) names
    (map (subst_instance v) params) (map (subst_instance v) indices)
    (subst_instance v body) (subst_instance v scrutinee).
Proof.
  unfold empty_case_application.
  rewrite subst_instance_mkApps subst_instance_app_spine eliminator_context_universes result_type_universes.
  rewrite !map_app /= subst_instance_it_mkLambda_or_LetIn
    subst_instance_set_names motive_arguments_universes
    !PCUICUnivSubstitutionConv.subst_instance_univ_super.
  reflexivity.
Qed.
