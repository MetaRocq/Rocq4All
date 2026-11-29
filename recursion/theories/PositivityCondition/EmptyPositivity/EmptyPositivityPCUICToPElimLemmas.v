(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PElim Require Import PElimEliminators PElimEliminatorComputation.
From MetaRocq.PElim Require Export PElimEmptySignatureLemmas.
From MetaRocq.Common Require Import BasicAst Universes Environment config.
From MetaRocq.PElim Require Import PElimEnvironmentTyping PElimClosedTyping.
From MetaRocq.PElim Require Import PElimTyping PElimWeakening PElimAnnotatedSpine
  PElimSubstitution PElimSpineComparison.
From MetaRocq.PElim.Syntax Require Import PElimLiftSubst PElimTelescopeSubstitution PElimClosed.
From MetaRocq.PElim.Syntax Require Import PElimUnivSubst.
From MetaRocq.PCUIC Require PCUICAst PCUICGuard PCUICCases PCUICLiftSubst PCUICCaseInstantiation
  PCUICUnivSubst PCUICCtxInst PCUICBranchInstantiation PCUICUnivSubstitutionConv
  PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Recursion.Translation Require Import PCUICToPElim PCUICToPElimLemmas PCUICToPElimCorrect.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import
  EmptyPositivity EmptyPositivityEliminators EmptyPositivityEliminatorLemmas
  EmptyPositivityPCUICToPElim.

From MetaRocq.Utils Require Import monad_utils.
Import MRMonadNotation PElimEnvironment.
Local Open Scope monad_scope.

Local Lemma All2_map_option_out {A B} (f : A -> option B) l l' :
  All2 (fun a b => f a = Some b) l l' -> map_option_out (map f l) = Some l'.
Proof. induction 1; cbn; auto. rw r IHX //. Qed.

(** No declaration-dependent data other than this lookup are used by the
    always-reject case handler. *)
Lemma translate_empty_case_preserves_success Σ Σ' ind u s names params indices result scrutinee t :
  (forall mib idecl, PElimLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
    PElimLookup.lookup_inductive Σ'.1 ind = Some (mib, idecl)) ->
  translate_empty_case Σ ind u s names params indices result scrutinee = Some t ->
  translate_empty_case Σ' ind u s names params indices result scrutinee = Some t.
Proof.
  intro preserves_lookup. unfold translate_empty_case; cbn [bind option_monad].
  destruct (PElimLookup.lookup_inductive Σ.1 ind) as [[mib idecl]|] eqn:found;
    [|discriminate].
  unfold pelim_empty_positivity_checker. now rw (preserves_lookup _ _ eq_refl).
Qed.

(** Successful case translations remain valid under a target prefix extension
    which preserves existing declarations. *)
Lemma translate_reject_case_preserves_success Σ Σ' ci p c brs t :
  (forall kn declaration, lookup_env Σ.1 kn = Some declaration ->
    lookup_env Σ'.1 kn = Some declaration) ->
  translate_case Σ ci p c brs = Some t -> translate_case Σ' ci p c brs = Some t.
Proof.
  intro preserves_lookup. destruct brs as [|br brs]; [|discriminate].
  cbn [translate_case]. apply translate_empty_case_preserves_success.
  unfold PElimLookup.lookup_inductive, PElimLookup.lookup_inductive_gen,
    PElimLookup.lookup_minductive_gen.
  destruct (lookup_env Σ.1 ci.(ci_ind).(inductive_mind)) eqn:found; [|discriminate].
  now rw (preserves_lookup _ _ found).
Qed.

Lemma translate_reject_term_preserves_success Σ Σ' t tE :
  (forall kn declaration, lookup_env Σ.1 kn = Some declaration ->
    lookup_env Σ'.1 kn = Some declaration) ->
  translate_term translate_case reject_recursive_block reject_recursive_block Σ t = Some tE ->
  translate_term translate_case reject_recursive_block reject_recursive_block Σ' t = Some tE.
Proof.
  intro preserves_lookup. eapply translate_term_preserves_success.
  - intros ci p c brs value translated.
    exact (translate_reject_case_preserves_success Σ Σ' ci p c brs value preserves_lookup translated).
  - discriminate.
  - discriminate.
Qed.

Lemma translate_empty_case_lift_at Σ ind u s names params indices result scrutinee n k :
  (forall mib idecl, PElimLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
    #|params| = context_assumptions mib.(ind_params) ->
    (forall component j, In component mib.(ind_bodies) ->
      motive_arguments (mkInd ind.(inductive_mind) j) mib component u (map (lift n k) params) =
      lift_context n k (motive_arguments (mkInd ind.(inductive_mind) j) mib component u params)) /\
    lift_context n k (PElimEmptySignature.eliminator_context ind mib idecl u s) =
      PElimEmptySignature.eliminator_context ind mib idecl u s /\
    lift n (#|PElimEmptySignature.eliminator_context ind mib idecl u s| + k)
      (PElimEmptySignature.result_type ind mib idecl u s) =
      PElimEmptySignature.result_type ind mib idecl u s) ->
  translate_empty_case Σ ind u s names (map (lift n k) params) (map (lift n k) indices)
    (lift n (#|names| + k) result) (lift n k scrutinee) =
  option_map (lift n k) (translate_empty_case Σ ind u s names params indices result scrutinee).
Proof.
  intros signature. unfold translate_empty_case; cbn [bind option_monad].
  destruct (PElimLookup.lookup_inductive Σ.1 ind) as [[mib idecl]|] eqn:found;
    [|reflexivity].
  rw !length_map.
  destruct ((match ind_finite mib with CoFinite => false | _ => true end)); [|reflexivity].
  destruct (pelim_empty_positivity_checker Σ ind.(inductive_mind) mib) eqn:accepted;
    [|reflexivity].
  destruct (is_allowed_ind_elimination idecl.(ind_kelim) s); [|reflexivity].
  destruct (Nat.eqb #|params| (context_assumptions mib.(ind_params))) eqn:parameter_count;
    [|reflexivity].
  destruct (Nat.eqb #|indices| (context_assumptions idecl.(ind_indices))); [|reflexivity].
  apply Nat.eqb_eq in parameter_count.
  cbn [andb].
  destruct (signature _ _ eq_refl parameter_count) as [motives_law [signature_law result_law]].
  destruct (PElimLookup.lookup_inductive_declared_gen found) as [_ selected].
  pose proof (nth_error_In _ _ selected) as member.
  assert (focused_arguments : motive_arguments ind mib idecl u (map (lift n k) params) =
      lift_context n k (motive_arguments ind mib idecl u params)).
  { destruct ind. exact (motives_law idecl inductive_ind member). }
  rw focused_arguments lift_context_length.
  destruct (Nat.eqb #|names| #|motive_arguments ind mib idecl u params|) eqn:names_match;
    [|reflexivity].
  apply Nat.eqb_eq in names_match.
  unfold empty_case_application.
  rw focused_arguments -(lift_context_set_names n k names _ names_match).
  set (focused := map2 set_binder_name names (motive_arguments ind mib idecl u params)).
  assert (focused_length : #|focused| = #|names|).
  { unfold focused. now rw map2_length -names_match Nat.min_id. }
  set (motive := it_mkLambda_or_LetIn focused (tSort s) (Sort.super s) result).
  assert (lifted_motive :
    it_mkLambda_or_LetIn (lift_context n k focused) (tSort s) (Sort.super s)
      (lift n (#|names| + k) result) = lift n k motive).
  { unfold motive. now rw lift_it_mkLambda_or_LetIn focused_length. }
  rw lifted_motive.
  cbn [option_map]. now rw lift_mkApps lift_app_spine signature_law result_law !map_app.
Qed.

Lemma translate_empty_case_subst_at Σ ind u s names params indices result scrutinee σ k :
  (forall mib idecl, PElimLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
    #|params| = context_assumptions mib.(ind_params) ->
    (forall component j, In component mib.(ind_bodies) ->
      motive_arguments (mkInd ind.(inductive_mind) j) mib component u (map (subst σ k) params) =
      subst_context σ k (motive_arguments (mkInd ind.(inductive_mind) j) mib component u params)) /\
    subst_context σ k (PElimEmptySignature.eliminator_context ind mib idecl u s) =
      PElimEmptySignature.eliminator_context ind mib idecl u s /\
    subst σ (#|PElimEmptySignature.eliminator_context ind mib idecl u s| + k)
      (PElimEmptySignature.result_type ind mib idecl u s) =
      PElimEmptySignature.result_type ind mib idecl u s) ->
  translate_empty_case Σ ind u s names (map (subst σ k) params) (map (subst σ k) indices)
    (subst σ (#|names| + k) result) (subst σ k scrutinee) =
  option_map (subst σ k) (translate_empty_case Σ ind u s names params indices result scrutinee).
Proof.
  intros signature. unfold translate_empty_case; cbn [bind option_monad].
  destruct (PElimLookup.lookup_inductive Σ.1 ind) as [[mib idecl]|] eqn:found;
    [|reflexivity].
  rw !length_map.
  destruct ((match ind_finite mib with CoFinite => false | _ => true end)); [|reflexivity].
  destruct (pelim_empty_positivity_checker Σ ind.(inductive_mind) mib) eqn:accepted;
    [|reflexivity].
  destruct (is_allowed_ind_elimination idecl.(ind_kelim) s); [|reflexivity].
  destruct (Nat.eqb #|params| (context_assumptions mib.(ind_params))) eqn:parameter_count;
    [|reflexivity].
  destruct (Nat.eqb #|indices| (context_assumptions idecl.(ind_indices))); [|reflexivity].
  apply Nat.eqb_eq in parameter_count.
  cbn [andb].
  destruct (signature _ _ eq_refl parameter_count) as [motives_law [signature_law result_law]].
  destruct (PElimLookup.lookup_inductive_declared_gen found) as [_ selected].
  pose proof (nth_error_In _ _ selected) as member.
  assert (focused_arguments : motive_arguments ind mib idecl u (map (subst σ k) params) =
      subst_context σ k (motive_arguments ind mib idecl u params)).
  { destruct ind. exact (motives_law idecl inductive_ind member). }
  rw focused_arguments subst_context_length.
  destruct (Nat.eqb #|names| #|motive_arguments ind mib idecl u params|) eqn:names_match;
    [|reflexivity].
  apply Nat.eqb_eq in names_match.
  unfold empty_case_application.
  rw focused_arguments -(subst_context_set_names σ k names _ names_match).
  set (focused := map2 set_binder_name names (motive_arguments ind mib idecl u params)).
  assert (focused_length : #|focused| = #|names|).
  { unfold focused. now rw map2_length -names_match Nat.min_id. }
  set (motive := it_mkLambda_or_LetIn focused (tSort s) (Sort.super s) result).
  assert (lifted_motive :
    it_mkLambda_or_LetIn (subst_context σ k focused) (tSort s) (Sort.super s)
      (subst σ (#|names| + k) result) = subst σ k motive).
  { unfold motive. now rw subst_it_mkLambda_or_LetIn focused_length. }
  rw lifted_motive.
  cbn [option_map]. now rw subst_mkApps subst_app_spine signature_law result_law !map_app.
Qed.

Section WellFormedTarget.
Context {cf : checker_flags} (Σ : global_env_ext).
Hypothesis formed : PElimTyping.wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses Σ.1.

Lemma lookup_inductive_arity_closed ind mib idecl :
  PElimLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
  forall component, In component mib.(ind_bodies) ->
  closedn_ctx 0 (mib.(ind_params) ,,, component.(ind_indices)).
Proof.
  intros lookup component member.
  destruct (PElimLookup.lookup_inductive_declared_gen lookup) as [declared _].
  eapply declared_inductive_arity_context_closed; eassumption.
Qed.

(** The empty-match callback emits both canonical applications required by
    motive-lift coherence. The endpoint typings provide the common type. *)
Lemma translate_empty_case_motive_up Γ ind u s raised names params indices
    body scrutinee low high T :
  PElimLookup.wf_sort Σ raised ->
  leq_sort (PElimLookup.global_ext_constraints Σ) s raised ->
  translate_empty_case Σ ind u s names params indices body scrutinee = Some low ->
  translate_empty_case Σ ind u raised names params indices
    (tUp s raised body) scrutinee = Some high ->
  PElimTyping.typing empty_positivity_induction_hypotheses Σ Γ low T ->
  PElimTyping.typing empty_positivity_induction_hypotheses Σ Γ high T ->
  PElimCumulativitySpec.convSpec0 empty_positivity_induction_hypotheses
    (PElimTyping.typing empty_positivity_induction_hypotheses) Σ Γ high low T.
Proof.
  intros valid bounded low_at high_at low_typed high_typed.
  unfold translate_empty_case in low_at, high_at.
  cbn [bind option_monad] in low_at, high_at.
  destruct (PElimLookup.lookup_inductive Σ.1 ind) as [[mib idecl]|] eqn:found;
    [|discriminate].
  destruct (match mib.(ind_finite) with CoFinite => false | _ => true end);
    [|discriminate].
  destruct (pelim_empty_positivity_checker Σ ind.(inductive_mind) mib) eqn:accepted;
    [|discriminate].
  destruct (is_allowed_ind_elimination idecl.(ind_kelim) s);
    [|discriminate].
  destruct (is_allowed_ind_elimination idecl.(ind_kelim) raised);
    [|discriminate].
  destruct (Nat.eqb #|params| (context_assumptions mib.(ind_params))) eqn:params_count;
    [|discriminate].
  destruct (Nat.eqb #|indices| (context_assumptions idecl.(ind_indices))) eqn:indices_count;
    [|discriminate].
  destruct (Nat.eqb #|names| #|motive_arguments ind mib idecl u params|) eqn:names_count;
    [|discriminate].
  injection low_at as <-. injection high_at as <-.
  destruct (PElimLookup.lookup_inductive_declared_gen found) as [declared selected].
  pose proof (nth_error_In _ _ selected) as member.
  assert (singleton : mib.(ind_bodies) = [idecl] /\ idecl.(ind_ctors) = []).
  { unfold pelim_empty_positivity_checker, singleton_constructor_free in accepted.
    destruct mib.(ind_bodies) as [|component [|another bodies]]; try discriminate.
    destruct member as [<-|[]].
    destruct component.(ind_ctors) eqn:constructors; [now split|discriminate]. }
  apply Nat.eqb_eq in params_count, indices_count, names_count.
  eapply PElimCumulativitySpec.conv_eliminator_motive_up; try eassumption;
    try apply singleton.
  - split; [|exact selected].
    eapply lookup_global_Some_if_In. exact declared.
  - eapply lookup_inductive_arity_closed; eassumption.
Qed.

Lemma translate_reject_case_lift n k ci p c brs :
  translate_case Σ ci (map_translated_predicate_k (lift n) k p)
    (lift n k c) (map (map_translated_branch_k (lift n) k) brs) =
  option_map (lift n k) (translate_case Σ ci p c brs).
Proof.
  destruct brs as [|br brs]; [|reflexivity].
  unfold translate_case, map_translated_predicate_k. cbn.
  apply translate_empty_case_lift_at.
  intros mib idecl found count.
  pose proof (lookup_inductive_arity_closed _ _ _ found) as arities.
  destruct (PElimLookup.lookup_inductive_declared_gen found) as [_ selected].
  pose proof (empty_eliminator_signature_closed _ _ _ p.(case_instance) p.(case_sort) selected arities) as signature.
  unfold PElimEmptySignature.eliminator_type in signature.
  rw closedn_it_mkProd_or_LetIn in signature.
  apply andb_true_iff in signature as [telescope result].
  repeat split.
  - intros component i member. apply motive_arguments_lift; [now apply arities|exact count].
  - apply lift_context_closed. eapply closedn_ctx_upwards; [exact telescope|lia].
  - apply lift_closed. eapply closedn_upwards; [exact result|lia].
Qed.

Lemma translate_reject_case_subst σ k ci p c brs :
  translate_case Σ ci (map_translated_predicate_k (subst σ) k p)
    (subst σ k c) (map (map_translated_branch_k (subst σ) k) brs) =
  option_map (subst σ k) (translate_case Σ ci p c brs).
Proof.
  destruct brs as [|br brs]; [|reflexivity].
  unfold translate_case, map_translated_predicate_k. cbn.
  apply translate_empty_case_subst_at.
  intros mib idecl found count.
  pose proof (lookup_inductive_arity_closed _ _ _ found) as arities.
  destruct (PElimLookup.lookup_inductive_declared_gen found) as [_ selected].
  pose proof (empty_eliminator_signature_closed _ _ _ p.(case_instance) p.(case_sort) selected arities) as signature.
  unfold PElimEmptySignature.eliminator_type in signature.
  rw closedn_it_mkProd_or_LetIn in signature.
  apply andb_true_iff in signature as [telescope result].
  repeat split.
  - intros component i member. apply motive_arguments_subst; [now apply arities|exact count].
  - apply subst_context_closed. eapply closedn_ctx_upwards; [exact telescope|lia].
  - apply subst_closedn. eapply closedn_upwards; [exact result|lia].
Qed.

Lemma translate_reject_term_lift t n k :
  translate_term translate_case reject_recursive_block reject_recursive_block Σ
    (PCUICAst.lift n k t) =
  option_map (lift n k)
    (translate_term translate_case reject_recursive_block reject_recursive_block Σ t).
Proof.
  apply translate_term_lift; [exact translate_reject_case_lift|reflexivity|reflexivity].
Qed.

Lemma translate_reject_term_subst t σ σE k :
  All2 (fun value valueE =>
    translate_term translate_case reject_recursive_block reject_recursive_block Σ value =
      Some valueE) σ σE ->
  translate_term translate_case reject_recursive_block reject_recursive_block Σ
    (PCUICAst.subst σ k t) =
  option_map (subst σE k)
    (translate_term translate_case reject_recursive_block reject_recursive_block Σ t).
Proof.
  apply translate_term_subst.
  - exact translate_reject_case_lift.
  - reflexivity.
  - reflexivity.
  - apply translate_reject_case_subst.
  - reflexivity.
  - reflexivity.
Qed.
End WellFormedTarget.

Local Lemma allowed_elimination_universes permissions s v :
  is_allowed_ind_elimination permissions (subst_instance_sort v s) =
  is_allowed_ind_elimination permissions s.
Proof. destruct permissions as [[]|], s; reflexivity. Qed.

Lemma translate_empty_case_universes Σ ind u s names params indices result scrutinee v :
  translate_empty_case Σ ind (subst_instance v u) (subst_instance_sort v s) names
    (map (subst_instance v) params) (map (subst_instance v) indices)
    (subst_instance v result) (subst_instance v scrutinee) =
  option_map (subst_instance v)
    (translate_empty_case Σ ind u s names params indices result scrutinee).
Proof.
  unfold translate_empty_case; cbn [bind option_monad].
  destruct (PElimLookup.lookup_inductive Σ.1 ind) as [[mib idecl]|] eqn:found; [|reflexivity].
  rw !length_map allowed_elimination_universes.
  destruct ((match ind_finite mib with CoFinite => false | _ => true end)); [|reflexivity].
  destruct (pelim_empty_positivity_checker Σ ind.(inductive_mind) mib) eqn:accepted;
    [|reflexivity].
  destruct (is_allowed_ind_elimination idecl.(ind_kelim) s),
    (Nat.eqb #|params| (context_assumptions mib.(ind_params))),
    (Nat.eqb #|indices| (context_assumptions idecl.(ind_indices))); try reflexivity.
  rw -(motive_arguments_universes ind mib idecl u params v) subst_instance_length.
  destruct (Nat.eqb #|names| #|motive_arguments ind mib idecl u params|); [|reflexivity].
  cbn [andb option_map]. f_equal.
  symmetry. apply subst_instance_empty_case_application.
Qed.

Lemma translate_reject_case_universes Σ v ci p c brs :
  translate_case Σ ci (map_translated_predicate_universes v p)
    (subst_instance v c) (map (map_translated_branch_universes v) brs) =
  option_map (subst_instance v) (translate_case Σ ci p c brs).
Proof.
  destruct brs as [|br brs]; [|reflexivity].
  apply translate_empty_case_universes.
Qed.

Lemma translate_reject_term_universes Σ t v :
  translate_term translate_case reject_recursive_block reject_recursive_block Σ
    (PCUICAst.subst_instance_constr v t) =
  option_map (subst_instance v)
    (translate_term translate_case reject_recursive_block reject_recursive_block Σ t).
Proof.
  apply translate_term_universes;
    [apply translate_reject_case_universes|reflexivity|reflexivity].
Qed.

Module PredicateSource := PCUICAst.PCUICEnvironment.
Module PredicateTarget := PElimAst.PElimEnvironment.

Section PredicateContexts.
Context {cf : checker_flags} (Σ : PredicateTarget.global_env_ext).
Hypothesis formed : PElimTyping.wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses Σ.1.
Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block Σ).
Local Abbreviation context_at := (DeclarationTranslation.translate_context (fun _ => trans) 0).
Local Abbreviation decl_at := (DeclarationTranslation.translate_decl (fun _ => trans) 0).
Local Abbreviation term_related := (fun t tE => trans t = Some tE).

Lemma translate_context_map_terms Δ ΔE (f : nat -> PCUICAst.term -> PCUICAst.term)
    (fE : nat -> PElimAst.term -> PElimAst.term) :
  (forall i t, trans (f i t) = option_map (fE i) (trans t)) ->
  context_at Δ = Some ΔE ->
  context_at (mapi (fun i d => map_decl (f i) d) Δ) =
    Some (mapi (fun i d => map_decl (fE i) d) ΔE).
Proof.
  intros commute telescope.
  eapply ContextLemmas.translate_context_mapi; [|exact telescope].
  intros [na [b|] A s] dE i head_at;
    unfold ContextLemmas.Translation.translate_decl, map_decl in *;
    cbn [decl_name decl_sort decl_body decl_type] in *;
    destruct (trans A) as [AE|] eqn:translated; [|discriminate| |discriminate].
  - destruct (trans b) as [bE|] eqn:value_at; [|discriminate].
    injection head_at as <-. rw (commute i A) translated. cbn [bind option_map]. now rw (commute i b) value_at.
  - injection head_at as <-. now rw commute translated.
Qed.

Lemma translate_reject_lift_context n k Δ ΔE :
  context_at Δ = Some ΔE ->
  context_at (PredicateSource.lift_context n k Δ) =
  Some (PredicateTarget.lift_context n k ΔE).
Proof.
  intro telescope.
  pose proof (All2_length ((ContextLemmas.translate_context_declarations trans 0 _ _).1 telescope))
    as equal_length.
  rw PredicateSource.lift_context_alt PredicateTarget.lift_context_alt -equal_length.
  apply translate_context_map_terms; [|exact telescope].
  intros i t. now apply translate_reject_term_lift.
Qed.

Lemma translate_reject_subst_context σ σE k Δ ΔE :
  All2 term_related σ σE ->
  context_at Δ = Some ΔE ->
  context_at (PredicateSource.subst_context σ k Δ) =
  Some (PredicateTarget.subst_context σE k ΔE).
Proof.
  intros related telescope.
  pose proof (All2_length ((ContextLemmas.translate_context_declarations trans 0 _ _).1 telescope))
    as equal_length.
  rw PredicateSource.subst_context_alt PredicateTarget.subst_context_alt -equal_length.
  apply translate_context_map_terms; [|exact telescope].
  intros i t. now apply translate_reject_term_subst.
Qed.

Lemma translate_reject_extended_subst Δ ΔE n :
  context_at Δ = Some ΔE ->
  All2 term_related (PredicateSource.extended_subst Δ n) (PredicateTarget.extended_subst ΔE n).
Proof.
  intro telescope.
  apply (ContextLemmas.translate_context_declarations trans 0 _ _).1 in telescope.
  induction telescope as [|[na [b|] A s] dE Δ ΔE dE_at related ih] in n |- *; [constructor|..].
  all: unfold ContextLemmas.Translation.translate_decl in dE_at.
  all: cbn [decl_name decl_sort decl_body decl_type] in dE_at.
  all: destruct (trans A) as [AE|] eqn:translated; try discriminate.
  - destruct (trans b) as [bE|] eqn:value_at; [|discriminate].
    injection dE_at as <-. cbn [PredicateSource.extended_subst PredicateTarget.extended_subst decl_body].
    assert (counts : PredicateSource.context_assumptions Δ = PredicateTarget.context_assumptions ΔE).
    { pose proof ((ContextLemmas.translate_context_declarations trans 0 _ _).2 related) as translated_tail.
      now destruct (translate_context_sort_data _ _ _ Σ _ _ 0 translated_tail). }
    pose proof (All2_length (ih n)) as length_substitutions.
    constructor; [|apply ih].
    rw -(length_substitutions) -counts
      (translate_reject_term_subst Σ formed _ _ _ 0 (ih n))
      (translate_reject_term_lift Σ formed) value_at.
    reflexivity.
  - injection dE_at as <-.
    cbn [PredicateSource.extended_subst PredicateTarget.extended_subst decl_body].
    constructor; [reflexivity|apply ih].
Qed.

Lemma translate_reject_expand_lets_ctx Γ ΓE Δ ΔE :
  context_at Γ = Some ΓE ->
  context_at Δ = Some ΔE ->
  context_at (PredicateSource.expand_lets_ctx Γ Δ) =
  Some (PredicateTarget.expand_lets_ctx ΓE ΔE).
Proof.
  intros parameters indices.
  destruct (translate_context_sort_data _ _ _ Σ _ _ 0 parameters) as [counts _].
  pose proof (All2_length ((ContextLemmas.translate_context_declarations trans 0 _ _).1 parameters))
    as equal_length.
  unfold PredicateSource.expand_lets_ctx, PredicateSource.expand_lets_k_ctx,
    PredicateTarget.expand_lets_ctx, PredicateTarget.expand_lets_k_ctx.
  rw -counts -equal_length.
  apply translate_reject_subst_context; [now apply translate_reject_extended_subst|].
  now apply translate_reject_lift_context.
Qed.
End PredicateContexts.

Section PredicateArgumentContext.
Context (Σ : PredicateTarget.global_env_ext).
Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block Σ).
Local Abbreviation context_at := (DeclarationTranslation.translate_context (fun _ => trans) 0).
Local Abbreviation term_related := (fun t tE => trans t = Some tE).

Lemma translate_reject_app_context Γ ΓE Δ ΔE :
  context_at Γ = Some ΓE ->
  context_at Δ = Some ΔE ->
  context_at (app_context Γ Δ) = Some (ΓE ,,, ΔE).
Proof.
  intros params indices.
  apply (ContextLemmas.translate_context_declarations trans 0 _ _).2, All2_app.
  - exact ((ContextLemmas.translate_context_declarations trans 0 _ _).1 indices).
  - exact ((ContextLemmas.translate_context_declarations trans 0 _ _).1 params).
Qed.

Lemma translate_reject_to_extended_list_k Γ ΓE k :
  context_at Γ = Some ΓE ->
  All2 term_related (PredicateSource.to_extended_list_k Γ k)
    (PredicateTarget.to_extended_list_k ΓE k).
Proof.
  intro telescope.
  apply (ContextLemmas.translate_context_declarations trans 0 _ _).1 in telescope.
  induction telescope as [|[na [b|] A s] dE Γ ΓE head_at related ih] in k |- *; [constructor|..].
  all: unfold ContextLemmas.Translation.translate_decl in head_at.
  all: cbn [decl_name decl_sort decl_body decl_type] in head_at.
  all: destruct (trans A) as [AE|] eqn:translated; try discriminate.
  - destruct (trans b) as [bE|] eqn:value_at; [|discriminate].
    injection head_at as <-.
    rw PredicateSource.to_extended_list_k_cons PredicateTarget.to_extended_list_k_cons.
    apply ih.
  - injection head_at as <-.
    rw PredicateSource.to_extended_list_k_cons PredicateTarget.to_extended_list_k_cons.
    cbn [decl_body]. apply All2_app; [apply ih|].
    repeat constructor.
Qed.

Lemma translate_reject_set_names names Γ ΓE :
  context_at Γ = Some ΓE ->
  context_at (map2 PredicateSource.set_binder_name names Γ) = Some (map2 set_binder_name names ΓE).
Proof.
  intro telescope.
  apply (ContextLemmas.translate_context_declarations trans 0 _ _).2.
  apply (ContextLemmas.translate_context_declarations trans 0 _ _).1 in telescope.
  induction telescope as [|[na [b|] A s] dE Γ ΓE head_at related ih] in names |- *;
    destruct names as [|name names]; try solve [constructor].
  all: cbn [map2]; constructor; [|apply ih].
  all: unfold ContextLemmas.Translation.translate_decl in *.
  all: unfold PredicateSource.set_binder_name, PredicateTarget.set_binder_name in *.
  all: cbn [decl_name decl_sort decl_body decl_type] in *.
  all: destruct (trans A) as [AE|] eqn:translated; try discriminate.
  - destruct (trans b) as [bE|] eqn:value_at; [|discriminate].
    injection head_at as <-. reflexivity.
  - injection head_at as <-. reflexivity.
Qed.

Lemma translate_reject_argument_context ind mib mibE idecl ideclE u :
  context_at (subst_instance u mib.(PredicateSource.ind_params)) =
    Some (subst_instance u mibE.(PredicateTarget.ind_params)) ->
  context_at (subst_instance u idecl.(PredicateSource.ind_indices)) =
    Some (subst_instance u ideclE.(PredicateTarget.ind_indices)) ->
  idecl.(PredicateSource.ind_sort) = ideclE.(PredicateTarget.ind_sort) ->
  idecl.(PredicateSource.ind_relevance) = ideclE.(PredicateTarget.ind_relevance) ->
  context_at (PCUICEmptySignature.argument_context ind mib idecl u) =
  Some (PElimEmptySignature.argument_context ind mibE ideclE u).
Proof.
  intros params indices sorts relevance.
  unfold PCUICEmptySignature.argument_context, PElimEmptySignature.argument_context.
  rw -sorts -relevance. apply translate_context_vass; [exact indices|].
  change ((mlet args <- map_option_out (map trans
        (PredicateSource.to_extended_list (app_context (subst_instance u mib.(PredicateSource.ind_params))
          (subst_instance u idecl.(PredicateSource.ind_indices))))) ;;
      Some (PElimAst.tInd ind u args)) =
    Some (PElimAst.tInd ind u
      (PredicateTarget.to_extended_list (subst_instance u mibE.(PredicateTarget.ind_params) ,,,
        subst_instance u ideclE.(PredicateTarget.ind_indices))))).
  assert (arguments : All2 term_related
    (PredicateSource.to_extended_list (app_context (subst_instance u mib.(PredicateSource.ind_params))
      (subst_instance u idecl.(PredicateSource.ind_indices))))
    (PredicateTarget.to_extended_list (subst_instance u mibE.(PredicateTarget.ind_params) ,,,
      subst_instance u ideclE.(PredicateTarget.ind_indices)))).
  { apply translate_reject_to_extended_list_k.
    now apply translate_reject_app_context. }
  now rw (All2_map_option_out _ _ _ arguments).
Qed.
End PredicateArgumentContext.

Module SourcePredicateShape.
Import PCUICAst PCUICEnvironment PCUICCases PCUICLiftSubst PCUICUnivSubst
  PCUICCtxInst PCUICCaseInstantiation PCUICBranchInstantiation PCUICUnivSubstitutionConv.
(** Applying the let expansion to variables of assumptions compacts their
    indices, leaving let definitions out of the argument list. *)
Lemma extended_subst_assumptions Γ prefix n k :
  map (subst (prefix ++ extended_subst Γ n) k)
    (to_extended_list_k Γ (k + #|prefix|)) =
  map tRel (List.rev (seq (k + n) (context_assumptions Γ))).
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih] in prefix, n |- *; [reflexivity|..];
    rw to_extended_list_k_cons; cbn [decl_body extended_subst context_assumptions];
    cbn [decl_body].
  - set (entry := subst0 (extended_subst Γ n)
      (lift (context_assumptions Γ + n) #|extended_subst Γ n| b)).
    replace (prefix ++ entry :: extended_subst Γ n)
      with ((prefix ++ [entry]) ++ extended_subst Γ n) by now rw -app_assoc.
    replace (S (k + #|prefix|)) with (k + #|prefix ++ [entry]|)
      by (rw length_app; cbn; lia).
    apply ih.
  - rw map_app.
    replace (prefix ++ tRel n :: extended_subst Γ (S n))
      with ((prefix ++ [tRel n]) ++ extended_subst Γ (S n)) at 1
      by now rw -app_assoc.
    replace (S (k + #|prefix|)) with (k + #|prefix ++ [tRel n]|)
      by (rw length_app; cbn; lia).
    rw ih.
    cbn [map seq List.rev].
    rw map_app. replace (k + S n) with (S (k + n)) by lia.
    f_equal. f_equal.
    assert (entry : nth_error (prefix ++ tRel n :: extended_subst Γ (S n)) #|prefix| =
      Some (tRel n)).
    { now rw (nth_error_app_ge prefix _ #|prefix| (Nat.le_refl _)) Nat.sub_diag. }
    now rw (subst_rel_eq _ _ _ _ _ entry eq_refl).
Qed.

Lemma assumption_context_extended_list Γ k :
  assumption_context Γ ->
  to_extended_list_k Γ k = map tRel (List.rev (seq k #|Γ|)).
Proof.
  induction 1 as [|na s A Γ assumptions ih] in k |- *; [reflexivity|].
  rw to_extended_list_k_cons. cbn [decl_body length seq List.rev].
  rw ih map_app. reflexivity.
Qed.

Lemma expand_lets_ctx_extends_shape Γ Δ :
  map (expand_lets_k Γ #|Δ|) (to_extended_list (Γ ,,, Δ)) =
  to_extended_list (smash_context [] Γ ,,, expand_lets_ctx Γ Δ).
Proof.
  unfold expand_lets_k.
  assert (below : forall value, In value (to_extended_list (Γ ,,, Δ)) ->
    lift (context_assumptions Γ) (#|Δ| + #|Γ|) value = value).
  { intros value member. pose proof (to_extended_list_lift_above (Γ ,,, Δ)) as bounded.
    rw Forall_forall in bounded. specialize (bounded value member).
    destruct bounded as [j [-> bound]]. cbn.
    unfold app_context in bound. rw length_app in bound.
    now rw (proj2 (Nat.leb_gt _ _) bound). }
  assert (map_same : map (fun value =>
    subst (extended_subst Γ 0) #|Δ| (lift (context_assumptions Γ) (#|Δ| + #|Γ|) value))
      (to_extended_list (Γ ,,, Δ)) =
    map (subst (extended_subst Γ 0) #|Δ|) (to_extended_list (Γ ,,, Δ))).
  { apply map_ext_in. intros value member. now rw (below value member). }
  rw map_same.
  unfold to_extended_list.
  rw !to_extended_list_k_app_ctx !Nat.add_0_r map_app expand_lets_ctx_length.
  change (map (subst (extended_subst Γ 0) #|Δ|) (to_extended_list_k Γ #|Δ|) ++
    map (subst (extended_subst Γ 0) #|Δ|) (to_extended_list_k Δ 0) =
    to_extended_list_k (smash_context [] Γ) #|Δ| ++
      to_extended_list_k (expand_lets_ctx Γ Δ) 0).
  f_equal.
  - pose proof (extended_subst_assumptions Γ [] 0 #|Δ|) as compact.
    cbn [app length] in compact. rw !Nat.add_0_r in compact.
    rw compact (assumption_context_extended_list _ _ (assumption_context_smash_nil Γ)).
    now rw smash_context_length.
  - rw (PCUICCaseInstantiation.map_subst_to_extended_list_k_lt (extended_subst Γ 0) Δ 0 #|Δ| ltac:(lia)).
    unfold expand_lets_ctx, expand_lets_k_ctx.
    rw to_extended_list_k_subst. symmetry. apply to_extended_list_lift.
Qed.

Lemma expand_lets_ctx_inductive_argument Γ Δ ind u na s :
  expand_lets_ctx Γ (vass na s (tInd ind u (to_extended_list (Γ ,,, Δ))) :: Δ) =
  vass na s
    (tInd ind u (to_extended_list (smash_context [] Γ ,,, expand_lets_ctx Γ Δ))) ::
    expand_lets_ctx Γ Δ.
Proof.
  unfold expand_lets_ctx at 1. unfold expand_lets_k_ctx at 1.
  rw lift_context_snoc subst_context_snoc lift_context_length !Nat.add_0_r.
  unfold lift_decl, subst_decl, map_decl, snoc.
  cbn [vass decl_name decl_body decl_type decl_sort lift subst option_map].
  rw map_map.
  change (vass na s (tInd ind u
    (map (expand_lets_k Γ #|Δ|) (to_extended_list (Γ ,,, Δ)))) :: expand_lets_ctx Γ Δ =
    vass na s (tInd ind u
      (to_extended_list (smash_context [] Γ ,,, expand_lets_ctx Γ Δ))) :: expand_lets_ctx Γ Δ).
  now rw expand_lets_ctx_extends_shape.
Qed.

Lemma expand_lets_instantiated_extended_list u Γ Δ :
  to_extended_list (smash_context [] (subst_instance u Γ) ,,,
    expand_lets_ctx (subst_instance u Γ) (subst_instance u Δ)) =
  to_extended_list (smash_context [] Γ ,,, expand_lets_ctx Γ Δ).
Proof.
  rw -PCUICUnivSubstitutionConv.subst_instance_expand_lets_ctx.
  unfold to_extended_list. rw !to_extended_list_k_app_ctx.
  rw subst_instance_length PCUICLiftSubst.map_subst_instance_to_extended_list_k.
  f_equal.
  rw !assumption_context_extended_list; try apply assumption_context_smash_nil.
  now rw !smash_context_length context_assumptions_subst_instance.
Qed.

(** The packed source predicate uses the same specialized telescope as the
    empty signature. The stored predicate names rename the generated binders. *)
Lemma source_empty_predicate_context ind mib idecl (p : predicate term) :
  subst_instance_instance p.(puinst) (abstract_instance mib.(ind_universes)) = p.(puinst) ->
  case_predicate_context ind mib idecl p =
  map2 set_binder_name (forget_types p.(pcontext))
    (subst_context (List.rev p.(pparams)) 0
      (expand_lets_ctx (subst_instance p.(puinst) mib.(ind_params))
        (PCUICEmptySignature.argument_context ind mib idecl p.(puinst)))).
Proof.
  intro instance.
  unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  rw inst_case_ind_predicate_context /PCUICEmptySignature.argument_context
    expand_lets_ctx_inductive_argument subst_context_snoc /snoc.
  rw Nat.add_0_r !expand_lets_ctx_length ?subst_instance_length.
  rw PCUICUnivSubstitutionConv.subst_instance_expand_lets_ctx.
  rw expand_lets_instantiated_extended_list.
  cbn [subst_decl map_decl decl_name decl_body decl_type decl_sort option_map].
  set (raw := to_extended_list
    (smash_context [] mib.(ind_params) ,,, expand_lets_ctx mib.(ind_params) idecl.(ind_indices))).
  change (subst_instance_instance p.(puinst) (abstract_instance mib.(ind_universes)) = p.(puinst))
    in instance.
  assert (expanded_ind : subst_instance p.(puinst)
    (tInd ind (abstract_instance mib.(ind_universes)) raw) = tInd ind p.(puinst) raw).
  { cbn. rw instance. f_equal. apply PCUICUnivSubst.map_subst_instance_to_extended_list_k. }
  rw expanded_ind.
  now destruct (forget_types p.(pcontext)).
Qed.
End SourcePredicateShape.

Section PackedPredicateTranslation.
Context {cf : checker_flags} (Σ : PredicateTarget.global_env_ext).
Hypothesis formed : PElimTyping.wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses Σ.1.
Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block Σ).
Local Abbreviation context_at := (DeclarationTranslation.translate_context (fun _ => trans)).
Local Abbreviation term_related := (fun t tE => trans t = Some tE).

(** Translate the generated predicate telescope to the focused PElim motive
    telescope, with both using the binder names stored by the source match. *)
Lemma translate_reject_case_predicate_context ind mib mibE idecl ideclE p paramsE :
  context_at 0 mib.(PredicateSource.ind_params) = Some mibE.(PredicateTarget.ind_params) ->
  context_at #|mib.(PredicateSource.ind_params)| idecl.(PredicateSource.ind_indices) =
    Some ideclE.(PredicateTarget.ind_indices) ->
  idecl.(PredicateSource.ind_sort) = ideclE.(PredicateTarget.ind_sort) ->
  idecl.(PredicateSource.ind_relevance) = ideclE.(PredicateTarget.ind_relevance) ->
  subst_instance_instance p.(PCUICAst.puinst) (abstract_instance mib.(PredicateSource.ind_universes)) =
    p.(PCUICAst.puinst) ->
  All2 term_related p.(PCUICAst.pparams) paramsE ->
  context_at 0 (PCUICCases.case_predicate_context ind mib idecl p) =
  Some (map2 set_binder_name (forget_types p.(PCUICAst.pcontext))
    (motive_arguments ind mibE ideclE p.(PCUICAst.puinst) paramsE)).
Proof.
  intros parameters indices sort_at relevance_at instance related.
  pose (u := p.(PCUICAst.puinst)).
  assert (u_params : context_at 0 (subst_instance u mib.(PredicateSource.ind_params)) =
      Some (subst_instance u mibE.(PredicateTarget.ind_params))).
  { apply translate_context_universes; [intro t; apply translate_reject_term_universes|exact parameters]. }
  assert (u_indices : context_at 0 (subst_instance u idecl.(PredicateSource.ind_indices)) =
      Some (subst_instance u ideclE.(PredicateTarget.ind_indices))).
  { apply translate_context_universes; [intro t; apply translate_reject_term_universes|].
    apply (ContextLemmas.translate_context_declarations trans 0 _ _).2.
    exact ((ContextLemmas.translate_context_declarations trans #|mib.(PredicateSource.ind_params)| _ _).1
      indices). }
  rw (SourcePredicateShape.source_empty_predicate_context _ _ _ _ instance).
  apply translate_reject_set_names; unfold motive_arguments.
  apply translate_reject_subst_context; [exact formed|now apply All2_rev|].
  apply translate_reject_expand_lets_ctx; [exact formed|exact u_params|].
  now apply translate_reject_argument_context.
Qed.
End PackedPredicateTranslation.

(** Consume a leading block of substitution entries that the term skips. *)
Local Lemma subst_lift_consume prefix suffix k t :
  subst (prefix ++ suffix) k (lift #|prefix| k t) = subst suffix k t.
Proof.
  now rw subst_app_simpl -(commut_lift_subst_rec _ suffix _ k k (Nat.le_refl k))
    subst_lift_cancel.
Qed.

Local Lemma subst_context_lift_consume prefix suffix k Δ :
  subst_context (prefix ++ suffix) k (lift_context #|prefix| k Δ) =
  subst_context suffix k Δ.
Proof.
  induction Δ as [|[na [body|] A sd] Δ ih]; [reflexivity|..];
    rw lift_context_cons !subst_context_snoc /snoc lift_context_length ih;
    unfold subst_decl, lift_decl, map_decl; cbn; now rw !subst_lift_consume.
Qed.

Local Lemma lift_extended_substitution Δ k :
  extended_subst Δ k = map (lift0 k) (extended_subst Δ 0).
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in k |- *; [reflexivity|..].
  - cbn [extended_subst decl_body map]. rw ih. f_equal.
    rw distr_lift_subst !extended_subst_length !length_map !extended_subst_length.
    f_equal. rw Nat.add_0_r.
    rw simpl_lift; try lia. f_equal. lia.
  - cbn [extended_subst decl_body map lift]. f_equal.
    { cbn. now rw Nat.add_0_r. }
    rw (ih (S k)) (ih 1) map_map. apply map_ext. intros term.
    now rw (simpl_lift _ 1 0 k 0 ltac:(lia) ltac:(lia)) Nat.add_1_r.
Qed.

(** The application walk evaluates parameter lets at the supplied arguments. *)
Lemma parameter_walk_substitution Δ args σ :
  spine_substitution (List.rev Δ) args [] = Some σ ->
  σ = map (subst0 (List.rev args)) (extended_subst Δ 0).
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in args, σ |- *.
  - destruct args; [|discriminate]. now intros [= <-].
  - cbn [List.rev]. intros done_all.
    pose proof (spine_substitution_lengths _ _ _ _ done_all) as [count _].
    rw context_assumptions_app context_assumptions_rev /= Nat.add_0_r in count.
    rw -(app_nil_r args) in done_all.
    destruct (spine_substitution_split (List.rev Δ) [vdef na s b A] args [] [] σ)
      as [σΔ [done_scope last]].
    + now rw context_assumptions_rev.
    + exact done_all.
    + cbn in last. injection last as <-.
      cbn [extended_subst decl_body List.map]. rw -(ih _ _ done_scope). f_equal.
      rw (ih _ _ done_scope).
      pose proof (distr_subst_rec
        (lift (context_assumptions Δ + 0) #|extended_subst Δ 0| b)
        (extended_subst Δ 0) (List.rev args) 0 0) as compose.
      cbn [Nat.add] in compose. rw Nat.add_0_r in compose.
      rw Nat.add_0_r compose !extended_subst_length -count -(List.length_rev args).
      now rw Nat.add_0_r subst_lift_cancel.
  - induction args as [|arg args _] using rev_ind.
    + cbn [List.rev]. intros impossible.
      pose proof (spine_substitution_lengths _ _ _ _ impossible) as [count _].
      rw context_assumptions_app context_assumptions_rev /= in count. lia.
    + cbn [List.rev]. intros done_all.
      pose proof (spine_substitution_lengths _ _ _ _ done_all) as [count _].
      rw context_assumptions_app context_assumptions_rev length_app /= in count.
      assert (count_args : #|args| = context_assumptions (List.rev Δ))
        by (rw context_assumptions_rev; lia).
      destruct (spine_substitution_split (List.rev Δ) [vass na s A] args [arg] [] σ
        count_args done_all) as [σΔ [done_scope last]].
      cbn in last. injection last as <-.
      cbn [extended_subst decl_body List.map].
      rw List.rev_app_distr /= lift_zero.
      f_equal.
      rw (ih _ _ done_scope).
      rw (lift_extended_substitution Δ 1) map_map.
      apply map_ext; intros term.
      symmetry. exact (subst_lift_consume [arg] (List.rev args) 0 term).
Qed.


Lemma parameter_walk_expand_lets params args σ Δ :
  spine_substitution (List.rev params) args [] = Some σ ->
  subst_context σ 0 Δ =
  subst_context (List.rev args) 0 (expand_lets_ctx params Δ).
Proof.
  intros walk.
  pose proof (spine_substitution_lengths _ _ _ _ walk) as [number _].
  rw context_assumptions_rev -(List.length_rev args) in number.
  unfold expand_lets_ctx, expand_lets_k_ctx.
  rw subst_subst_context extended_subst_length -number (parameter_walk_substitution _ _ _ walk).
  assert (canceled :
    subst_context (List.rev args) #|params|
      (lift_context #|List.rev args| #|params| Δ) = Δ).
  { induction Δ as [|[na [b|] A sd] Δ ih]; [reflexivity|..];
      rw lift_context_cons subst_context_snoc /snoc lift_context_length ih;
      unfold subst_decl, lift_decl, map_decl; cbn; now rw !subst_lift_cancel. }
  cbn [Nat.add]. now rw Nat.add_0_r canceled.
Qed.

(** Lifting declarations preserves which entries are assumptions. *)
Local Lemma reln_lift_context args k Γ n cut :
  reln args k (lift_context n cut Γ) = reln args k Γ.
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih] in args, k |- *; [reflexivity|..];
    rw lift_context_cons; cbn [lift_decl map_decl reln decl_body]; apply ih.
Qed.

(** The selected motive and the indices/scrutinee are recovered from the
    completed application substitution. Binder names come from the signature. *)
Lemma instantiate_result_type ind mib idecl u s params motives arguments args_sub combined selected :
  #|motives| = #|mib.(ind_bodies)| ->
  nth_error motives ind.(inductive_ind) = Some selected ->
  let Δ := PElimEmptySignature.argument_context ind mib idecl u in
  let telescope := lift_context #|mib.(ind_bodies)| 0 Δ in
  spine_substitution (List.rev telescope) arguments (List.rev motives ++ params) =
    Some (args_sub ++ List.rev motives ++ params) ->
  #|args_sub| = #|Δ| ->
  combined = args_sub ++ List.rev motives ++ params ->
  subst0 combined (PElimEmptySignature.result_type ind mib idecl u s) =
  mkApps selected (app_spine (subst_context params 0 Δ)
    (Sort.super s) (tSort s) arguments).
Proof.
  intros motive_count selected_at Δ telescope walk sub_length ->.
  unfold PElimEmptySignature.result_type, PElimEmptySignature.apply_motive.
  fold Δ. rw subst_mkApps subst_app_spine.
  pose proof (spine_substitution_arguments _ _ _ _ walk) as arguments_at.
  rw List.rev_involutive in arguments_at.
  unfold telescope in arguments_at.
  unfold to_extended_list, to_extended_list_k in arguments_at |- *.
  rw reln_lift_context in arguments_at.
  rw arguments_at.
  assert (motive_at : nth_error (List.rev motives)
    (#|mib.(ind_bodies)| - S ind.(inductive_ind)) = Some selected).
  { rw -motive_count -(nth_error_rev motives _ (nth_error_Some_length selected_at)).
    exact selected_at. }
  assert (focused_at : subst0 (args_sub ++ List.rev motives ++ params)
    (tRel (#|Δ| + (#|mib.(ind_bodies)| - S ind.(inductive_ind)))) = selected).
  { cbn [subst]. rw Nat.sub_0_r.
    have bound : #|args_sub| <= #|Δ| + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) by lia.
    rw (nth_error_app_ge args_sub (List.rev motives ++ params) _ bound) sub_length.
    replace (#|Δ| + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) - #|Δ|) with
      (#|mib.(ind_bodies)| - S ind.(inductive_ind)) by lia.
    rw (nth_error_app_left _ _ _ _ motive_at) lift_zero. reflexivity. }
  rw focused_at.
  change (subst _ _ (tSort (Sort.super s))) with (tSort (Sort.super s)).
  rw app_assoc.
  replace (#|Δ| + #|mib.(ind_bodies)|) with (#|args_sub ++ List.rev motives|)
    by (now rw length_app List.length_rev sub_length motive_count).
  now rw subst_context_lift_consume.
Qed.

Import PElimEnvTyping.

Section NativeSignatureTyping.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed :=
  (typing empty_positivity_induction_hypotheses Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation sorted_context := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).

Context (weaken : forall Γ t T, typed Γ t T ->
  typing_insert_pred empty_positivity_induction_hypotheses (Σ := Σ) Γ t T).

Local Lemma sorted_lift_context n k Δ :
  sorted_context Δ -> sorted_context (lift_context n k Δ).
Proof.
  induction 1 as [|[na [b|] A sd] Δ sort_ok rest ih]; [constructor|..].
  all: rw lift_context_cons; now constructor.
Qed.

Local Lemma it_sort_of_prod_type_relevant Δ q :
  isSortRel (it_sort_of_prod Δ (sType q)) Relevant.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in q |- *; cbn; try reflexivity.
  - apply ih.
  - destruct sd; cbn; apply ih.
Qed.

(** Adding the mutually declared motives preserves formation of a component's
    index and scrutinee declarations. *)
Lemma empty_eliminator_argument_context_insert Γ ind mib idecl u added :
  local (PElimEmptySignature.argument_context ind mib idecl u ++ subst_instance u mib.(ind_params) ++ Γ) ->
  local (added ++ subst_instance u mib.(ind_params) ++ Γ) ->
  local (lift_context #|added| 0 (PElimEmptySignature.argument_context ind mib idecl u) ++
    added ++ subst_instance u mib.(ind_params) ++ Γ).
Proof.
  apply (wf_local_insert_context _ _ weaken).
Qed.

(** Each empty component contributes one relevant motive. The motive quantifies
    over the component's own indices and its empty scrutinee, under the previously
    introduced motives and the shared parameters. *)
Lemma empty_motive_context_formed Γ ind mib u s :
  wf_sort Σ s ->
  local (subst_instance u mib.(ind_params) ++ Γ) ->
  (forall i idecl, nth_error mib.(ind_bodies) i = Some idecl ->
    let arguments := PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mib idecl u in
    local (arguments ++ subst_instance u mib.(ind_params) ++ Γ) × sorted_context arguments) ->
  local (PElimEmptySignature.motive_context ind mib u s ++ subst_instance u mib.(ind_params) ++ Γ) ×
  sorted_context (PElimEmptySignature.motive_context ind mib u s).
Proof.
  intros result_sort params arity_evidence.
  pose (base := subst_instance u mib.(ind_params) ++ Γ).
  pose (arguments := fun i => PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mib).
  pose (motive := fun i idecl =>
    let Δ := lift_context i 0 (arguments i idecl u) in
    vass (mkBindAnn (nNamed "P") Relevant) (it_sort_of_prod Δ (Sort.super s))
      (it_mkProd_or_LetIn Δ (Sort.super s) (tSort s))).
  assert (each : Alli (fun i idecl =>
    local (arguments i idecl u ++ base) × sorted_context (arguments i idecl u))
    0 mib.(ind_bodies)).
  { apply forall_nth_error_Alli. cbn [Nat.add]. exact arity_evidence. }
  assert (form : forall i components
    (ready : Alli (fun i idecl =>
      local (arguments i idecl u ++ base) × sorted_context (arguments i idecl u)) i components)
    motives,
    #|motives| = i ->
    local (motives ++ base) -> sorted_context motives ->
    local (List.rev (mapi_rec motive components i) ++ motives ++ base) ×
    sorted_context (List.rev (mapi_rec motive components i) ++ motives)).
  { intros i components ready. induction ready as [i|i idecl components [context_ok sorts] ready ih]; intros preceding count formed preceding_sorts.
    - cbn. now split.
    - cbn [mapi_rec List.rev]. rw -!app_assoc. cbn [app].
      apply (ih (motive i idecl :: preceding)); [cbn; congruence| |].
      + cbn [app]. apply All_local_env_snoc; [exact formed|].
        unfold motive. cbn [vass decl_body decl_name decl_sort decl_type].
        pose proof (wf_local_insert_context _ _ weaken base (arguments i idecl u)
          preceding context_ok formed) as under_motives.
        rw count in under_motives.
        pose proof (sorted_lift_context i 0 _ sorts) as arg_sorts.
        assert (sorted_motive : typed (preceding ++ base)
          (it_mkProd_or_LetIn (lift_context i 0 (arguments i idecl u)) (Sort.super s) (tSort s))
          (tSort (it_sort_of_prod (lift_context i 0 (arguments i idecl u)) (Sort.super s)))).
        { apply type_annotated_prod; [exact arg_sorts|now apply wf_sort_super|].
          now apply type_Sort. }
        split; [exact tt|]. eexists. split; [exact sorted_motive|]. constructor.
        split; [reflexivity|]. cbn.
        destruct s; apply it_sort_of_prod_type_relevant.
      + constructor; [|exact preceding_sorts]. unfold motive. cbn [decl_sort].
        apply wf_sort_annotated_prod; [now apply sorted_lift_context|now apply wf_sort_super]. }
  specialize (form 0 _ each [] eq_refl params All_nil).
  now rw app_nil_r in form.
Qed.


Local Lemma to_extended_list_lift_ctx n k Δ :
  to_extended_list (lift_context n k Δ) = to_extended_list Δ.
Proof.
  unfold to_extended_list. generalize 0 as depth.
  induction Δ as [|[na [b|] A sd] Δ ih]; intros depth; [reflexivity|..].
  all: rw lift_context_cons !to_extended_list_k_cons; cbn [lift_decl map_decl decl_body].
  all: now rw ih.
Qed.

Context
  (self_instantiation : forall base Δ, local (Δ ++ base) ->
    ctx_inst typed (Δ ++ base) (to_extended_list Δ)
      (List.rev (lift_context #|Δ| 0 Δ)))
  (sort_let_subst : forall Γ na sd b A T s,
    typed (Γ ,, vdef na sd b A) T (tSort s) ->
    typed Γ (subst0 [b] T) (tSort s))
  (sort_assumption_subst : forall Γ na sd A T s a,
    typed (Γ ,, vass na sd A) T (tSort s) ->
    typed Γ a A -> typed Γ (subst0 [a] T) (tSort s)).

(** A selected motive has its original dependent function type lifted to
    the complete signature telescope. Self-instantiation supplies precisely
    its indices and scrutinee, even when the indices contain local lets. *)
Lemma empty_eliminator_signature_sorted Γ ind mib idecl u s :
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  wf_sort Σ s ->
  local (subst_instance u mib.(ind_params) ++ Γ) ->
  sorted_context (subst_instance u mib.(ind_params)) ->
  (forall i idecl, nth_error mib.(ind_bodies) i = Some idecl ->
    let arguments := PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mib idecl u in
    local (arguments ++ subst_instance u mib.(ind_params) ++ Γ) × sorted_context arguments) ->
  typed Γ (PElimEmptySignature.eliminator_type ind mib idecl u s)
    (tSort (it_sort_of_prod (PElimEmptySignature.eliminator_context ind mib idecl u s) s)).
Proof.
  intros selected result_sort params_wf params_sorts each.
  destruct (empty_motive_context_formed Γ ind mib u s result_sort params_wf each)
    as [motives_wf motives_sorts].
  pose (params := subst_instance u mib.(ind_params)).
  pose (motives := PElimEmptySignature.motive_context ind mib u s).
  pose (arguments := PElimEmptySignature.argument_context ind mib idecl u).
  pose (placed := lift_context #|motives| 0 arguments).
  pose (signature := placed ++ motives ++ params).
  assert (num_motives : #|motives| = #|mib.(ind_bodies)|).
  { unfold motives, PElimEmptySignature.motive_context. now rw List.length_rev mapi_length. }
  assert (num_placed : #|placed| = #|arguments|) by apply lift_context_length.
  pose proof (each _ _ selected) as here.
  destruct ind as [kn focus]. cbn in selected.
  destruct here as [args_wf args_sorts].
  change (local (arguments ++ params ++ Γ)) in args_wf.
  change (sorted_context arguments) in args_sorts.
  change (local (motives ++ params ++ Γ)) in motives_wf.
  pose proof (empty_eliminator_argument_context_insert Γ _ mib idecl u motives args_wf motives_wf)
    as signature_wf.
  change (local (placed ++ motives ++ params ++ Γ)) in signature_wf.
  unfold PElimEmptySignature.eliminator_type.
  change (typed Γ (it_mkProd_or_LetIn signature s
    (PElimEmptySignature.result_type (mkInd kn focus) mib idecl u s))
    (tSort (it_sort_of_prod signature s))).
  apply type_annotated_prod; [|exact result_sort|].
  - unfold signature. apply All_app_inv; [now apply sorted_lift_context|].
    now apply All_app_inv.
  - assert (focus_bound : focus < #|mib.(ind_bodies)|) by now apply nth_error_Some_length in selected.
    pose (depth := #|arguments| + #|mib.(ind_bodies)|).
    pose (position := #|arguments| + (#|mib.(ind_bodies)| - S focus)).
    pose (motive_arguments := lift_context depth 0 arguments).
    assert (lookup : nth_error (signature ++ Γ) position =
      Some (vass (mkBindAnn (nNamed "P") Relevant)
        (it_sort_of_prod (lift_context focus 0 arguments) (Sort.super s))
        (it_mkProd_or_LetIn (lift_context focus 0 arguments) (Sort.super s) (tSort s)))).
    { unfold position, signature.
      rw -!app_assoc.
      assert (past_placed : #|placed| <= #|arguments| + (#|mib.(ind_bodies)| - S focus)) by (rw num_placed; lia).
      rw (nth_error_app_ge _ _ _ past_placed).
      rw num_placed.
      replace (#|arguments| + (#|mib.(ind_bodies)| - S focus) - #|arguments|)
        with (#|mib.(ind_bodies)| - S focus) by lia.
      assert (inside_motives : #|mib.(ind_bodies)| - S focus < #|motives|) by (rw num_motives; lia).
      rw (nth_error_app_lt _ _ _ inside_motives).
      unfold motives, PElimEmptySignature.motive_context.
      lazymatch goal with |- nth_error (List.rev ?mapped) _ = _ =>
        assert (n_mapped : #|mapped| = #|mib.(ind_bodies)|) by apply mapi_length;
        assert (in_mapped : focus < #|mapped|) by (rw n_mapped; exact focus_bound);
        pose proof (nth_error_rev mapped focus in_mapped) as backwards
      end.
      rw n_mapped in backwards. rw -backwards.
      rw nth_error_mapi selected. reflexivity. }
    assert (head_typed : typed (signature ++ Γ) (tRel position)
      (it_mkProd_or_LetIn motive_arguments (Sort.super s) (tSort s))).
    { assert (local_signature : local (signature ++ Γ)).
      { unfold signature. now rw -!app_assoc. }
      pose proof (type_Rel _ Σ _ _ _ local_signature lookup) as head_typed.
      cbn [decl_type vass] in head_typed. rw lift_it_mkProd_or_LetIn in head_typed.
      cbn [lift] in head_typed. rw lift_context_same_cut in head_typed.
      replace (S position + focus) with depth in head_typed; [exact head_typed|].
      unfold position, depth. lia. }
    assert (under_arguments : local (motive_arguments ++ signature ++ Γ)).
    { unfold motive_arguments, signature.
      pose proof (wf_local_insert_context _ _ weaken (params ++ Γ) arguments
        (placed ++ motives) args_wf) as moved.
      rw length_app num_motives num_placed in moved. fold depth in moved.
      rw -!app_assoc in moved. rw -!app_assoc. now apply moved. }
    assert (motive_sorts : sorted_context motive_arguments) by now apply sorted_lift_context.
    assert (head_sorted : typed (signature ++ Γ)
      (it_mkProd_or_LetIn motive_arguments (Sort.super s) (tSort s))
      (tSort (it_sort_of_prod motive_arguments (Sort.super s)))).
    { apply type_annotated_prod; [exact motive_sorts|now apply wf_sort_super|].
      apply type_Sort; [|exact result_sort]. exact under_arguments. }
    assert (walk : ctx_inst typed (signature ++ Γ) (to_extended_list arguments)
      (List.rev motive_arguments)).
    { pose proof (self_instantiation (motives ++ params ++ Γ) placed signature_wf) as own.
      unfold signature. rw -!app_assoc.
      unfold placed at 1 in own. rw to_extended_list_lift_ctx in own.
      rw num_placed in own. unfold placed in own. rw lift_context_same_cut num_motives in own.
      unfold placed, motive_arguments, depth. now rw num_motives. }
    destruct (type_app_spine _ sort_let_subst sort_assumption_subst
      (signature ++ Γ) motive_arguments (to_extended_list arguments) (tRel position)
      (Sort.super s) (tSort s) motive_sorts (wf_sort_super s result_sort)
      walk head_typed head_sorted) as [values [_ [body _]]].
    unfold PElimEmptySignature.result_type, PElimEmptySignature.apply_motive.
    exact body.
Qed.

End NativeSignatureTyping.

(** Each motive expects only the chosen parameter substitution. The preceding
    motives in the signature occupy slots but do not occur in its domain. *)
Lemma ctx_inst_empty_motives (typing : context -> term -> term -> Type)
    Γ ind mib u s σ motives :
  All2i (fun i idecl motive =>
    let raw := PElimEmptySignature.argument_context
      (mkInd ind.(inductive_mind) i) mib idecl u in
    typing Γ motive (it_mkProd_or_LetIn (subst_context σ 0 raw) (Sort.super s) (tSort s)))
    0 mib.(ind_bodies) motives ->
  ctx_inst typing Γ motives
    (subst_telescope σ 0 (List.rev (PElimEmptySignature.motive_context ind mib u s))).
Proof.
  unfold PElimEmptySignature.motive_context. rw List.rev_involutive.
  set (raw := fun i idecl => PElimEmptySignature.argument_context
      (mkInd ind.(inductive_mind) i) mib idecl u).
  set (decl := fun i idecl =>
    let Δ := lift_context i 0 (raw i idecl) in
    vass (mkBindAnn (nNamed "P") Relevant) (it_sort_of_prod Δ (Sort.super s))
      (it_mkProd_or_LetIn Δ (Sort.super s) (tSort s))).
  assert (walk : forall i components values,
    All2i (fun i idecl value =>
      typing Γ value (it_mkProd_or_LetIn (subst_context σ 0 (raw i idecl))
        (Sort.super s) (tSort s))) i components values ->
    forall prefix,
    #|prefix| = i ->
    ctx_inst typing Γ values (subst_telescope (prefix ++ σ) 0
      (mapi_rec decl components i))).
  { intros i components values motives_typed.
    induction motives_typed as [pos|pos idecl value components values typed rest ih];
      intros prefix length_prefix.
    - constructor.
    - cbn [mapi_rec]. rw subst_telescope_cons.
      eapply ctx_inst_ass.
      + unfold subst_decl, map_decl, decl. cbn [decl_type].
        rw subst_it_mkProd_or_LetIn -length_prefix subst_context_lift_consume length_prefix.
        exact typed.
      + pose proof (ih (value :: prefix) (f_equal S length_prefix)) as walked.
        change (ctx_inst typing Γ values (subst_telescope ([value] ++ (prefix ++ σ)) 0
          (mapi_rec decl components (S pos)))) in walked.
        now rw subst_app_telescope in walked. }
  intros motives_typed. exact (walk _ _ _ motives_typed [] eq_refl).
Qed.

Lemma translated_context_binder_names Σ Γ ΓE depth :
  DeclarationTranslation.translate_context
    (fun _ => translate_term translate_case reject_recursive_block reject_recursive_block Σ)
    depth Γ = Some ΓE ->
  forget_types Γ = forget_types ΓE.
Proof.
  intro telescope.
  apply (ContextLemmas.translate_context_declarations _ _ _ _).1 in telescope.
  induction telescope as [|[na [b|] A sd] dE Γ ΓE head_at rest ih]; [reflexivity|..].
  all: unfold ContextLemmas.Translation.translate_decl in head_at.
  all: cbn [decl_name decl_type decl_body decl_sort] in head_at.
  all: destruct (translate_term translate_case reject_recursive_block reject_recursive_block Σ A);
    try discriminate.
  - destruct (translate_term translate_case reject_recursive_block reject_recursive_block Σ b);
      try discriminate.
    injection head_at as <-. cbn [forget_types map decl_name]. f_equal. exact ih.
  - injection head_at as <-. cbn [forget_types map decl_name]. f_equal. exact ih.
Qed.

Lemma motive_arguments_names ind mib idecl u params :
  forget_types (motive_arguments ind mib idecl u params) =
  mkBindAnn (nNamed "x") idecl.(ind_relevance) :: forget_types idecl.(ind_indices).
Proof.
  unfold motive_arguments, expand_lets_ctx, expand_lets_k_ctx, subst_context, lift_context.
  rw !forget_types_fold_context_k.
  unfold PElimEmptySignature.argument_context, forget_types.
  cbn [map vass decl_name]. f_equal.
  unfold subst_instance, subst_instance_context, map_context_su.
  rw map_map. reflexivity.
Qed.

(** Source case formation checks the relevance of every predicate binder.
    Translation preserves those relevances in the focused motive telescope. *)
Lemma motive_arguments_names_related ΣE ind mib mibE idecl ideclE p paramsE :
  PCUICCases.wf_predicate mib idecl p ->
  DeclarationTranslation.translate_context
    (fun _ => translate_term translate_case reject_recursive_block reject_recursive_block ΣE)
    #|mib.(PredicateSource.ind_params)| idecl.(PredicateSource.ind_indices) = Some ideclE.(ind_indices) ->
  idecl.(PredicateSource.ind_relevance) = ideclE.(ind_relevance) ->
  let names := forget_types p.(PCUICAst.pcontext) in
  let args := motive_arguments ind mibE ideclE p.(PCUICAst.puinst) paramsE in
  All2 same_decl_up_to_name args (map2 set_binder_name names args).
Proof.
  intros [_ source_names] indices relevance names args. apply rename_context_matches.
  apply (proj1 (Forall2_map_right (fun na na' : aname => eq_binder_annot na' na) decl_name _ _)).
  change (Forall2 (fun na na' : aname => eq_binder_annot na' na) names (forget_types args)).
  unfold args. rw motive_arguments_names -relevance -(translated_context_binder_names _ _ _ _ indices).
  apply (proj2 (Forall2_map_right (fun na na' : aname => eq_binder_annot na na') decl_name _ _))
    in source_names.
  cbn [map PCUICCases.idecl_binder decl_name] in source_names.
  unfold names.
  inversion source_names as [|name ctor more indices_names first tail].
  constructor.
  - exact (eq_sym first).
  - eapply Forall2_impl; [exact tail|]. intros x y same. symmetry. exact same.
Qed.


Local Lemma empty_motive_telescope_assumptions ind mib u s :
  All (fun d : context_decl => d.(decl_body) = None)
    (List.rev (PElimEmptySignature.motive_context ind mib u s)).
Proof.
  unfold PElimEmptySignature.motive_context. rw List.rev_involutive.
  apply All_mapi.
  match goal with
  | |- Alli ?property 0 ?components =>
      assert (all_positions : forall bodies i, Alli property i bodies)
  end.
  - intros bodies i. induction bodies in i |- *; constructor; auto; reflexivity.
  - apply all_positions.
Qed.

(** Split the signature into the parameter, motive and focused argument
    telescopes, and compute the substitutions entering the last two parts. *)
Local Lemma empty_eliminator_spine_layout ind mib idecl u s params motives σ :
  let param_ctx := subst_instance u mib.(ind_params) in
  let motive_ctx := PElimEmptySignature.motive_context ind mib u s in
  let raw := PElimEmptySignature.argument_context ind mib idecl u in
  let arg_ctx := lift_context #|mib.(ind_bodies)| 0 raw in
  let telescope := PElimEmptySignature.eliminator_context ind mib idecl u s in
  let focused := motive_arguments ind mib idecl u params in
  #|motives| = #|mib.(ind_bodies)| ->
  spine_substitution (List.rev param_ctx) params [] = Some σ ->
  (List.rev telescope = List.rev param_ctx ++ List.rev motive_ctx ++ List.rev arg_ctx) ×
  (spine_substitution (List.rev motive_ctx) motives σ = Some (List.rev motives ++ σ)) ×
  (subst_telescope (List.rev motives ++ σ) 0 (List.rev arg_ctx) = List.rev focused).
Proof.
  intros param_ctx motive_ctx raw arg_ctx telescope focused motive_length param_sub.
  have motive_ctx_length : #|motive_ctx| = #|mib.(ind_bodies)|.
  { unfold motive_ctx, PElimEmptySignature.motive_context.
    now rw List.length_rev mapi_length. }
  split; [|split].
  - unfold telescope, PElimEmptySignature.eliminator_context, arg_ctx.
    fold motive_ctx raw param_ctx.
    now rw !List.rev_app_distr -app_assoc motive_ctx_length.
  - apply spine_substitution_assumptions; [apply empty_motive_telescope_assumptions|].
    now rw List.length_rev motive_ctx_length.
  - apply rev_inj. rw rev_subst_telescope !List.rev_involutive.
    unfold arg_ctx. rw -motive_length -(List.length_rev motives)
      subst_context_lift_consume.
    exact (parameter_walk_expand_lets _ _ _ _ param_sub).
Qed.

(** The exact completed substitution gives the focused motive applied to the
    indices and scrutinee with the annotations from the specialized signature. *)
Lemma empty_eliminator_result_instantiated ind mib idecl u s params motives args σ τ motive :
  let param_ctx := subst_instance u mib.(ind_params) in
  let telescope := PElimEmptySignature.eliminator_context ind mib idecl u s in
  let result := PElimEmptySignature.result_type ind mib idecl u s in
  let focused := motive_arguments ind mib idecl u params in
  #|motives| = #|mib.(ind_bodies)| ->
  spine_substitution (List.rev param_ctx) params [] = Some σ ->
  spine_substitution (List.rev telescope) (params ++ motives ++ args) [] = Some τ ->
  nth_error motives ind.(inductive_ind) = Some motive ->
  subst0 τ result = mkApps motive (app_spine focused (Sort.super s) (tSort s) args).
Proof.
  intros param_ctx telescope result focused motive_length param_at application_at selected.
  pose (motive_ctx := PElimEmptySignature.motive_context ind mib u s).
  pose (raw := PElimEmptySignature.argument_context ind mib idecl u).
  pose (arg_ctx := lift_context #|mib.(ind_bodies)| 0 raw).
  destruct (empty_eliminator_spine_layout ind mib idecl u s params motives σ
    motive_length param_at) as [split_telescope [motive_at _]].
  rw split_telescope in application_at.
  have params_count : #|params| = context_assumptions (List.rev param_ctx)
    by exact (spine_substitution_lengths _ _ _ _ param_at).1.
  destruct (spine_substitution_split _ _ _ _ _ _ params_count application_at)
    as [params_sub [params_sub_at tail_at]].
  rw param_at in params_sub_at. injection params_sub_at as <-.
  have motives_count : #|motives| = context_assumptions (List.rev motive_ctx)
    by exact (spine_substitution_lengths _ _ _ _ motive_at).1.
  destruct (spine_substitution_split _ _ _ _ _ _ motives_count tail_at)
    as [motives_sub [motives_sub_at args_sub_at]].
  rw motive_at in motives_sub_at. injection motives_sub_at as <-.
  destruct (spine_substitution_suffix _ _ _ _ args_sub_at) as [args_sub [combined_eq args_length]].
  rw List.length_rev lift_context_length in args_length.
  unfold focused, motive_arguments. rw -(parameter_walk_expand_lets _ _ _ _ param_at).
  eapply instantiate_result_type; try eassumption.
  now rewrite <- combined_eq.
Qed.

(** Walk over the exact generated signature with the emitted arguments. *)
Lemma empty_eliminator_arguments_typed
    (typing : context -> term -> term -> Type)
    Γ ind mib idecl u s params motives args σ :
  let param_ctx := subst_instance u mib.(ind_params) in
  let telescope := PElimEmptySignature.eliminator_context ind mib idecl u s in
  let focused := motive_arguments ind mib idecl u params in
  spine_substitution (List.rev param_ctx) params [] = Some σ ->
  ctx_inst typing Γ params (List.rev param_ctx) ->
  All2i (fun i component supplied =>
    typing Γ supplied (it_mkProd_or_LetIn
      (motive_arguments (mkInd ind.(inductive_mind) i) mib component u params)
      (Sort.super s) (tSort s))) 0 mib.(ind_bodies) motives ->
  ctx_inst typing Γ args (List.rev focused) ->
  ctx_inst typing Γ (params ++ motives ++ args) (List.rev telescope).
Proof.
  intros param_ctx telescope focused param_sub typed_params typed_motives typed_args.
  pose (motive_ctx := PElimEmptySignature.motive_context ind mib u s).
  pose (arg_ctx := lift_context #|mib.(ind_bodies)| 0
    (PElimEmptySignature.argument_context ind mib idecl u)).
  have motive_length : #|motives| = #|mib.(ind_bodies)|
    by symmetry; exact (All2i_length _ _ _ _ typed_motives).
  destruct (empty_eliminator_spine_layout ind mib idecl u s params motives σ
    motive_length param_sub) as [split_telescope [motive_sub focused_tel]].
  have motives_walk : ctx_inst typing Γ motives (subst_telescope σ 0 (List.rev motive_ctx)).
  { apply ctx_inst_empty_motives.
    eapply All2i_impl; [exact typed_motives|].
    intros i component supplied typed_motive. cbn zeta.
    rw (parameter_walk_expand_lets _ _ _ _ param_sub). exact typed_motive. }
  rw -focused_tel in typed_args. rw split_telescope.
  pose proof (ctx_inst_concat typing Γ (List.rev motive_ctx) (List.rev arg_ctx)
    motives args σ _ motives_walk motive_sub typed_args) as after_params.
  pose proof (ctx_inst_concat typing Γ (List.rev param_ctx)
    (List.rev motive_ctx ++ List.rev arg_ctx) params (motives ++ args) [] σ) as combine.
  rw !subst_telescope_empty in combine. exact (combine typed_params param_sub after_params).
Qed.

Section EmptySaturation.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses Σ).
Local Abbreviation sorted_context := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).

Context (sort_let_subst : forall Γ na sd b A T s,
  typed (Γ ,, vdef na sd b A) T (tSort s) -> typed Γ (subst0 [b] T) (tSort s)).
Context (sort_assumption_subst : forall Γ na sd A B s a,
  typed (Γ ,, vass na sd A) B (tSort s) -> typed Γ a A ->
  typed Γ (subst0 [a] B) (tSort s)).

(** Type the emitted application at the focused motive applied with the
    declarations from the eliminator signature. *)
Lemma saturate_empty_eliminator Γ ind mib idecl u s params motives args σ motive :
  let param_ctx := subst_instance u mib.(ind_params) in
  let telescope := PElimEmptySignature.eliminator_context ind mib idecl u s in
  let result := PElimEmptySignature.result_type ind mib idecl u s in
  let focused := motive_arguments ind mib idecl u params in
  wf_sort Σ s ->
  sorted_context telescope ->
  typed Γ (tElim ind u s) (it_mkProd_or_LetIn telescope s result) ->
  typed Γ (it_mkProd_or_LetIn telescope s result) (tSort (it_sort_of_prod telescope s)) ->
  ctx_inst typed Γ params (List.rev param_ctx) ->
  spine_substitution (List.rev param_ctx) params [] = Some σ ->
  All2i (fun i component supplied =>
    typed Γ supplied (it_mkProd_or_LetIn
      (motive_arguments (mkInd ind.(inductive_mind) i) mib component u params)
      (Sort.super s) (tSort s))) 0 mib.(ind_bodies) motives ->
  ctx_inst typed Γ args (List.rev focused) ->
  nth_error motives ind.(inductive_ind) = Some motive ->
  typed Γ (mkApps (tElim ind u s) (app_spine telescope s result (params ++ motives ++ args)))
    (mkApps motive (app_spine focused (Sort.super s) (tSort s) args)).
Proof.
  intros param_ctx telescope result focused wf_result sorts head signature typed_params
    param_sub typed_motives typed_args selected.
  pose proof (empty_eliminator_arguments_typed typed Γ ind mib idecl u s params motives args σ
    param_sub typed_params typed_motives typed_args) as walk.
  destruct (type_app_spine _ sort_let_subst sort_assumption_subst Γ telescope
    (params ++ motives ++ args) (tElim ind u s) s result sorts wf_result walk head signature)
    as [combined [combined_at [applied _]]].
  have motive_length : #|motives| = #|mib.(ind_bodies)|
    by symmetry; exact (All2i_length _ _ _ _ typed_motives).
  rw (empty_eliminator_result_instantiated ind mib idecl u s params motives args σ combined
    motive motive_length param_sub combined_at selected) in applied.
  exact applied.
Qed.

(** The original predicate uses source binder names. Cast the fully applied
    eliminator to the same annotated motive application. *)
Lemma empty_eliminator_application_typed Γ ind mib idecl u s params motives args σ motive named :
  let param_ctx := subst_instance u mib.(ind_params) in
  let telescope := PElimEmptySignature.eliminator_context ind mib idecl u s in
  let result := PElimEmptySignature.result_type ind mib idecl u s in
  let focused := motive_arguments ind mib idecl u params in
  wf_sort Σ s ->
  sorted_context telescope ->
  typed Γ (tElim ind u s) (it_mkProd_or_LetIn telescope s result) ->
  typed Γ (it_mkProd_or_LetIn telescope s result) (tSort (it_sort_of_prod telescope s)) ->
  ctx_inst typed Γ params (List.rev param_ctx) ->
  spine_substitution (List.rev param_ctx) params [] = Some σ ->
  All2i (fun i component supplied =>
    typed Γ supplied (it_mkProd_or_LetIn
      (motive_arguments (mkInd ind.(inductive_mind) i) mib component u params)
      (Sort.super s) (tSort s))) 0 mib.(ind_bodies) motives ->
  ctx_inst typed Γ args (List.rev focused) ->
  nth_error motives ind.(inductive_ind) = Some motive ->
  All2 same_decl_up_to_name focused named ->
  sorted_context focused ->
  typed Γ motive (it_mkProd_or_LetIn focused (Sort.super s) (tSort s)) ->
  typed Γ (it_mkProd_or_LetIn focused (Sort.super s) (tSort s))
    (tSort (it_sort_of_prod focused (Sort.super s))) ->
  typed Γ (mkApps motive (app_spine named (Sort.super s) (tSort s) args)) (tSort s) ->
  typed Γ (mkApps (tElim ind u s) (app_spine telescope s result (params ++ motives ++ args)))
    (mkApps motive (app_spine named (Sort.super s) (tSort s) args)).
Proof.
  intros param_ctx telescope result focused wf_result sorts head signature typed_params
    param_sub typed_motives typed_args selected names focused_sorts motive_typed motive_sorted result_sorted.
  pose proof (saturate_empty_eliminator Γ ind mib idecl u s params motives args σ motive
    wf_result sorts head signature typed_params param_sub typed_motives typed_args selected) as applied.
  fold telescope result focused in applied.
  destruct (cumul_annotated_spine_names _ _ sort_assumption_subst (fun Γ na sd A B s b => sort_let_subst Γ na sd b A B s)
    Γ focused named (Sort.super s) (tSort s) args motive names focused_sorts
    (wf_sort_super s wf_result) typed_args motive_typed motive_sorted)
    as [values [values_at same_result]].
  eapply type_Conv; [exact applied|exact result_sorted|exact same_result].
Qed.
End EmptySaturation.

Section SpecializedMotiveComparison.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed := (typing empty_positivity_induction_hypotheses Σ).
Local Abbreviation compared := (convSpec0 empty_positivity_induction_hypotheses (typing empty_positivity_induction_hypotheses) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation related := (telescope_comparison empty_positivity_induction_hypotheses Σ).
Context (insert : forall Γ t T, typed Γ t T -> typing_insert_pred empty_positivity_induction_hypotheses (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred empty_positivity_induction_hypotheses (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T -> typing_subst_pred empty_positivity_induction_hypotheses Σ Γ t T).
Context (compare_substitute : forall Γ t u T, compared Γ t u T ->
  comparison_subst_pred empty_positivity_induction_hypotheses Σ Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** Compare the generated motive argument contexts after supplying the
    possibly different universe instances and parameter arguments. The
    parameter walk evaluates local definitions before removing their binders. *)
Lemma motive_arguments_compare Γ ind mib idecl u u' params params' σ σ' :
  let parameter_context := subst_instance u mib.(ind_params) in
  let parameter_context' := subst_instance u' mib.(ind_params) in
  let argu := PElimEmptySignature.argument_context ind mib idecl u in
  let argu' := PElimEmptySignature.argument_context ind mib idecl u' in
  related Γ (argu ++ parameter_context) (argu' ++ parameter_context') ->
  local (argu ++ parameter_context ++ Γ) ->
  local (argu' ++ parameter_context' ++ Γ) ->
  ctx_inst typed Γ params (List.rev parameter_context) ->
  ctx_inst typed Γ params' (List.rev parameter_context') ->
  conv_ctx_inst (fun Δ => compared Δ) Γ params params' (List.rev parameter_context) ->
  spine_substitution (List.rev parameter_context) params [] = Some σ ->
  spine_substitution (List.rev parameter_context') params' [] = Some σ' ->
  related Γ (motive_arguments ind mib idecl u params)
    (motive_arguments ind mib idecl u' params').
Proof.
  intros parameter_context parameter_context' argu argu' full_contexts local_left local_right
    walked_left walked_right paired instantiated_left instantiated_right.
  assert (parameter_length : #|List.rev parameter_context| = #|List.rev parameter_context'|).
  { unfold parameter_context, parameter_context'.
    now rw !List.length_rev !subst_instance_length. }
  pose proof (telescope_comparison_specialize_prefix empty_positivity_induction_hypotheses Σ insert compare_insert substitute
    compare_substitute no_constructor Γ (List.rev parameter_context) (List.rev parameter_context')
    argu argu' params params' σ σ' parameter_length) as specialize_prefix.
  rw !List.rev_involutive in specialize_prefix.
  pose proof (specialize_prefix full_contexts local_left local_right walked_left walked_right paired
    instantiated_left instantiated_right) as specialized.
  rw (parameter_walk_expand_lets _ _ _ _ instantiated_left)
    (parameter_walk_expand_lets _ _ _ _ instantiated_right) in specialized.
  exact specialized.
Qed.
End SpecializedMotiveComparison.

Section ComparedFocusedArguments.
Import PElimCumulativitySpec PElimEnvTyping PElimLookup.

(** Continue a compared argument prefix along the substitution computed from
    the left values. *)
Local Lemma conv_ctx_inst_concat (compared : context -> term -> term -> term -> Type)
    Γ outer inner args args' rest rest' acc σ :
  conv_ctx_inst compared Γ args args' (subst_telescope acc 0 outer) ->
  spine_substitution outer args acc = Some σ ->
  conv_ctx_inst compared Γ rest rest' (subst_telescope σ 0 inner) ->
  conv_ctx_inst compared Γ (args ++ rest) (args' ++ rest')
    (subst_telescope acc 0 (outer ++ inner)).
Proof.
  induction outer as [|[na [body|] A sd] outer ih] in args, args', acc, σ |- *.
  - cbn [List.app spine_substitution].
    change (subst_telescope acc 0 []) with (@nil context_decl).
    intros supplied. depelim supplied. intros [= <-] tail. exact tail.
  - rw (subst_telescope_cons acc 0). cbn [subst_decl map_decl decl_body].
    intros supplied. depelim supplied. cbn [spine_substitution decl_body app].
    intros made tail. rw subst_telescope_cons.
    eapply conv_ctx_inst_def.
    rw -(subst_app_telescope [subst0 acc body] acc 0) in supplied.
    pose proof (ih _ _ _ _ supplied made tail) as combined.
    now rw subst_app_telescope in combined.
  - rw (subst_telescope_cons acc 0). cbn [subst_decl map_decl decl_body].
    intros supplied. depelim supplied. cbn [spine_substitution decl_body app].
    intros made tail. rw subst_telescope_cons.
    eapply conv_ctx_inst_ass; [eassumption|].
    match type of made with
    | spine_substitution _ _ (?arg :: _) = _ =>
        rw -(subst_app_telescope [arg] acc 0) in supplied
    end.
    pose proof (ih _ _ _ _ supplied made tail) as combined.
    now rw subst_app_telescope in combined.
Qed.

(** Compare all supplied motives at their parameter-specialized signature
    domains. Earlier motives do not occur in these domains. *)
Local Lemma conv_ctx_inst_empty_motives (compared : context -> term -> term -> term -> Type)
    Γ ind mib u s σ motives motives' :
  #|motives| = #|mib.(ind_bodies)| ->
  All2i (fun i motive motive' =>
    forall component, nth_error mib.(ind_bodies) i = Some component ->
    let raw := PElimEmptySignature.argument_context
      (mkInd ind.(inductive_mind) i) mib component u in
    compared Γ motive motive'
      (it_mkProd_or_LetIn (subst_context σ 0 raw) (Sort.super s) (tSort s)))
    0 motives motives' ->
  conv_ctx_inst compared Γ motives motives'
    (subst_telescope σ 0 (List.rev (PElimEmptySignature.motive_context ind mib u s))).
Proof.
  unfold PElimEmptySignature.motive_context. rw List.rev_involutive.
  set (raw := fun i component => PElimEmptySignature.argument_context
      (mkInd ind.(inductive_mind) i) mib component u).
  set (decl := fun i component =>
    let Δ := lift_context i 0 (raw i component) in
    vass (mkBindAnn (nNamed "P") Relevant) (it_sort_of_prod Δ (Sort.super s))
      (it_mkProd_or_LetIn Δ (Sort.super s) (tSort s))).
  assert (walk : forall i components values values' prefix,
    #|values| = #|components| ->
    #|values'| = #|components| ->
    #|prefix| = i ->
    (forall j component value value',
      nth_error components j = Some component ->
      nth_error values j = Some value -> nth_error values' j = Some value' ->
      compared Γ value value'
        (it_mkProd_or_LetIn (subst_context σ 0 (raw (i + j) component))
          (Sort.super s) (tSort s))) ->
    conv_ctx_inst compared Γ values values'
      (subst_telescope (prefix ++ σ) 0 (mapi_rec decl components i))).
  { intros i components.
    induction components as [|component components ih] in i |- *;
      intros [|value values] [|value' values'] prefix left_count right_count count compare;
      try discriminate.
    - constructor.
    - cbn [mapi_rec]. rw subst_telescope_cons.
      eapply conv_ctx_inst_ass.
      + unfold subst_decl, map_decl, decl. cbn [decl_type].
        rw subst_it_mkProd_or_LetIn -count subst_context_lift_consume count.
        rw -(Nat.add_0_r i).
        exact (compare 0 component value value' eq_refl eq_refl eq_refl).
      + pose proof (ih (S i) values values' (value :: prefix)
          ltac:(now injection left_count) ltac:(now injection right_count) (f_equal S count)) as tail.
        specialize (tail ltac:(intros j component' left right at_component at_left at_right;
          replace (S i + j) with (i + S j) by lia;
          exact (compare (S j) component' left right at_component at_left at_right))).
        change (conv_ctx_inst compared Γ values values'
          (subst_telescope ([value] ++ (prefix ++ σ)) 0
            (mapi_rec decl components (S i)))) in tail.
        now rw subst_app_telescope in tail. }
  intros count comparisons. apply (walk 0 _ _ _ [] count); [|reflexivity|].
  - now rewrite <- count, (All2i_length _ _ _ _ comparisons).
  - intros j component left right at_component at_left at_right.
    exact (All2i_nth_error comparisons at_left at_right component at_component).
Qed.

(** Compare the full application along the left generated signature. Its three
    parts follow the parameter, motive and focused argument walks. *)
Lemma empty_eliminator_paired_arguments
    (compared : context -> term -> term -> term -> Type)
    Γ ind mib idecl u s params params' motives motives' args args' σ :
  let param_ctx := subst_instance u mib.(ind_params) in
  let telescope := PElimEmptySignature.eliminator_context ind mib idecl u s in
  let focused := motive_arguments ind mib idecl u params in
  #|motives| = #|mib.(ind_bodies)| ->
  spine_substitution (List.rev param_ctx) params [] = Some σ ->
  conv_ctx_inst compared Γ params params' (List.rev param_ctx) ->
  All2i (fun i motive motive' =>
    forall component, nth_error mib.(ind_bodies) i = Some component ->
    compared Γ motive motive' (it_mkProd_or_LetIn
      (motive_arguments (mkInd ind.(inductive_mind) i) mib component u params)
      (Sort.super s) (tSort s))) 0 motives motives' ->
  conv_ctx_inst compared Γ args args' (List.rev focused) ->
  conv_ctx_inst compared Γ (params ++ motives ++ args) (params' ++ motives' ++ args')
    (List.rev telescope).
Proof.
  intros param_ctx telescope focused motive_length param_at params_walk motives_compared args_walk.
  pose (motive_ctx := PElimEmptySignature.motive_context ind mib u s).
  pose (raw := PElimEmptySignature.argument_context ind mib idecl u).
  pose (arg_ctx := lift_context #|mib.(ind_bodies)| 0 raw).
  destruct (empty_eliminator_spine_layout ind mib idecl u s params motives σ
    motive_length param_at) as [split_telescope [motive_at focused_tel]].
  have motives_walk :
    conv_ctx_inst compared Γ motives motives' (subst_telescope σ 0 (List.rev motive_ctx)).
  { apply conv_ctx_inst_empty_motives; [exact motive_length|].
    eapply All2i_impl; [exact motives_compared|].
    intros i motive motive' compared_at component at_component.
    cbn zeta. rw (parameter_walk_expand_lets _ _ _ _ param_at).
    exact (compared_at component at_component). }
  rw -focused_tel in args_walk. rw split_telescope.
  pose proof (conv_ctx_inst_concat compared Γ (List.rev motive_ctx) (List.rev arg_ctx)
    motives motives' args args' σ _ motives_walk motive_at args_walk) as after_params.
  pose proof (conv_ctx_inst_concat compared Γ (List.rev param_ctx)
    (List.rev motive_ctx ++ List.rev arg_ctx) params params'
    (motives ++ args) (motives' ++ args') [] σ) as combine.
  rw !subst_telescope_empty in combine. exact (combine params_walk param_at after_params).
Qed.

(** Split a compared application at a complete binder prefix. Both argument
    lists allocate the same number of their entries to that prefix. *)
Local Lemma conv_ctx_inst_split_at (compared : context -> term -> term -> term -> Type)
    Γ outer inner args args' rest rest' acc σ :
  #|args| = #|args'| ->
  spine_substitution outer args acc = Some σ ->
  conv_ctx_inst compared Γ (args ++ rest) (args' ++ rest')
    (subst_telescope acc 0 (outer ++ inner)) ->
  conv_ctx_inst compared Γ args args' (subst_telescope acc 0 outer) ×
  conv_ctx_inst compared Γ rest rest' (subst_telescope σ 0 inner).
Proof.
  induction outer as [|[na [body|] A sd] outer ih] in args, args', acc, σ |- *.
  - destruct args; [|discriminate].
    destruct args'; [|discriminate]. cbn [spine_substitution app].
    intros _ [= <-] supplied. split; [constructor|exact supplied].
  - cbn [spine_substitution decl_body app]. rw !subst_telescope_cons.
    intros same made supplied. depelim supplied.
    rw -(subst_app_telescope [subst0 acc body] acc 0) in supplied.
    destruct (ih _ _ _ _ same made supplied) as [prefix tail].
    split; [|exact tail]. eapply conv_ctx_inst_def.
    change (conv_ctx_inst compared Γ args args'
      (subst_telescope ([subst0 acc body] ++ acc) 0 outer)) in prefix.
    now rw subst_app_telescope in prefix.
  - destruct args as [|arg args]; [intros _ impossible; discriminate|].
    destruct args' as [|arg' args']; [discriminate|].
    cbn [spine_substitution decl_body app]. rw !subst_telescope_cons.
    intros [= same] made supplied. depelim supplied.
    rw -(subst_app_telescope [arg] acc 0) in supplied.
    destruct (ih _ _ _ _ same made supplied) as [prefix tail].
    split; [|exact tail]. eapply conv_ctx_inst_ass; [eassumption|].
    change (conv_ctx_inst compared Γ args args'
      (subst_telescope ([arg] ++ acc) 0 outer)) in prefix.
    now rw subst_app_telescope in prefix.
Qed.

Section FocusedArguments.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation conv Γ := (convSpec0 empty_positivity_induction_hypotheses
  (PElimTyping.typing empty_positivity_induction_hypotheses) Σ Γ).

(** Compare the parameter arguments and the focused index/scrutinee suffix
    along the left case's instantiated telescope. *)
Lemma focused_motive_arguments_comparison Γ ind mib idecl u
    params params' indices indices' scrutinee scrutinee' :
  let parameter_context := subst_instance u mib.(ind_params) in
  #|params| = context_assumptions parameter_context ->
  #|params| = #|params'| ->
  #|indices| = context_assumptions (subst_instance u idecl.(ind_indices)) ->
  conv_ctx_inst (fun Γ => conv Γ) Γ (params ++ indices) (params' ++ indices')
    (List.rev (ind_telescope mib idecl u)) ->
  conv Γ scrutinee scrutinee' (tInd ind u (params ++ indices)) ->
  conv_ctx_inst (fun Γ => conv Γ) Γ params params' (List.rev parameter_context) ×
  conv_ctx_inst (fun Γ => conv Γ) Γ (indices ++ [scrutinee]) (indices' ++ [scrutinee'])
    (List.rev (motive_arguments ind mib idecl u params)).
Proof.
  intros parameter_context npars same_params nindices full scrutinees.
  pose (tel := List.rev (ind_telescope mib idecl u)).
  pose (scrutinee_decl := vass (mkBindAnn (nNamed "x") idecl.(ind_relevance))
    (subst_instance_sort u idecl.(ind_sort))
    (tInd ind u (to_extended_list (List.rev tel)))).
  pose (raw := PElimEmptySignature.argument_context ind mib idecl u).
  assert (ind_telescope_eq :
    ind_telescope mib idecl u = subst_instance u idecl.(ind_indices) ++ parameter_context).
  { unfold ind_telescope, parameter_context, app_context,
      subst_instance, subst_instance_context, map_context_su.
    now rw map_app. }
  assert (full_count : #|params ++ indices| = context_assumptions tel).
  { unfold tel. rw context_assumptions_rev ind_telescope_eq context_assumptions_app
      length_app npars nindices. lia. }
  destruct (spine_substitution_succeeds tel (params ++ indices) [] full_count) as [values full_at].
  pose proof (spine_substitution_arguments _ _ _ _ full_at) as supplied.
  assert (structural_walk : conv_ctx_inst (fun Γ => conv Γ) Γ [scrutinee] [scrutinee']
    (subst_telescope values 0 [scrutinee_decl])).
  { rw subst_telescope_cons. apply conv_ctx_inst_ass; [|constructor].
    unfold scrutinee_decl. cbn [vass decl_type subst_decl map_decl subst].
    now rw supplied. }
  pose proof (conv_ctx_inst_concat (fun Γ => conv Γ) Γ tel [scrutinee_decl]
    (params ++ indices) (params' ++ indices') [scrutinee] [scrutinee'] [] values) as extend.
  rw !subst_telescope_empty in extend.
  pose proof (extend full full_at structural_walk) as combined.
  assert (telescope_eq : tel ++ [scrutinee_decl] = List.rev parameter_context ++ List.rev raw).
  { unfold tel, scrutinee_decl, raw, PElimEmptySignature.argument_context, app_context.
    rw List.rev_involutive ind_telescope_eq !List.rev_app_distr. now rw app_assoc. }
  rw telescope_eq -!app_assoc in combined.
  destruct (spine_substitution_succeeds (List.rev parameter_context) params [] ltac:(now rw context_assumptions_rev))
    as [param_values param_at].
  pose proof (conv_ctx_inst_split_at (fun Γ => conv Γ) Γ (List.rev parameter_context) (List.rev raw)
    params params' (indices ++ [scrutinee]) (indices' ++ [scrutinee']) [] param_values same_params param_at) as split_walk.
  rw !subst_telescope_empty in split_walk.
  destruct (split_walk combined) as [parameter_walk index_walk].
  split; [exact parameter_walk|].
  assert (focused_at : subst_context param_values 0 raw = motive_arguments ind mib idecl u params)
    by exact (parameter_walk_expand_lets _ _ _ _ param_at).
  pose proof (f_equal (@List.rev context_decl) focused_at) as focused_rev.
  pose proof (rev_subst_telescope param_values 0 (List.rev raw)) as reverse_substitution.
  rw List.rev_involutive in reverse_substitution.
  rw -reverse_substitution List.rev_involutive in focused_rev.
  now rw focused_rev in index_walk.
Qed.
End FocusedArguments.

Section TranslateCaseArgumentComparison.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : global_env_ext).
Context (formed : PElimTyping.wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses ΣE.1).
Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation trans_context := (translate_context translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation comparison_witness := (translated_comparison empty_positivity_induction_hypotheses translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation compared Γ := (convSpec0 empty_positivity_induction_hypotheses
  (PElimTyping.typing empty_positivity_induction_hypotheses) ΣE Γ).

(** Recover the compared target walk at the translated parameter and index lists
    already supplied by the unary case typing proofs. *)
Lemma empty_positivity_translate_case_argument_comparison Γ ΓE mib idecl mibE ideclE u
    params params' indices indices' paramsE paramsE' indicesE indicesE' :
  trans_context Γ = Some ΓE ->
  trans_context (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl u)) =
    Some (List.rev (ind_telescope mibE ideclE u)) ->
  PCUICCumulativitySpec.conv_ctx_inst
    (fun Δ x y A => PCUICCumulativitySpec.convSpec0 PCUICTyping.typing Σ Δ x y A ×
      comparison_witness Δ x y A) Γ (params ++ indices) (params' ++ indices')
    (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl u)) ->
  All2 (fun t tE => trans t = Some tE) params paramsE ->
  All2 (fun t tE => trans t = Some tE) params' paramsE' ->
  All2 (fun t tE => trans t = Some tE) indices indicesE ->
  All2 (fun t tE => trans t = Some tE) indices' indicesE' ->
  conv_ctx_inst (fun Γ => compared Γ) ΓE (paramsE ++ indicesE) (paramsE' ++ indicesE')
    (List.rev (ind_telescope mibE ideclE u)).
Proof.
  intros context_at telescope_at source params_at params'_at indices_at indices'_at.
  assert (subst_at : forall value valueE Δ ΔE,
    trans value = Some valueE -> trans_context Δ = Some ΔE ->
    trans_context (PCUICAst.PCUICEnvironment.subst_telescope [value] 0 Δ) =
      Some (subst_telescope [valueE] 0 ΔE)).
  { intros value valueE Δ ΔE at_value at_context.
    unfold translate_context. apply translate_subst_telescope; [|exact at_context].
    intros term cutoff. apply translate_reject_term_subst; [exact formed|].
    now constructor; [exact at_value|constructor]. }
  destruct (translate_cumul_ctx_inst translate_case reject_recursive_block reject_recursive_block ΣE
    _ (fun Γ => compared Γ) Γ ΓE
    (fun x y T witness =>
      translated_comparison_at_context empty_positivity_induction_hypotheses translate_case reject_recursive_block reject_recursive_block
        ΣE Γ ΓE x y T context_at witness.2) subst_at _ _ _ _ source telescope_at)
    as [argsE [argsE' [args_at [args'_at checked]]]].
  pose proof (All2_map_option_out _ _ _ (@All2_app _ _ _ _ _ _ _ params_at indices_at)) as known.
  pose proof (All2_map_option_out _ _ _ (@All2_app _ _ _ _ _ _ _ params'_at indices'_at)) as known'.
  rw known in args_at. injection args_at as <-.
  rw known' in args'_at. injection args'_at as <-.
  exact checked.
Qed.
End TranslateCaseArgumentComparison.
End ComparedFocusedArguments.


Section EmptyLayoutWeakening.
Import PElimEnvironment PElimLookup.
Context {P} (Σ : global_env)
  (formed : PElimGlobalMaps.on_global_env
    (pc := pelim_empty_positivity_criterion) P Σ).

Lemma empty_eliminator_type_extends base univs mib ind idecl u s ty :
  strictly_extends_decls base Σ ->
  declared_inductive base ind mib idecl ->
  generate_eliminator_type empty_positivity_induction_hypotheses (base, univs) mib ind u s = Some ty ->
  generate_eliminator_type empty_positivity_induction_hypotheses (Σ, univs) mib ind u s = Some ty.
Proof.
  intros [_ [prefix declarations] _] [declared selected] generated.
  assert (present : declared_minductive Σ ind.(inductive_mind) mib).
  { unfold declared_minductive in *. now rewrite declarations; apply in_or_app; right. }
  destruct (native_empty_eliminator_type_inv Σ formed (base, univs) mib ind idecl u s ty
    (conj present selected) generated) as [finite ->].
  apply native_empty_eliminator_type; try assumption.
  now eapply empty_positivity_declared_components_empty.
Qed.

Lemma empty_eliminator_reduct_extends base univs ind k mib idecl ctor u s args rhs :
  strictly_extends_decls base Σ ->
  declared_constructor base (ind, k) mib idecl ctor ->
  generate_eliminator_reduct empty_positivity_induction_hypotheses (base, univs) ind u s args = Some rhs ->
  generate_eliminator_reduct empty_positivity_induction_hypotheses (Σ, univs) ind u s args = Some rhs.
Proof.
  intros [_ [prefix declarations] _] [[declared selected] constructor] _.
  exfalso. eapply (empty_positivity_no_declared_constructor Σ formed ind k mib idecl ctor).
  split; [split|exact constructor]; [|exact selected].
  unfold declared_minductive in *. now rewrite declarations; apply in_or_app; right.
Qed.
End EmptyLayoutWeakening.
