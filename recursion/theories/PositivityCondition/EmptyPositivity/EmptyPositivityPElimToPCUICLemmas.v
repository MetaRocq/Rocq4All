(* Distributed under the terms of the MIT license. *)
(** The empty-eliminator translation uses no recursive term. Its typing proof
    is parameterized by a correct target guard to reuse PCUIC metatheory. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PElim Require Import PElimTyping.
From MetaRocq.PCUIC Require Import PCUICGuard.
From MetaRocq.PCUIC Require PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICClosed PCUICClosedTyp PCUICCases.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import
  EmptyPositivity EmptyPositivityEliminators EmptyPositivityEliminatorLemmas
  EmptyPositivityPElimToPCUIC.
From MetaRocq.PElim Require Import PElimEliminators.
From MetaRocq.PElim Require PElimEmptySignatureLemmas PElimAnnotatedSpine.
From MetaRocq.Recursion.Translation Require Import PElimToPCUIC.

From MetaRocq.Utils Require Import monad_utils.
Import MRMonadNotation.
Local Open Scope monad_scope.

Module EmptyEliminatorLemmas.

(** A completed singleton empty block supports the selected elimination. *)
Lemma target_expansion_succeeds Σ mib ind idecl u s :
  PCUICAst.PCUICLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
  (match mib.(PCUICAst.PCUICEnvironment.ind_finite) with CoFinite => false | _ => true end) = true ->
  empty_positivity_checker Σ ind.(inductive_mind) mib = true ->
  is_allowed_ind_elimination idecl.(PCUICAst.PCUICEnvironment.ind_kelim) s = true ->
  ∑ body, translate_empty_eliminator Σ ind u s = Some body.
Proof.
  intros selected finite empty allowed. unfold translate_empty_eliminator.
  rewrite selected. cbn [bind option_monad].
  rewrite finite empty allowed. eexists. reflexivity.
Qed.

(** Expansion inspects only the selected declaration; unrelated environment
    data and the universe extension do not affect the resulting syntax. *)
Lemma target_expansion_lookup Σ Σ' ind u s :
  PCUICAst.PCUICLookup.lookup_inductive Σ.1 ind =
    PCUICAst.PCUICLookup.lookup_inductive Σ'.1 ind ->
  translate_empty_eliminator Σ ind u s = translate_empty_eliminator Σ' ind u s.
Proof. intro lookup. unfold translate_empty_eliminator. now rw lookup. Qed.

(** Fresh extensions preserve successful inductive lookup, independently of
    typing or any target guard. *)
Lemma target_inductive_lookup_extends Σ Σ' ind mib idecl :
  NoDup (map fst Σ'.(PCUICAst.PCUICEnvironment.declarations)) ->
  PCUICAst.PCUICEnvironment.extends Σ Σ' ->
  PCUICAst.PCUICLookup.lookup_inductive Σ ind = Some (mib, idecl) ->
  PCUICAst.PCUICLookup.lookup_inductive Σ' ind = Some (mib, idecl).
Proof.
  intros fresh extension.
  unfold PCUICAst.PCUICLookup.lookup_inductive,
    PCUICAst.PCUICLookup.lookup_inductive_gen,
    PCUICAst.PCUICLookup.lookup_minductive_gen.
  destruct (PCUICAst.PCUICEnvironment.lookup_env Σ ind.(inductive_mind))
    as [[constant|block]|] eqn:found; try discriminate.
  intros selected.
  rw (PCUICAst.PCUICEnvironment.lookup_env_extends_NoDup
    _ _ _ _ fresh found extension).
  exact selected.
Qed.

(** Successful head expansion remains the same under a fresh extension. *)
Lemma target_expansion_extends Σ Σ' ind u s mib idecl :
  NoDup (map fst Σ'.1.(PCUICAst.PCUICEnvironment.declarations)) ->
  PCUICAst.PCUICEnvironment.extends Σ.1 Σ'.1 ->
  PCUICAst.PCUICLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
  translate_empty_eliminator Σ ind u s = translate_empty_eliminator Σ' ind u s.
Proof.
  intros fresh extension found. apply target_expansion_lookup.
  rw found. symmetry.
  now eapply target_inductive_lookup_extends.
Qed.

(** Look up the declaration in the prefix where it was formed. Its constructor
    rejection certificate is independent of weakening to the current environment. *)
Lemma declared_component_empty {cf : checker_flags} Σ kn mib i idecl :
  PElimTyping.wf pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses Σ ->
  PElimAst.PElimEnvironment.lookup_env Σ kn = Some (PElimAst.PElimEnvironment.InductiveDecl mib) ->
  nth_error mib.(PElimAst.PElimEnvironment.ind_bodies) i = Some idecl ->
  idecl.(PElimAst.PElimEnvironment.ind_ctors) = [].
Proof.
  intros formed found selected.
  destruct (PElimGlobalMaps.lookup_on_global_env formed found)
    as [prefix [prefix_formed [extends checked]]].
  cbn in checked.
  exact (formed_component_empty _ _ _ _ _ _ checked selected).
Qed.

End EmptyEliminatorLemmas.


Module EmptyCaseTyping.
Import PCUICAst PCUICEnvironment PCUICTyping.

Section Typing.
Context {cf : checker_flags} {pc : PositivityCriterion} {gc : GuardChecker}.

(** Once a component has no constructors, the branch certificate is empty.
    In particular, no guard property is used to construct this certificate. *)
Lemma empty_branches Σ Γ ci p ps mib idecl motive :
  idecl.(ind_ctors) = [] ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ ci p ps mib idecl motive [].
Proof.
  intro constructors. constructor.
  - unfold wf_branches. rw constructors. constructor.
  - rw constructors. constructor.
Qed.

(** The only typing obligations of an empty case are its predicate, scrutinee,
    result sorting, and the ordinary case side conditions. *)
Lemma empty_case (Σ : global_env_ext) Γ ci p scrutinee indices ps mib idecl :
  let predctx := case_predicate_context ci.(ci_ind) mib idecl p in
  declared_inductive Σ.1 ci.(ci_ind) mib idecl ->
  idecl.(ind_ctors) = [] ->
  typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  typing Σ Γ scrutinee (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ ci p ps mib idecl indices predctx ->
  typing Σ Γ (case_type predctx p indices scrutinee) (tSort ps) ->
  typing Σ Γ (tCase ci p scrutinee []) (case_type predctx p indices scrutinee).
Proof.
  intros predctx declared constructors predicate_typed scrutinee_typed
    side_conditions result_sorted.
  eapply type_Case; try eassumption.
  now apply empty_branches.
Qed.

(** A local definition can be closed at its displayed let type. The symmetric
    zeta rule supplies the conversion directly; no substitution theorem or
    property of the guard is required. *)
Lemma let_at_displayed_type Σ Γ na sd value domain body result s :
  lift_typing typing Σ Γ
    (Judge (Some value) domain (Some sd) (Some na.(binder_relevance))) ->
  wf_sort Σ s ->
  typing Σ (Γ ,, vdef na sd value domain) result (tSort s) ->
  typing Σ (Γ ,, vdef na sd value domain) body result ->
  typing Σ Γ (tLetIn na sd value domain body result)
    (tLetIn na sd value domain result (tSort s)).
Proof.
  intros declaration sorted result_typed body_typed.
  assert (sort_typed : typing Σ (Γ ,, vdef na sd value domain)
    (tSort s) (tSort (Sort.super s))).
  { apply type_Sort; [exact (typing_wf_local result_typed)|exact sorted]. }
  eapply type_Conv with (s := s).
  - eapply type_LetIn; eassumption.
  - change (typing Σ Γ (tLetIn na sd value domain result (tSort s))
      ((tSort s){0 := value})).
    eapply type_LetIn; eassumption.
  - change (convSpec0 typing Σ Γ (result{0 := value})
      (tLetIn na sd value domain result (tSort s)) ((tSort s){0 := value})).
    apply conv_Sym. eapply conv_zeta; eassumption.
Qed.

End Typing.
End EmptyCaseTyping.


From MetaRocq.PCUIC Require Import PCUICUnivSubstitutionConv.

Module EmptySignatureClosed.
Import PCUICAst PCUICEnvironment.

Lemma motive_context_length ind mib u s :
  #|PCUICEmptySignature.motive_context ind mib u s| = #|mib.(ind_bodies)|.
Proof. unfold PCUICEmptySignature.motive_context. now len. Qed.

(** The supplied-argument count excludes parameter and index definitions. *)
Lemma eliminator_context_assumptions ind mib idecl u s :
  context_assumptions (PCUICEmptySignature.eliminator_context ind mib idecl u s) =
  context_assumptions mib.(ind_params) + #|mib.(ind_bodies)| +
    context_assumptions idecl.(ind_indices) + 1.
Proof.
  unfold PCUICEmptySignature.eliminator_context, PCUICEmptySignature.argument_context.
  rewrite !context_assumptions_app context_assumptions_lift_context.
  cbn [context_assumptions decl_body].
  rewrite !context_assumptions_subst_instance.
  assert (motives : context_assumptions (PCUICEmptySignature.motive_context ind mib u s) =
    #|mib.(ind_bodies)|).
  { unfold PCUICEmptySignature.motive_context. rewrite context_assumptions_rev.
    assert (walk : forall (f : nat -> one_inductive_body -> context_decl) bodies n,
      (forall i component, (f i component).(decl_body) = None) ->
      context_assumptions (mapi_rec f bodies n) = #|bodies|).
    { intros f bodies. induction bodies as [|component bodies ih]; intros n assumptions; cbn; auto.
      rewrite assumptions. f_equal. now apply ih. }
    apply walk. reflexivity. }
  rw motives. cbn [vass decl_body]. lia.
Qed.

Lemma argument_context_closed ind mib idecl u :
  closed_ctx (mib.(ind_params) ,,, idecl.(ind_indices)) ->
  closedn_ctx #|subst_instance u mib.(ind_params)|
    (PCUICEmptySignature.argument_context ind mib idecl u).
Proof.
  intro closed.
  assert (instantiated : closedn_ctx 0
    (subst_instance u mib.(ind_params) ,,, subst_instance u idecl.(ind_indices))).
  { rw -subst_instance_app_ctx closedn_subst_instance_context. exact closed. }
  rewrite closedn_ctx_app in instantiated.
  apply andb_true_iff in instantiated as [_ indices].
  unfold PCUICEmptySignature.argument_context.
  rewrite closedn_ctx_cons. apply andb_true_iff. split; [exact indices|].
  cbn [closed_decl test_decl decl_body decl_type].
  replace (#|subst_instance u mib.(ind_params)| + #|subst_instance u idecl.(ind_indices)|)
    with #|subst_instance u mib.(ind_params) ,,, subst_instance u idecl.(ind_indices)|
    by (unfold app_context; len; lia).
  apply closedn_to_extended_list.
Qed.

Lemma closed_motive_context ind mib u s :
  (forall component, In component mib.(ind_bodies) ->
    closed_ctx (mib.(ind_params) ,,, component.(ind_indices))) ->
  closedn_ctx #|subst_instance u mib.(ind_params)| (PCUICEmptySignature.motive_context ind mib u s).
Proof.
  intro components. unfold PCUICEmptySignature.motive_context.
  revert components. generalize (ind_bodies mib). intro bodies.
  induction bodies using rev_ind; intro components; [reflexivity|].
  rw mapi_app rev_app_distr. cbn [List.rev app].
  rewrite closedn_ctx_cons.
  apply andb_true_iff. split.
  - apply IHbodies. intros component found. apply components. apply in_or_app. now left.
  - len.
    unfold closed_decl, test_decl. cbn [vass decl_body decl_type].
    rw closedn_it_mkProd_or_LetIn. cbn [closedn andb]. rw andb_true_r.
    rewrite Nat.add_comm. apply closedn_ctx_lift.
    pose proof (argument_context_closed (mkInd ind.(inductive_mind) #|bodies|) mib x u
      (components x ltac:(apply in_or_app; right; now left))) as closed.
    now rw subst_instance_length in closed.
Qed.

Lemma eliminator_context_closed ind mib idecl u s :
  In idecl mib.(ind_bodies) ->
  (forall component, In component mib.(ind_bodies) ->
    closed_ctx (mib.(ind_params) ,,, component.(ind_indices))) ->
  closed_ctx (PCUICEmptySignature.eliminator_context ind mib idecl u s).
Proof.
  intros selected components. unfold PCUICEmptySignature.eliminator_context.
  pose proof (closed_motive_context ind mib u s components) as motives.
  pose proof (argument_context_closed ind mib idecl u (components _ selected)) as arguments.
  assert (uniform_closed : closedn_ctx 0 (subst_instance u mib.(ind_params))).
  { pose proof (components _ selected) as selected_closed.
    rewrite closedn_ctx_app in selected_closed.
    apply andb_true_iff in selected_closed as [params_closed _].
    now rewrite closedn_subst_instance_context. }
  change (closedn_ctx 0 (subst_instance u mib.(ind_params) ,,,
    PCUICEmptySignature.motive_context ind mib u s ,,,
    lift_context #|PCUICEmptySignature.motive_context ind mib u s| 0
      (PCUICEmptySignature.argument_context ind mib idecl u))).
  rewrite !closedn_ctx_app uniform_closed motives. cbn.
  unfold app_context. len. apply closedn_ctx_lift. now rw subst_instance_length in arguments.
Qed.

Lemma apply_motive_closed ind mib idecl u s depth args k :
  ind.(inductive_ind) < #|mib.(ind_bodies)| ->
  closed_ctx (mib.(ind_params) ,,, idecl.(ind_indices)) ->
  depth + #|mib.(ind_bodies)| + #|subst_instance u mib.(ind_params)| <= k ->
  forallb (closedn k) args ->
  closedn k (PCUICEmptySignature.apply_motive ind mib idecl u s depth args).
Proof.
  intros selected telescopes enough values. unfold PCUICEmptySignature.apply_motive.
  rewrite closedn_mkApps. apply andb_true_iff. split.
  - cbn. apply Nat.ltb_lt. lia.
  - apply closedn_app_spine; [|reflexivity|exact values].
    eapply closedn_ctx_upwards; [|exact enough].
    apply closedn_ctx_lift. now apply argument_context_closed.
Qed.

(** Both the outer result and the return clause are scoped applications of the
    same motive. Only the return clause is under the case predicate binders. *)
Lemma expansion_closed_from_telescopes Σ ind u s mib idecl body :
  PCUICLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
  (forall component, In component mib.(ind_bodies) ->
    closed_ctx (mib.(ind_params) ,,, component.(ind_indices))) ->
  closedn_ctx (context_assumptions mib.(ind_params))
    (ind_predicate_context ind mib idecl) ->
  translate_empty_eliminator Σ ind u s = Some body ->
  closedn 0 body.
Proof.
  intros found telescopes cache_closed generated.
  pose proof (proj2 (PCUICLookup.lookup_inductive_declared_gen found)) as selected.
  pose proof (nth_error_In _ _ selected) as member.
  assert (component_index : ind.(inductive_ind) < #|mib.(ind_bodies)|).
  { apply nth_error_Some. now rewrite selected. }
  pose proof (telescopes _ member) as selected_closed.
  unfold translate_empty_eliminator in generated. rw found in generated. cbn in generated.
  destruct mib.(ind_finite); cbn in generated; try discriminate;
    destruct (empty_positivity_checker Σ ind.(inductive_mind) mib); cbn in generated;
    destruct (is_allowed_ind_elimination idecl.(ind_kelim) s); try discriminate;
    injection generated as <-.
  all: apply (closedn_it_mkLambda_or_LetIn []).
  all: try solve [eapply eliminator_context_closed; eassumption].
  all: cbn [List.length Nat.add].
  all: assert (scope_size : #|PCUICEmptySignature.eliminator_context ind mib idecl u s| =
    #|PCUICEmptySignature.argument_context ind mib idecl u| + #|mib.(ind_bodies)| +
    #|subst_instance u mib.(ind_params)|)
    by (unfold PCUICEmptySignature.eliminator_context; rewrite !length_app
      PCUICLiftSubst.lift_context_length motive_context_length; lia).
  all: rewrite scope_size.
  all: try solve [unfold PCUICEmptySignature.result_type; apply apply_motive_closed;
    [exact component_index|exact selected_closed|lia|];
    apply closedn_to_extended_list_k_up; lia].
  all: cbn [closedn test_branches_k test_branch_k]; unfold PCUICAst.test_predicate_k;
    cbn [PCUICAst.pparams PCUICAst.pindices PCUICAst.pcontext PCUICAst.preturn].
  all: repeat match goal with
    | |- is_true (_ && _) => apply/andP; split
    end.
  all: try solve [apply Nat.ltb_lt; lia].
  all: try solve [apply closedn_to_extended_list_k_up;
    unfold PCUICEmptySignature.argument_context; cbn [List.length]; len; lia].
  all: try solve [rewrite PCUICAstUtils.to_extended_list_k_length
    context_assumptions_subst_instance; exact cache_closed].
  all: try solve [apply apply_motive_closed;
    [exact component_index|exact selected_closed|lia|];
    apply closedn_to_extended_list_k_up; lia].
  all: try reflexivity.
  all: try solve [apply sorts | apply universes].
  all: change (is_true (closedn (#|ind_predicate_context ind mib idecl| +
    (#|PCUICEmptySignature.argument_context ind mib idecl u| + #|mib.(ind_bodies)| +
    #|subst_instance u mib.(ind_params)|))
    (PCUICEmptySignature.apply_motive ind mib idecl u s
    (#|ind_predicate_context ind mib idecl| + #|PCUICEmptySignature.argument_context ind mib idecl u|)
    (to_extended_list (ind_predicate_context ind mib idecl))))).
  all: apply apply_motive_closed; [exact component_index|exact selected_closed|lia|].
  all: apply closedn_to_extended_list_k_up; lia.
Qed.

(** Global formation supplies the closed telescopes of every motive. *)
Lemma target_expansion_closed {cf : checker_flags}
    {pc : PositivityCriterion} {gc : GuardChecker} Σ ind u s body :
  PCUICTyping.wf_ext Σ ->
  translate_empty_eliminator Σ ind u s = Some body ->
  closedn 0 body.
Proof.
  intros formed generated.
  pose proof formed.1 as environment_formed.
  pose proof generated as expansion.
  unfold translate_empty_eliminator in expansion.
  destruct (PCUICLookup.lookup_inductive Σ.1 ind) as [[mib idecl]|] eqn:found;
    [|discriminate].
  assert (declared : PCUICLookup.declared_inductive Σ.1 ind mib idecl).
  { apply PCUICTyping.declared_inductive_from_gen.
    now apply PCUICLookup.lookup_inductive_declared_gen. }
  eapply expansion_closed_from_telescopes; [exact found| | |exact generated].
  - intros component member.
    apply In_nth_error in member as [i component_at].
    exact (declared_inductive_closed_pars_indices (wfΣ := environment_formed)
      (mind := mkInd ind.(inductive_mind) i) (conj (proj1 declared) component_at)).
  - apply (closed_ind_predicate_context declared).
    exact (declared_minductive_closed (wfΣ := environment_formed) (proj1 declared)).
Qed.

End EmptySignatureClosed.

From MetaRocq.Recursion.Specification Require Import PElimToPCUICSpecification.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.

From MetaRocq.PCUIC.Conversion Require Import PCUICConstructorObserver.
From MetaRocq.PCUIC Require Import PCUICAnnotatedBeta PCUICAnnotatedSpine
  PCUICCaseInstantiation PCUICContextSubst PCUICCtxInst PCUICIrrelevantIota
  PCUICTelescopeWf PCUICEquality PCUICRenameTyp PCUICWeakeningTyp
  PCUICGlobalEnv PCUICConversionBoundary PCUICLiftSubst PCUICAstUtils PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICUnivSubst.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningConv PCUICContextSelfInstantiation
  PCUICBranchInstantiation PCUICAnnotatedTypingBoundary PCUICCumulativitySpec
  PCUICSubstCongr PCUICSubstitution PCUICContextConversionTyp PCUICAnnotatedSmash PCUICSigmaCalculus
  PCUICInstDef PCUICInstConv PCUICProofSubstitution PCUICAlphaCase
  PCUICConversionChain PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICPositivitySpecification.

Module DependentEmptyCaseTyping.
Import PCUICAst PCUICEnvironment PCUICTyping.

Section Typing.
Context {cf : checker_flags} {pc : PositivityCriterion}
  {positivity_stable : @PositivityStable pc}
  {gc : GuardChecker} {guard_correct : GuardCheckerCorrect}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma motive_context_length ind mib u s :
  #|PCUICEmptySignature.motive_context ind mib u s| = #|mib.(ind_bodies)|.
Proof. unfold PCUICEmptySignature.motive_context. now rw List.length_rev mapi_length. Qed.

Lemma motive_context_nth ind mib idecl u s :
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  let arguments := lift_context ind.(inductive_ind) 0
    (PCUICEmptySignature.argument_context ind mib idecl u) in
  nth_error (PCUICEmptySignature.motive_context ind mib u s)
    (#|mib.(ind_bodies)| - S ind.(inductive_ind)) =
  Some (vass (mkBindAnn (nNamed "P") Relevant)
    (it_sort_of_prod arguments (Sort.super s))
    (it_mkProd_or_LetIn arguments (Sort.super s) (tSort s))).
Proof.
  intros selected arguments.
  pose proof (nth_error_Some_length selected) as bound.
  assert (reversed : #|mib.(ind_bodies)| - S ind.(inductive_ind) <
    #|PCUICEmptySignature.motive_context ind mib u s|).
  { rw motive_context_length. lia. }
  rw (nth_error_rev _ _ reversed).
  unfold PCUICEmptySignature.motive_context.
  rw rev_involutive List.length_rev mapi_length.
  replace (#|mib.(ind_bodies)| - S (#|mib.(ind_bodies)| - S ind.(inductive_ind)))
    with ind.(inductive_ind) by lia.
  destruct ind. now rw nth_error_mapi selected.
Qed.

(** The lookup of the selected motive gives its entire annotated product
    telescope. The argument walk supplies only assumption values. *)
Lemma apply_motive_typed Γ prefix ind mib idecl u s values :
  let Δ := PCUICEmptySignature.argument_context ind mib idecl u in
  let scope := Γ ,,, PCUICEmptySignature.motive_context ind mib u s ,,, prefix in
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  wf_local Σ scope ->
  ctx_inst (typing Σ) scope values
    (List.rev (lift_context (#|prefix| + #|mib.(ind_bodies)|) 0 Δ)) ->
  typing Σ scope (PCUICEmptySignature.apply_motive ind mib idecl u s #|prefix| values)
    (tSort s).
Proof.
  intros Δ scope selected local walk.
  set (position := #|prefix| + (#|mib.(ind_bodies)| - S ind.(inductive_ind))).
  set (arguments := lift_context ind.(inductive_ind) 0 Δ).
  set (decl := vass (mkBindAnn (nNamed "P") Relevant)
    (it_sort_of_prod arguments (Sort.super s))
    (it_mkProd_or_LetIn arguments (Sort.super s) (tSort s))).
  assert (found : nth_error scope position = Some decl).
  { unfold scope, app_context, position.
    rw nth_error_app2; [lia|].
    replace (#|prefix| + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) - #|prefix|)
      with (#|mib.(ind_bodies)| - S ind.(inductive_ind)) by lia.
    apply nth_error_app_left. exact (motive_context_nth _ _ _ _ _ selected). }
  pose proof (type_Rel Σ scope position decl local found) as motive.
  pose proof (annotated_typing_boundary (wfΣ := wfΣ) motive) as [q motive_sorted].
  assert (lifted_type : lift0 (S position) decl.(decl_type) =
    it_mkProd_or_LetIn (lift_context (#|prefix| + #|mib.(ind_bodies)|) 0 Δ)
      (Sort.super s) (tSort s)).
  { unfold decl, arguments. cbn [decl_type vass].
    rw lift_it_mkProd_or_LetIn lift_context_lift_context.
    pose proof (nth_error_Some_length selected) as bound.
    replace (S position + ind.(inductive_ind)) with (#|prefix| + #|mib.(ind_bodies)|)
      by (unfold position; lia).
    reflexivity. }
  rw lifted_type in motive, motive_sorted.
  unfold PCUICEmptySignature.apply_motive. fold position Δ.
  eapply type_app_spine_sort; eassumption.
Qed.

(** In the final signature, the motive is applied to its own local telescope. *)
Lemma result_type_sorted Γ ind mib idecl u s :
  let scope := Γ ,,, PCUICEmptySignature.eliminator_context ind mib idecl u s in
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  wf_local Σ scope ->
  typing Σ scope (PCUICEmptySignature.result_type ind mib idecl u s) (tSort s).
Proof.
  intros scope selected local.
  set (Δ := PCUICEmptySignature.argument_context ind mib idecl u).
  set (motives := PCUICEmptySignature.motive_context ind mib u s).
  set (uniform := subst_instance u mib.(ind_params)).
  set (arguments := lift_context #|motives| 0 Δ).
  change (wf_local Σ (Γ ,,, (arguments ++ motives ++ uniform))) in local.
  unfold app_context in local. rw -!app_assoc in local.
  change (wf_local Σ (Γ ,,, uniform ,,, motives ,,, arguments)) in local.
  pose proof (ctx_inst_self (wfΣ := wfΣ) local) as walk.
  unfold arguments in walk. rw lift_context_length lift_context_lift_context
    motive_context_length to_extended_list_lift in walk.
  unfold scope, PCUICEmptySignature.result_type.
  fold Δ motives uniform arguments.
  change (typing Σ ((arguments ++ motives ++ uniform) ++ Γ)
    (PCUICEmptySignature.apply_motive ind mib idecl u s #|Δ| (to_extended_list Δ)) (tSort s)).
  rw -!app_assoc.
  replace #|Δ| with #|arguments| by (unfold arguments; now rw lift_context_length).
  apply (apply_motive_typed (Γ ,,, uniform) arguments ind mib idecl u s
    (to_extended_list Δ) selected local).
  unfold arguments. rw lift_context_length motive_context_length. exact walk.
Qed.

Lemma context_subst_exists (Δ : context) args :
  #|args| = context_assumptions Δ -> ∑ values, context_subst Δ args values.
Proof.
  induction Δ as [|[na [body|] A sd] Δ ih] in args |- *; intro count.
  - destruct args; [exists []; constructor|discriminate count].
  - destruct (ih args count) as [values substituted].
    eexists. now constructor.
  - destruct args as [|arg args] using rev_ind; [discriminate count|].
    rw length_app in count. cbn in count.
    destruct (ih args ltac:(lia)) as [values substituted].
    exists (arg :: values). now constructor.
Qed.

(** Remove the uniform arguments from a complete inductive spine. The source
    walk computes definition values. The motive telescope keeps the uniform
    definitions in scope, so transport the residual walk across their zeta
    conversions. The residual telescope can itself contain local definitions. *)
Local Lemma closed_context_arguments_substitution Δ offset :
  closedn_ctx 0 Δ ->
  context_subst Δ (to_extended_list_k Δ offset)
    (map (lift0 offset) (unfolded_context_entries Δ)).
Proof.
  intro closed.
  pose proof (unfolded_context_substitution_self Δ) as self.
  rw (closed_ctx_lift #|Δ| 0 Δ closed) in self.
  pose proof (context_subst_lift offset self) as shifted.
  rw (closed_ctx_lift offset 0 Δ closed) in shifted.
  unfold to_extended_list in shifted.
  rw -(lift_to_extended_list_k Δ 0 offset) Nat.add_0_r in shifted.
  exact shifted.
Qed.

Local Lemma ctx_inst_uniform_prefix_inv Γ uniform suffix args offset :
  closedn_ctx 0 uniform ->
  firstn (context_assumptions uniform) args = to_extended_list_k uniform offset ->
  ctx_inst (typing Σ) Γ args (List.rev (suffix ++ uniform)) ->
  ctx_inst (typing Σ) Γ (skipn (context_assumptions uniform) args)
    (List.rev (subst_context (map (lift0 offset) (unfolded_context_entries uniform)) 0 suffix)).
Proof.
  intros closed parameters spine.
  rw List.rev_app_distr in spine.
  destruct (ctx_inst_app_inv spine) as [prefix rest].
  pose proof (ctx_inst_context_subst prefix) as prefix_subst.
  set (sub := ctx_inst_sub prefix) in *. clearbody sub. clear prefix.
  rw context_assumptions_rev parameters in prefix_subst.
  pose proof (context_subst_fun prefix_subst
    (closed_context_arguments_substitution uniform offset closed)) as values.
  rw values context_assumptions_rev subst_telescope_subst_context in rest.
  exact rest.
Qed.

Local Lemma subst_after_context_lift values t :
  subst0 values (lift #|values| #|values| t) =
    inst (subst_consn values (shiftk #|values|)) t.
Proof.
  rw subst0_inst lift_rename rename_inst inst_assoc. apply inst_ext. intro i.
  unfold subst_compose, ren, lift_renaming.
  destruct (Nat.leb_spec #|values| i) as [above|below]; cbn [inst].
  - rw (subst_consn_ge (l := values) (i := #|values| + i) (σ := ids) ltac:(lia)).
    rw (subst_consn_ge (l := values) (i := i) (σ := shiftk #|values|) above).
    change (tRel (#|values| + i - #|values|) = tRel (#|values| + (i - #|values|))).
    f_equal. lia.
  - unfold subst_consn. destruct (nth_error values i) as [value|] eqn:found;
      [reflexivity|]. apply nth_error_None in found. lia.
Qed.

Local Lemma subst_after_context_lift_under values k t :
  subst values k (lift #|values| (#|values| + k) t) =
    inst (⇑^k (subst_consn values (shiftk #|values|))) t.
Proof.
  replace (#|values| + k) with (k + #|values|) by lia.
  rw subst_inst' lift_rename rename_inst.
  setoid_rewrite <- (shiftn_lift_renaming #|values| k #|values|).
  rw -Upn_ren inst_assoc Upn_ren_l.
  apply inst_ext. apply Upn_proper; [reflexivity|]. intro i.
  pose proof (subst_after_context_lift values (tRel i)) as same.
  rw subst0_inst lift_rename rename_inst inst_assoc in same. exact same.
Qed.

Local Lemma subst_context_after_context_lift values Δ :
  subst_context values 0 (lift_context #|values| #|values| Δ) =
    inst_context (subst_consn values (shiftk #|values|)) Δ.
Proof.
  unfold subst_context, lift_context, inst_context.
  rw fold_context_k_compose. apply fold_context_k_ext. intros k t.
  cbn [Basics.compose]. rw Nat.add_0_r.
  replace (k + #|values|) with (#|values| + k) by lia.
  apply subst_after_context_lift_under.
Qed.

Local Lemma subst_context_unfold_uniform uniform suffix :
  closedn_ctx #|uniform| suffix ->
  subst_context (unfolded_context_entries uniform) 0 suffix =
    inst_context (unfold_local_definitions uniform) suffix.
Proof.
  intro closed.
  rw -{1}(closed_ctx_lift #|uniform| #|uniform| suffix closed).
  rw -(unfolded_context_entries_length uniform) subst_context_after_context_lift.
  apply inst_context_ext; [|reflexivity].
  rw unfolded_context_entries_length.
  symmetry. apply unfold_local_definitions_entries.
Qed.

Local Lemma subst_context_unfold_uniform_lift uniform suffix offset :
  closedn_ctx #|uniform| suffix ->
  subst_context (map (lift0 offset) (unfolded_context_entries uniform)) 0 suffix =
    lift_context offset 0 (inst_context (unfold_local_definitions uniform) suffix).
Proof.
  intro closed. rw -(subst_context_unfold_uniform uniform suffix closed).
  rw distr_lift_subst_context unfolded_context_entries_length Nat.add_0_r.
  now rw (closed_ctx_lift offset #|uniform| suffix closed).
Qed.

Local Lemma conv_ctx_rel_reflexive Γ Δ :
  wf_local Σ (Γ ,,, Δ) -> conv_ctx_rel (Σ := Σ) Γ Δ Δ.
Proof.
  induction Δ as [|[na body A sd] Δ ih]; intro local; [constructor|].
  destruct (All_local_env_tip local) as [previous [value [s [typed [[sort relevance]]]]]].
  cbn in sort. subst s. constructor; [exact (ih previous)|].
  destruct body as [b|]; cbn in value.
  - eapply all_decls_alpha_vdef; try reflexivity.
    + split; [split; [apply conv_Refl|]|]; exact value.
    + split; [split; [apply conv_Refl|]|]; exact typed.
  - eapply all_decls_alpha_vass; try reflexivity.
    split; [split; [apply conv_Refl|]|]; exact typed.
Qed.

Local Lemma inst_context_identity Δ : inst_context ids Δ = Δ.
Proof.
  transitivity (inst_context ([] ⋅n ids) Δ).
  - apply inst_context_ext; [|reflexivity]. intro i.
    symmetry. apply subst_consn_nil.
  - rw inst_context_subst_context. apply subst0_context.
Qed.

Lemma ctx_inst_uniform_arguments_with_lets Γ uniform suffix prefix args :
  wf_local Σ (uniform ,,, suffix) -> wf_local Σ (Γ ,,, uniform ,,, prefix) ->
  firstn (context_assumptions uniform) args = to_extended_list_k uniform #|prefix| ->
  ctx_inst (typing Σ) (Γ ,,, uniform ,,, prefix) args (List.rev (suffix ++ uniform)) ->
  ctx_inst (typing Σ) (Γ ,,, uniform ,,, prefix) (skipn (context_assumptions uniform) args)
    (List.rev (lift_context #|prefix| 0 suffix)).
Proof.
  intros local outer parameters spine.
  pose proof (closed_wf_local wfΣ local) as closed.
  rw closedn_ctx_app in closed. move/andP: closed => [uniform_closed suffix_closed].
  cbn [Nat.add] in suffix_closed.
  pose proof (ctx_inst_uniform_prefix_inv (Γ ,,, uniform ,,, prefix) uniform suffix args
    #|prefix| uniform_closed) as split_walk.
  pose proof (split_walk parameters spine) as residual.
  rw (subst_context_unfold_uniform_lift uniform suffix #|prefix| suffix_closed) in residual.
  pose proof (All_local_env_app_inv (All_local_env_app_inv outer).1).1 as localΓ.
  pose proof (PCUICWeakeningTyp.weaken_wf_local Γ localΓ local) as local_full.
  rw app_context_assoc in local_full.
  pose proof (All_local_env_app_inv local_full).1 as local_uniform.
  pose proof (unfold_local_definitions_conversion (wfΣ := wfΣ) local_uniform) as expanding.
  pose proof (conv_ctx_rel_reflexive (Γ ,,, uniform) suffix local_full) as reflexive.
  pose proof (conv_ctx_rel_inst (wfΣ := wfΣ) suffix suffix local_uniform local_full local_full
    reflexive expanding) as related.
  rw inst_context_identity in related.
  pose proof (conv_subst_app2 (wfΣ := wfΣ) suffix suffix local_uniform local_full local_full
    reflexive expanding) as extended.
  pose proof (cs_wf _ _ _ _ _ _ extended) as unfolded_local.
  pose proof (weakening_wf_local (wfΣ := wfΣ) local_full outer) as target.
  pose proof (weakening_wf_local (wfΣ := wfΣ) unfolded_local outer) as source.
  pose proof (well_subst_shift outer) as lifted.
  assert (shifted_subst : conv_subst (Σ := Σ) (Γ ,,, uniform) (Γ ,,, uniform)
    (shiftk #|prefix|) (shiftk #|prefix|)
    (Γ ,,, uniform ,,, prefix) (Γ ,,, uniform ,,, prefix)).
  { constructor; try exact outer; try exact local_uniform; try exact lifted;
      try exact (conv_ctx_refl outer); try exact (conv_ctx_refl local_uniform).
    intros i d found. apply conv_Refl. exact (lifted.1 i d found). }
  pose proof (conv_ctx_rel_inst (wfΣ := wfΣ) _ _ local_uniform unfolded_local local_full
    related shifted_subst) as shifted.
  rw !inst_context_shift in shifted.
  pose proof (ctx_inst_context_subst residual) as source_subst.
  pose proof (ctx_inst_subslet (wfΣ := wfΣ) source residual) as source_typed.
  pose proof (ctx_inst_length spine) as count.
  rw context_assumptions_rev context_assumptions_app in count.
  assert (target_count : #|skipn (context_assumptions uniform) args| =
    context_assumptions (lift_context #|prefix| 0 suffix)).
  { rw length_skipn context_assumptions_lift_context. lia. }
  destruct (context_subst_exists _ _ target_count) as [values target_subst].
  assert (backwards : conv_ctx Σ
    (Γ ,,, uniform ,,, prefix ,,, lift_context #|prefix| 0 suffix)
    (Γ ,,, uniform ,,, prefix ,,, lift_context #|prefix| 0
      (inst_context (unfold_local_definitions uniform) suffix))).
  { apply (conv_ctx_sym (wfΣ := wfΣ) source target).
    exact (conv_ctx_rel_to_conv_ctx outer shifted). }
  pose proof (conv_subslet2_of_ctx_rel (wfΣ := wfΣ) _ _ outer shifted source target backwards
    _ _ values source_subst target_subst source_typed) as converted.
  eapply ctx_inst_of_smash; [exact target|exact target_count|].
  exact (annotated_subslet_smash target_subst (conv_subslet2_right converted)).
Qed.

(** The declaration's own scrutinee name is used by case instantiation.
    The motive telescope differs only in its name for that binder. *)
Local Definition case_arguments ind mib idecl u : context :=
  let params := subst_instance u mib.(ind_params) in
  let indices := subst_instance u idecl.(ind_indices) in
  vass (mkBindAnn (nNamed idecl.(ind_name)) idecl.(ind_relevance))
    (subst_instance_sort u idecl.(ind_sort))
    (tInd ind u (to_extended_list (params ,,, indices))) :: indices.

Lemma closed_case_argument_context ind mib idecl u :
  declared_inductive Σ.1 ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  wf_local Σ (subst_instance u mib.(ind_params) ,,, case_arguments ind mib idecl u).
Proof.
  intros declared instance.
  pose proof (conv_boundary_ind_telescope (Γ := []) localenv_nil declared instance).1 as arity.
  rw app_context_nil_l in arity.
  pose proof (ctx_inst_closed_self (wfΣ := wfΣ) arity localenv_nil) as arguments.
  rw app_context_nil_l in arguments.
  pose proof (type_Ind Σ _ ind u _ mib idecl arity declared instance arguments) as family.
  unfold ind_telescope in arity, family. rw subst_instance_app_ctx in arity, family.
  unfold case_arguments. rw app_context_cons.
  apply localenv_cons_abs; [exact arity|].
  split; [exact tt|].
  exists (subst_instance_sort u idecl.(ind_sort)). split; [exact family|].
  constructor. split; [reflexivity|].
  apply relevance_subst. exact (ind_relevance_compat (on_declared_inductive declared).2).
Qed.

Lemma case_arguments_motive_names ind mib idecl u n :
  eq_context_upto_names (lift_context n 0 (case_arguments ind mib idecl u))
    (lift_context n 0 (PCUICEmptySignature.argument_context ind mib idecl u)).
Proof.
  unfold lift_context. apply eq_context_upto_names_fold.
  unfold case_arguments, PCUICEmptySignature.argument_context.
  constructor; [constructor; reflexivity|apply eq_context_upto_names_refl].
Qed.

Lemma case_arguments_extended ind mib idecl u :
  to_extended_list (case_arguments ind mib idecl u) =
    to_extended_list (ind_predicate_context ind mib idecl).
Proof.
  unfold to_extended_list, case_arguments, ind_predicate_context.
  rw !to_extended_list_k_cons.
  cbn [decl_body vass].
  f_equal. rw -(Nat.add_0_r 1) !lift_to_extended_list_k.
  f_equal.
  change (to_extended_list (subst_instance u idecl.(ind_indices)) =
    to_extended_list (expand_lets_ctx mib.(ind_params) idecl.(ind_indices))).
  now rw to_extended_list_subst_instance observer_expand_lets_context_variables.
Qed.
Lemma empty_case_predicate_context_substitution Γ ind mib idecl u pars :
  consistent_instance_ext Σ mib.(ind_universes) u ->
  forall parameters : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u mib.(ind_params))),
  inst_case_context pars u (ind_predicate_context ind mib idecl) =
  subst_context (ctx_inst_sub parameters) 0
    (vass (mkBindAnn (nNamed idecl.(ind_name)) idecl.(ind_relevance))
      (subst_instance_sort u idecl.(ind_sort))
      (tInd ind u (to_extended_list (subst_instance u mib.(ind_params) ,,,
        subst_instance u idecl.(ind_indices)))) ::
      subst_instance u idecl.(ind_indices)).
Proof.
  intros consistent parameters.
  pose proof (subst_instance_id_mdecl Σ u mib consistent) as same_instance.
  change (subst_instance_instance u (Instance.of_level_instance (abstract_instance mib.(ind_universes))) = u) in same_instance.
  rw inst_case_ind_predicate_context subst_context_snoc Nat.add_0_r.
  rw expand_lets_ctx_length subst_instance_length.
  rw (observer_parameter_context_substitution parameters).
  unfold inst_case_context.
  unfold snoc.
  f_equal.
  unfold subst_decl, map_decl, vass.
  cbn -[subst_instance_instance subst subst_instance to_extended_list].
  f_equal.
  change (tInd ind
    (subst_instance_instance u (Instance.of_level_instance
      (abstract_instance mib.(ind_universes))))
    (map (subst (List.rev pars) #|idecl.(ind_indices)|)
      (map (subst_instance u) (to_extended_list
        (smash_context [] mib.(ind_params) ,,, expand_lets_ctx mib.(ind_params) idecl.(ind_indices))))) =
    tInd ind u (map (subst (ctx_inst_sub parameters) #|idecl.(ind_indices)|)
      (to_extended_list (subst_instance u mib.(ind_params) ,,,
        subst_instance u idecl.(ind_indices))))).
  rw same_instance subst_instance_to_extended_list subst_instance_app_ctx.
  pose proof (ctx_inst_length parameters) as count.
  rw context_assumptions_rev context_assumptions_subst_instance in count.
  assert (smash_substitution :
      context_subst (subst_instance u (smash_context [] mib.(ind_params))) pars (List.rev pars)).
  { apply context_subst_assumption_context.
    - apply observer_assumption_context_instance, assumption_context_smash_nil.
    - now rw subst_instance_length smash_context_length. }
  pose proof (observer_parameter_variables_subst
    (fields := subst_instance u (expand_lets_ctx mib.(ind_params) idecl.(ind_indices)))
    smash_substitution) as expanded.
  pose proof (observer_parameter_variables_subst (fields := subst_instance u idecl.(ind_indices))
    (ctx_inst_context_subst parameters)) as raw.
  rw subst_instance_length expand_lets_ctx_length to_extended_list_subst_instance
    observer_expand_lets_context_variables in expanded.
  rw subst_instance_length to_extended_list_subst_instance in raw.
  now rw expanded raw.
Qed.

Lemma predicate_motive_typed Γ ind mib idecl u s :
  let uniform := subst_instance u mib.(ind_params) in
  let arguments := PCUICEmptySignature.argument_context ind mib idecl u in
  let count := #|mib.(ind_bodies)| in
  let params := to_extended_list_k uniform (#|arguments| + count) in
  let ctx := PCUICEmptySignature.eliminator_context ind mib idecl u s in
  let cache := ind_predicate_context ind mib idecl in
  let predctx := inst_case_context params u cache in
  declared_inductive Σ.1 ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  wf_local Σ (Γ ,,, ctx) ->
  ctx_inst (typing Σ) (Γ ,,, ctx) params (List.rev uniform) ->
  typing Σ (Γ ,,, ctx ,,, predctx)
    (PCUICEmptySignature.apply_motive ind mib idecl u s
      (#|cache| + #|arguments|) (to_extended_list cache)) (tSort s).
Proof.
  intros uniform arguments count params ctx cache predctx declared instance local parameter_walk.
  pose proof (closed_case_argument_context ind mib idecl u declared instance) as raw_local.
  fold uniform in raw_local.
  pose proof (observer_telescope_parameter_instance_with_lets parameter_walk local raw_local).1
    as full_walk.
  pose proof (empty_case_predicate_context_substitution _ ind mib idecl u _ instance parameter_walk)
    as instantiated.
  fold cache predctx in instantiated.
  fold (case_arguments ind mib idecl u) in instantiated.
  rw -instantiated in full_walk.
  set (motives := PCUICEmptySignature.motive_context ind mib u s).
  set (argctx := lift_context #|motives| 0 arguments).
  set (prefix := predctx ++ argctx ++ motives).
  assert (scope_eq : (Γ ,,, ctx ,,, predctx) = Γ ,,, uniform ,,, prefix).
  { unfold ctx, PCUICEmptySignature.eliminator_context, app_context, prefix.
    fold motives argctx uniform arguments. now rw -!app_assoc. }
  pose proof (declared_observer_predicate_context_with_lets local declared instance parameter_walk)
    as local_predctx.
  fold cache predctx in local_predctx.
  rw scope_eq in full_walk, local_predctx.
  assert (depth : #|prefix| = #|predctx| + #|arguments| + count).
  { unfold prefix, argctx, count. rw !length_app lift_context_length motive_context_length.
    lia. }
  assert (para_count : #|params| = context_assumptions uniform).
  { unfold params. apply to_extended_list_k_length. }
  assert (lifted_count : context_assumptions uniform =
    #|map (lift0 #|case_arguments ind mib idecl u|) params|).
  { now rw length_map para_count. }
  assert (param_prefix : firstn (context_assumptions uniform)
    (map (lift0 #|case_arguments ind mib idecl u|) params ++
      to_extended_list (case_arguments ind mib idecl u)) =
    to_extended_list_k uniform #|prefix|).
  { rw (firstn_app_left _ _ _ lifted_count).
    unfold params.
    rw -lift_to_extended_list_k depth.
    assert (sizes : #|case_arguments ind mib idecl u| = #|predctx|).
    { unfold predctx. rw inst_case_context_length.
      unfold cache, case_arguments, ind_predicate_context.
      cbn [length]. rw subst_instance_length expand_lets_ctx_length. reflexivity. }
    rw sizes. f_equal. lia. }
  pose proof (ctx_inst_uniform_arguments_with_lets Γ uniform
    (case_arguments ind mib idecl u) prefix _ raw_local local_predctx param_prefix full_walk)
    as residual.
  rw (skipn_all_app_eq _ _ _ lifted_count) in residual.
  pose proof (case_arguments_motive_names ind mib idecl u #|prefix|) as names.
  pose proof (ctx_inst_alpha (All2_rev _ _ _ _ _ names) residual) as walk.
  rw case_arguments_extended in walk.
  assert (prefix_eq : #|prefix| = (#|cache| + #|arguments|) + count).
  { rw depth. unfold predctx. now rw inst_case_context_length. }
  assert (scope_motives : (Γ ,,, uniform ,,, prefix) =
    Γ ,,, uniform ,,, motives ,,, (predctx ++ argctx)).
  { unfold prefix, app_context. now rw -!app_assoc. }
  rw prefix_eq scope_motives in walk.
  rw scope_motives in local_predctx.
  rw scope_eq scope_motives.
  assert (argument_depth : #|predctx ++ argctx| = #|cache| + #|arguments|).
  { rw length_app lift_context_length. unfold predctx. now rw inst_case_context_length. }
  rw -argument_depth.
  eapply (apply_motive_typed (Γ ,,, uniform) (predctx ++ argctx)); [exact (proj2 declared)|exact local_predctx|].
  now rw argument_depth.
Qed.

Lemma empty_case_return_subst ind mib idecl u s predctx τ :
  let cache := ind_predicate_context ind mib idecl in
  let arguments := PCUICEmptySignature.argument_context ind mib idecl u in
  context_subst predctx
     (to_extended_list_k (subst_instance u idecl.(ind_indices)) 1 ++ [tRel 0]) τ ->
  #|predctx| = #|cache| ->
  to_extended_list predctx = to_extended_list cache ->
  subst0 τ (PCUICEmptySignature.apply_motive ind mib idecl u s
    (#|cache| + #|arguments|) (to_extended_list cache)) =
  PCUICEmptySignature.result_type ind mib idecl u s.
Proof.
  intros cache arguments substitution cache_length cache_values.
  pose proof (context_subst_length substitution) as substitution_length.
  assert (length_τ : #|cache| = #|τ|) by congruence.
  pose proof (context_subst_subst_to_extended_list_k substitution) as substituted_values.
  change (to_extended_list_k predctx 0) with (to_extended_list predctx) in substituted_values.
  rw cache_values in substituted_values.
  assert (argument_values : to_extended_list arguments =
    to_extended_list_k (subst_instance u idecl.(ind_indices)) 1 ++ [tRel 0]).
  { unfold arguments, PCUICEmptySignature.argument_context, to_extended_list.
    rw to_extended_list_k_cons; cbn [decl_body].
    reflexivity. }
  unfold PCUICEmptySignature.result_type, PCUICEmptySignature.apply_motive.
  fold arguments.
  rw subst_mkApps_app_spine substituted_values -argument_values.
  rw -!Nat.add_assoc.
  rw -lift_context_lift_context.
  rw (subst_context_lift_cancel _ _ _ _ length_τ).
  change (subst τ _ (tSort (Sort.super s))) with (tSort (Sort.super s)).
  change (subst0 τ (tRel (#|cache| + _))) with (subst τ 0 (lift0 #|cache| (tRel (#|arguments| + (#|mib.(ind_bodies)| - S ind.(inductive_ind)))))).
  now rw (simpl_subst_k _ _ _ _ length_τ).
Qed.

Lemma empty_case_predicate_arguments ind mib idecl p :
  p.(pcontext) = ind_predicate_context ind mib idecl ->
  (#|case_predicate_context ind mib idecl p| = #|ind_predicate_context ind mib idecl|) ×
  (to_extended_list (case_predicate_context ind mib idecl p) =
    to_extended_list (ind_predicate_context ind mib idecl)).
Proof.
  intros cached.
  assert (aligned : eq_context_upto_names p.(pcontext) (ind_predicate_context ind mib idecl)).
  { rw cached. apply eq_context_upto_names_refl. }
  rw (case_predicate_context_eq aligned) -cached.
  split; [apply inst_case_predicate_context_length|].
  unfold inst_case_predicate_context, inst_case_context, to_extended_list.
  now rw to_extended_list_k_subst PCUICLiftSubst.map_subst_instance_to_extended_list_k.
Qed.

Lemma lifted_inductive_arguments ind u (params indices : context) n :
  lift0 1 (lift n #|indices| (tInd ind u (to_extended_list (params ,,, indices)))) =
  tInd ind u
    (to_extended_list_k params (S (#|indices| + n)) ++ to_extended_list_k indices 1).
Proof.
  cbn [lift0 lift]. unfold to_extended_list.
  rw to_extended_list_k_app_ctx Nat.add_0_r !map_app.
  f_equal. f_equal.
  - rw map_map.
    replace (S (#|indices| + n)) with (S n + #|indices|) by lia.
    rw to_extended_list_k_lift. apply map_ext_in.
    intros arg member.
    pose proof (to_extended_list_k_spec params #|indices|) as scope.
    rw Forall_forall in scope. specialize (scope arg member).
    destruct scope as [k [-> [lower upper]]]. cbn [lift].
    now rw (proj2 (Nat.leb_le _ _) lower).
  - rw map_map.
    change (map (fun arg => lift 1 0 (lift n #|indices| arg))
      (to_extended_list_k indices 0) = to_extended_list_k indices (1 + 0)).
    rw to_extended_list_k_lift. apply map_ext_in.
    intros arg member.
    pose proof (to_extended_list_k_spec indices 0) as scope.
    rw Forall_forall in scope. specialize (scope arg member).
    destruct scope as [k [-> [lower upper]]]. cbn [lift].
    now rw (proj2 (Nat.leb_gt _ _) upper).
Qed.


Lemma structural_variable_typed Γ ind mib idecl u s :
  let params := subst_instance u mib.(ind_params) in
  let indices := subst_instance u idecl.(ind_indices) in
  let arguments := PCUICEmptySignature.argument_context ind mib idecl u in
  let count := #|mib.(ind_bodies)| in
  let scope := Γ ,,, PCUICEmptySignature.eliminator_context ind mib idecl u s in
  wf_local Σ scope ->
  typing Σ scope (tRel 0)
    (tInd ind u (to_extended_list_k params (#|arguments| + count) ++
      to_extended_list_k indices 1)).
Proof.
  intros params indices arguments count scope local.
  assert (argument_count : #|arguments| = S #|indices|) by reflexivity.
  rw argument_count -(lifted_inductive_arguments ind u params indices count).
  eapply type_Rel with
    (decl := lift_decl count #|indices|
      (vass (mkBindAnn (nNamed "x") idecl.(ind_relevance))
        (subst_instance_sort u idecl.(ind_sort))
        (tInd ind u (to_extended_list (params ,,, indices)))));
    [exact local|].
  unfold scope, PCUICEmptySignature.eliminator_context,
    PCUICEmptySignature.argument_context.
  fold params indices.
  rw PCUICLiftSubst.lift_context_snoc Nat.add_0_r.
  unfold PCUICEmptySignature.motive_context, count.
  now rw List.length_rev mapi_length.
Qed.


(** A canonical predicate cache has the declaration's binder names. *)
Lemma canonical_predicate_wellformed ind mib idecl params indices u s result :
  #|params| = mib.(ind_npars) ->
  wf_predicate mib idecl
    (mk_predicate params indices s u (ind_predicate_context ind mib idecl) result).
Proof.
  intro count. unfold wf_predicate, wf_predicate_gen. cbn. split; [exact count|].
  change (Forall2 (fun na decl => eq_binder_annot na decl.(decl_name))
    ((idecl_binder idecl).(decl_name) ::
      forget_types (expand_lets_ctx mib.(ind_params) idecl.(ind_indices)))
    (idecl_binder idecl :: idecl.(ind_indices))).
  rw observer_expand_lets_context_names. constructor; [reflexivity|].
  unfold forget_types. induction idecl.(ind_indices); constructor; auto; reflexivity.
Qed.


(** The generated match uses the selected motive on its own binders.
    Instantiating that predicate produces the eliminator's declared result. *)
(** Type the match in the complete eliminator context. The application
    proof also uses this judgment to contract the surrounding telescope. *)
Lemma target_expansion_body_typed Γ ind mib idecl u s q :
  PCUICLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
  empty_positivity_checker Σ ind.(inductive_mind) mib = true ->
  idecl.(ind_ctors) = [] ->
  isCoFinite mib.(ind_finite) = false ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  typing Σ Γ (PCUICEmptySignature.eliminator_type ind mib idecl u s) (tSort q) ->
  let ctx := PCUICEmptySignature.eliminator_context ind mib idecl u s in
  let result := PCUICEmptySignature.result_type ind mib idecl u s in
  ∑ body,
    translate_empty_eliminator Σ ind u s =
      Some (it_mkLambda_or_LetIn ctx result s body) ×
    typing Σ (Γ ,,, ctx) body result ×
    typing Σ (Γ ,,, ctx) result (tSort s).
Proof.
  intros found empty constructors finite instance allowed signature_typed ctx result.
  pose proof (PCUICLookup.lookup_inductive_declared_gen found) as declared_gen.
  pose proof (declared_inductive_from_gen declared_gen) as declared.
  set (scope := Γ ,,, ctx).
  set (arguments := PCUICEmptySignature.argument_context ind mib idecl u).
  set (params := to_extended_list_k (subst_instance u mib.(ind_params))
    (#|arguments| + #|mib.(ind_bodies)|)).
  set (indices := to_extended_list_k (subst_instance u idecl.(ind_indices)) 1).
  set (cache := ind_predicate_context ind mib idecl).
  set (p := mk_predicate params indices s u cache
    (PCUICEmptySignature.apply_motive ind mib idecl u s
      (#|cache| + #|arguments|) (to_extended_list cache))).
  set (ci := mk_case_info ind mib.(ind_npars) (relevance_of_sort s)).
  set (predctx := case_predicate_context ci.(ci_ind) mib idecl p).
  assert (local_formed : wf_local Σ scope).
  { unfold scope, ctx. eapply it_mkProd_or_LetIn_wf_local.
    exact signature_typed. }
  assert (result_typed : typing Σ scope result (tSort s)).
  { exact (result_type_sorted Γ ind mib idecl u s (proj2 declared_gen) local_formed). }
  assert (scrutinee_typed : typing Σ scope (tRel 0) (tInd ind u (params ++ indices))).
  { exact (structural_variable_typed Γ ind mib idecl u s local_formed). }
  assert (count : #|params| = mib.(ind_npars)).
  { unfold params. rw to_extended_list_k_length context_assumptions_subst_instance.
    exact (onNpars (on_declared_inductive declared).1). }
  pose proof (declared_observer_inductive_walk declared scrutinee_typed) as all_arguments.
  assert (parameters : ctx_inst (typing Σ) scope params
    (List.rev (subst_instance u mib.(ind_params)))).
  { unfold ind_telescope in all_arguments.
    rw subst_instance_app_ctx /app_context rev_app_distr in all_arguments.
    destruct (ctx_inst_app_inv all_arguments) as [parameter_arguments _].
    now rw context_assumptions_rev context_assumptions_subst_instance
      (onNpars (on_declared_inductive declared).1) -count
      firstn_app_left in parameter_arguments. }
  assert (cache_exact : eq_context_upto_names p.(pcontext)
    (ind_predicate_context ci.(ci_ind) mib idecl)) by reflexivity.
  assert (motive_typed : typing Σ (scope ,,, predctx) p.(preturn) (tSort s)).
  { unfold predctx. rw (case_predicate_context_eq cache_exact).
    exact (predicate_motive_typed Γ ind mib idecl u s declared instance local_formed parameters). }
  assert (side_conditions : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
    Σ scope ci p s mib idecl indices predctx).
  { constructor; try reflexivity; try assumption.
    - exact (canonical_predicate_wellformed _ _ _ _ _ _ _ _ count).
    - exact (typing_wf_local motive_typed).
    - unfold eta_record. rw constructors. reflexivity. }
  pose proof (case_predicate_ctx_inst (ci := ci) local_formed declared side_conditions scrutinee_typed)
    as predicate_arguments.
  pose proof (ctx_inst_context_subst predicate_arguments) as substitution.
  destruct (empty_case_predicate_arguments ind mib idecl p eq_refl)
    as [predicate_length predicate_values].
  pose proof (empty_case_return_subst ind mib idecl u s predctx _
    substitution predicate_length predicate_values) as substituted.
  pose proof (case_type_beta (ci := ci) declared motive_typed side_conditions scrutinee_typed substitution)
    as computation.
  change (subst0 (ctx_inst_sub predicate_arguments) p.(preturn) = result) in substituted.
  rw substituted in computation.
  assert (case_typed : typing Σ scope (tCase ci p (tRel 0) []) result).
  { eapply type_Conv; [|exact result_typed|exact computation].
    eapply EmptyCaseTyping.empty_case; try eassumption.
    exact (case_type_sorting (ci := ci) declared motive_typed side_conditions scrutinee_typed). }
  exists (tCase ci p (tRel 0) []). split.
  - unfold translate_empty_eliminator. rw found. cbn [bind option_monad].
    destruct mib.(ind_finite); try discriminate;
      cbn; now rw empty allowed.
  - split; assumption.
Qed.

Lemma target_expansion_typed Γ ind mib idecl u s q :
  PCUICLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
  empty_positivity_checker Σ ind.(inductive_mind) mib = true ->
  idecl.(ind_ctors) = [] ->
  isCoFinite mib.(ind_finite) = false ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  typing Σ Γ (PCUICEmptySignature.eliminator_type ind mib idecl u s) (tSort q) ->
  ∑ body, translate_empty_eliminator Σ ind u s = Some body ×
    typing Σ Γ body (PCUICEmptySignature.eliminator_type ind mib idecl u s).
Proof.
  intros found empty constructors finite instance allowed signature_typed.
  destruct (target_expansion_body_typed Γ ind mib idecl u s q found empty
    constructors finite instance allowed signature_typed) as [body [expanded [body_typed result_typed]]].
  eexists. split; [exact expanded|].
  exact (type_annotated_lambda_prod body_typed result_typed).
Qed.

(** Contract a fully supplied canonical telescope, keeping the result type
    at which the caller typed the application. *)
Lemma annotated_beta_telescope_at Γ Δ args body result s T :
  #|args| = context_assumptions Δ ->
  typing Σ (Γ ,,, Δ) body result ->
  typing Σ (Γ ,,, Δ) result (tSort s) ->
  typing Σ Γ
    (mkApps (it_mkLambda_or_LetIn Δ result s body) (app_spine Δ s result args)) T ->
  ∑ values, make_context_subst (List.rev Δ) args [] = Some values ×
    convSpec0 typing Σ Γ
      (mkApps (it_mkLambda_or_LetIn Δ result s body) (app_spine Δ s result args))
      (subst0 values body) T.
Proof.
  intros arity body_typed result_typed applied.
  pose proof (ctx_inst_of_app_spine arity applied) as supplied.
  destruct (annotated_beta_telescope supplied body_typed result_typed)
    as [values [substitution beta]].
  exists values. split; [exact substitution|].
  pose proof (conv_typing wfΣ _ _ _ _ beta).1 as applied_canonical.
  exact (conversion_along_conv_path Γ _ _ _ _
    (typing_unique_path wfΣ _ _ _ _ applied_canonical applied) beta).
Qed.

Local Lemma annotated_lambda_body Γ na sA sB A B body T :
  typing Σ Γ (tLambda na sA sB A B body) T ->
  typing Σ (Γ ,, vass na sA A) body B.
Proof. intros typed. depind typed; eauto. Qed.

(** The innermost result annotation of a typed lambda/let telescope is a
    type of its body in the complete binder context. *)
Lemma typed_telescope_body Γ Δ result s body T :
  typing Σ Γ (it_mkLambda_or_LetIn Δ result s body) T ->
  (Δ = [] -> T = result) ->
  typing Σ (Γ ,,, Δ) body result.
Proof.
  revert Γ T. induction Δ as [|d Δ IHΔ] using rev_ind; intros Γ T.
  - intros typed empty. now rw (empty eq_refl) in typed.
  - destruct d as [na [b|] A sd]; rw it_mkLambda_or_LetIn_app;
      cbn [it_mkLambda_or_LetIn mkLambda_or_LetIn fst snd fold_left decl_body
        decl_name decl_sort decl_type vdef vass] in *;
      intros typed _; rw app_context_assoc;
      apply IHΔ with (T := (it_type_of_lambda_or_LetIn Δ (result,s)).1).
    + exact (annotated_let_body typed).2.
    + intros ->. reflexivity.
    + exact (annotated_lambda_body _ _ _ _ _ _ _ _ typed).
    + intros ->. reflexivity.
Qed.

Local Lemma subst_lift_context_remove_prefix prefix parameters k Δ :
  subst_context (prefix ++ parameters) k (lift_context (k + #|prefix|) 0 Δ) =
  lift_context k 0 (subst_context parameters 0 Δ).
Proof.
  unfold subst_context, lift_context.
  rw !fold_context_k_compose. apply fold_context_k_ext.
  intros depth t. cbn [Basics.compose]. rw !Nat.add_0_r subst_app_simpl.
  replace (depth + k + #|prefix|) with (depth + (k + #|prefix|)) by lia.
  rw -(commut_lift_subst_rec t parameters (k + #|prefix|) depth depth ltac:(lia)).
  replace (k + #|prefix|) with (#|prefix| + k) by lia.
  apply simpl_subst_rec; lia.
Qed.

Local Lemma subst_app_spine_under values k Δ s T head args :
  subst values k (mkApps head (app_spine Δ s T args)) =
  mkApps (subst values k head)
    (app_spine (subst_context values k Δ) s (subst values (#|Δ| + k) T)
      (map (subst values k) args)).
Proof.
  rw !subst_inst' inst_mkApps inst_app_spine -subst_context_inst_context.
  now rw -Upn_Upn -subst_inst'.
Qed.

(** Fully applying a one-component eliminator substitutes the supplied motive
    into the return clause, leaving the predicate's own arguments bound. *)
Lemma substitute_empty_return ind mib idecl u s cache motive args parameters :
  mib.(ind_bodies) = [idecl] ->
  ind.(inductive_ind) = 0 ->
  #|args| = #|PCUICEmptySignature.argument_context ind mib idecl u| ->
  let Δ := PCUICEmptySignature.argument_context ind mib idecl u in
  let k := #|cache| in
  subst (args ++ motive :: parameters) k
    (PCUICEmptySignature.apply_motive ind mib idecl u s
      (k + #|Δ|) (to_extended_list cache)) =
  mkApps (lift0 k motive)
    (app_spine (lift_context k 0 (subst_context parameters 0 Δ))
      (Sort.super s) (tSort s) (to_extended_list cache)).
Proof.
  intros singleton focused size Δ k.
  unfold PCUICEmptySignature.apply_motive. fold Δ. rw singleton focused.
  cbn [length Nat.sub].
  pose proof (size : #|args| = #|Δ|) as count.
  assert (removed : k + #|Δ| + 1 = k + #|args ++ [motive]|).
  { now rw length_app count Nat.add_assoc. }
  replace (args ++ motive :: parameters) with ((args ++ [motive]) ++ parameters)
    by now rw -app_assoc.
  rw subst_app_spine_under removed subst_lift_context_remove_prefix.
  assert (selected : nth_error ((args ++ [motive]) ++ parameters) #|Δ| = Some motive).
  { rw -app_assoc nth_error_app2; rw count ?Nat.sub_diag; try reflexivity; lia. }
  rw Nat.add_0_r (subst_rel_eq _ _ _ _ _ selected eq_refl).
  cbn [subst].
  f_equal. f_equal.
  rw -{2}(map_id (to_extended_list cache)).
  apply map_ext_in. intros t member.
  apply subst_closedn.
  exact (proj1 (forallb_forall _ _) (closedn_to_extended_list cache) _ member).
Qed.

(** Split a fully supplied eliminator substitution at the motive binder. *)
Lemma split_empty_eliminator_substitution Δ params na sd P pars motive arguments values :
  #|pars| = context_assumptions params ->
  context_subst (Δ ++ vass na sd P :: params) (pars ++ motive :: arguments) values ->
  ∑ inner outer,
    values = inner ++ motive :: outer × #|inner| = #|Δ| ×
    context_subst params pars outer ×
    context_subst (subst_context (motive :: outer) 0 Δ) arguments inner.
Proof.
  intros count substitution.
  pose proof (context_subst_app substitution) as [inner outer].
  assert (cut : context_assumptions (vass na sd P :: params) = #|pars ++ [motive]|).
  { cbn [context_assumptions vass decl_body].
    rw length_app count Nat.add_comm. reflexivity. }
  assert (packed : pars ++ motive :: arguments = (pars ++ [motive]) ++ arguments)
    by now rw -app_assoc.
  rw cut packed (firstn_app_left _ _ _ eq_refl) in outer.
  rw cut packed (skipn_all_app_eq _ _ _ eq_refl) in inner.
  pose proof (firstn_skipn #|Δ| values) as split_values.
  pose proof (context_subst_length inner) as inner_count.
  rw subst_context_length in inner_count.
  dependent destruction outer.
  match goal with
  | H : (_ ++ [_]) = (_ ++ [_]) |- _ => apply app_inj_tail in H as [-> ->]
  end.
  exists (firstn #|Δ| values), s. split; [now symmetry|].
  split; [now symmetry|]. now split.
Qed.

Local Lemma substitute_parameter_variables prefix suffix parameters :
  map (subst0 (prefix ++ suffix)) (to_extended_list_k parameters #|prefix|) =
  map (subst0 suffix) (to_extended_list parameters).
Proof.
  unfold to_extended_list at 1.
  rw -(Nat.add_0_r #|prefix|) lift_to_extended_list_k ?Nat.add_0_r map_map.
  apply map_ext. intro t. unfold Basics.compose.
  rw subst_app_simpl Nat.add_0_l.
  rw -(commut_lift_subst_rec t suffix #|prefix| 0 0 (Nat.le_refl _)).
  now rw (simpl_subst_k _ _ 0 _ eq_refl).
Qed.

Local Lemma substitute_focused_variables prefix suffix Δ :
  #|prefix| = #|Δ| ->
  map (subst0 (prefix ++ suffix)) (to_extended_list Δ) =
  map (subst0 prefix) (to_extended_list Δ).
Proof.
  intro size. unfold to_extended_list.
  transitivity (map (subst0 prefix ∘ subst suffix #|prefix|) (to_extended_list_k Δ 0)).
  { apply map_ext. intro t. apply subst_app_simpl. }
  assert (bound : #|Δ| + 0 <= #|prefix|) by now rw size Nat.add_0_r.
  now rw -map_map (map_subst_to_extended_list_k_lt suffix Δ 0 #|prefix| bound).
Qed.

(** Read the explicit parameters, indices and scrutinee of the expanded case
    after substituting all the eliminator arguments. *)
Lemma substituted_empty_case_arguments Δ params na sd A motive_name motive_sort motive_type
    pars motive indices scrutinee values :
  let raw_arguments := vass na sd A :: Δ in
  #|pars| = context_assumptions params ->
  context_subst (lift_context 1 0 raw_arguments ++
    vass motive_name motive_sort motive_type :: params)
    (pars ++ motive :: indices ++ [scrutinee]) values ->
  ∑ inner outer,
    values = inner ++ motive :: outer × #|inner| = #|raw_arguments| ×
    context_subst params pars outer ×
    map (subst0 values) (to_extended_list_k params (#|raw_arguments| + 1)) = pars ×
    map (subst0 values) (to_extended_list_k Δ 1) = indices ×
    subst0 values (tRel 0) = scrutinee.
Proof.
  intros raw_arguments param_count substitution.
  destruct (split_empty_eliminator_substitution _ _ _ _ _ _ _ _ _ param_count substitution)
    as [inner [outer [-> [inner_count [parameters focused]]]]].
  rw lift_context_length in inner_count.
  exists inner, outer. split; [reflexivity|]. split; [exact inner_count|].
  split; [exact parameters|]. split.
  - replace (inner ++ motive :: outer) with ((inner ++ [motive]) ++ outer)
      by now rw -app_assoc.
    replace (#|raw_arguments| + 1) with #|inner ++ [motive]|
      by now rw length_app inner_count.
    rw substitute_parameter_variables.
    exact (context_subst_subst_to_extended_list_k parameters).
  - pose proof (context_subst_subst_to_extended_list_k focused) as applications.
    change (to_extended_list_k _ 0) with
      (to_extended_list (subst_context (motive :: outer) 0 (lift_context 1 0 raw_arguments))) in applications.
    rw /to_extended_list to_extended_list_k_subst in applications.
    change (map (subst0 inner) (to_extended_list (lift_context 1 0 raw_arguments)) =
      indices ++ [scrutinee]) in applications.
    rw to_extended_list_lift /raw_arguments /to_extended_list in applications.
    rw to_extended_list_k_cons in applications. cbn [decl_body vass] in applications.
    rw map_app in applications. cbn [map] in applications.
    apply app_inj_tail in applications as [index_values scrutinee_value].
    pose proof (substitute_focused_variables inner (motive :: outer) raw_arguments inner_count) as fixed.
    unfold raw_arguments, to_extended_list in fixed. rw !to_extended_list_k_cons in fixed.
    cbn [decl_body vass] in fixed. rw !map_app in fixed.
    apply app_inj_tail in fixed as [index_unchanged scrutinee_unchanged].
    split; congruence.
Qed.

(** Renaming well-formed declarations preserves their relevance, which is
    fixed by the declaration's stored sort. *)
Lemma wf_local_set_binder_names Γ Γ' Δ names :
  #|names| = #|Δ| ->
  wf_local Σ (Γ ,,, Δ) ->
  wf_local Σ (Γ' ,,, map2 set_binder_name names Δ) ->
  eq_context_upto_names Δ (map2 set_binder_name names Δ).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in names |- *;
    destruct names as [|renamed names]; try discriminate.
  - constructor.
  - intros count left right.
    destruct (All_local_env_tip left) as [left_tail [_ [sq [_ [[eq_sort_l rel_l]]]]]].
    destruct (All_local_env_tip right) as [right_tail [_ [sr [_ [[eq_sort_r rel_r]]]]]].
    cbn in eq_sort_l, eq_sort_r, rel_l, rel_r. subst sq sr.
    constructor; [constructor; unfold eq_binder_annot; congruence|].
    apply (ih names); [now inversion count|exact left_tail|exact right_tail].
  - intros count left right.
    destruct (All_local_env_tip left) as [left_tail [_ [sq [_ [[eq_sort_l rel_l]]]]]].
    destruct (All_local_env_tip right) as [right_tail [_ [sr [_ [[eq_sort_r rel_r]]]]]].
    cbn in eq_sort_l, eq_sort_r, rel_l, rel_r. subst sq sr.
    constructor; [constructor; unfold eq_binder_annot; congruence|].
    apply (ih names); [now inversion count|exact left_tail|exact right_tail].
Qed.

(** Compare empty matches whose only difference is conversion in the return
    clause. Rebuild the right case at the shared result type. *)
Lemma empty_case_convert_return Γ ci p c T replacement :
  typing Σ Γ (tCase ci p c []) T ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p)
    p.(preturn) replacement (tSort p.(psort)) ->
  convSpec0 typing Σ Γ (tCase ci p c [])
    (tCase ci (mk_predicate p.(pparams) p.(pindices) p.(psort) p.(puinst)
      p.(pcontext) replacement) c []) T.
Proof.
  intros typed returns.
  destruct (inversion_tCase typed) as
    [mib [idecl [indices [ps [declared [left_return [scrutinee [side [branches result]]]]]]]]].
  set (p' := mk_predicate p.(pparams) p.(pindices) p.(psort) p.(puinst)
    p.(pcontext) replacement).
  assert (same_sort : p.(psort) = ps) by (destruct side; assumption).
  subst ps.
  assert (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mib idecl))
    by (destruct side; assumption).
  set (Δ := case_predicate_context ci.(ci_ind) mib idecl p) in *.
  assert (right_context : case_predicate_context ci.(ci_ind) mib idecl p' = Δ) by reflexivity.
  assert (right_side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p'
    p.(psort) mib idecl indices Δ).
  { destruct side. constructor; assumption. }
  assert (right_branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p'
    p.(psort) mib idecl (case_motive Δ p') []).
  { destruct branches. constructor; [assumption|].
    destruct idecl.(ind_ctors); [constructor|inversion brs_ty]. }
  pose proof (case_predicate_context_eq cache) as cache_context.
  fold Δ in cache_context. rw -cache_context in returns.
  pose proof (conv_typing wfΣ _ _ _ _ returns).2 as right_return.
  pose proof (typing_wf_local typed) as local.
  pose proof (case_predicate_ctx_inst (ci := ci) local declared side scrutinee) as supplied.
  pose proof (ctx_inst_context_subst supplied) as substitution.
  pose proof (ctx_inst_subslet (typing_wf_local left_return) supplied) as subst_typed.
  pose proof (substitution_convSpec0_0 subst_typed (typing_wf_local left_return) returns) as applied_returns.
  pose proof (case_type_beta (ci := ci) declared left_return side scrutinee substitution) as beta_l.
  pose proof (case_type_beta (ci := ci) (p := p') declared right_return right_side scrutinee substitution)
    as beta_r.
  assert (right_result : typing Σ Γ (case_type Δ p' indices c) (tSort p.(psort))).
  { exact (conv_typing wfΣ _ _ _ _ beta_r).1. }
  assert (results : convSpec0 typing Σ Γ (case_type Δ p' indices c)
    (case_type Δ p indices c) (tSort p.(psort))).
  { pose proof (wf_local_closed_context local) as closed.
    eapply conv_Trans; [exact closed|exact beta_r|].
    apply conv_Sym. eapply conv_Trans; [exact closed|exact beta_l|exact applied_returns]. }
  assert (right_typed : typing Σ Γ (tCase ci p' c []) (case_type Δ p indices c)).
  { eapply type_Conv; [|exact result|exact results].
    exact (type_Case Σ Γ ci p' c [] indices p.(psort) mib idecl declared
      right_return scrutinee right_side right_branches right_result). }
  assert (predicates : conv_predicate (fun Δ t u A => convSpec0 typing Σ Δ t u A)
    (eq_universe Σ) Γ p p' (List.rev (ind_telescope mib idecl p.(puinst))) p.(psort)).
  { split.
    - destruct side. cbn [p']. subst indices. exact (conv_ctx_inst_refl ind_inst).
    - split.
      + constructor. apply cmp_universe_instance_refl. now apply eq_universe_refl.
      + split; [reflexivity|]. now rw -cache_context. }
  assert (comparison : convSpec0 typing Σ Γ (tCase ci p c [])
    (tCase ci p' c []) (case_type Δ p indices c)).
  { eapply conv_Case with (typs := []) (indices' := indices);
      rw ?right_context; try eassumption.
    - now apply eq_sort_refl.
    - apply conv_Refl. exact scrutinee.
    - constructor. }
  pose proof (conv_typing wfΣ _ _ _ _ comparison).1 as canonical.
  exact (conversion_along_conv_path Γ _ _ _ _
    (typing_unique_path wfΣ _ _ _ _ canonical typed) comparison).
Qed.

(** Reduce the two motives inside the return clauses so their cases are
    related by the PCUIC case-lift rule. *)
Lemma empty_case_lifted_return Γ ci p c s' raised T return_type :
  let p' := mk_predicate p.(pparams) p.(pindices) s' p.(puinst) p.(pcontext) raised in
  typing Σ Γ (tCase ci p c []) T ->
  typing Σ Γ (tCase ci p' c []) T ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p)
    p.(preturn) return_type (tSort p.(psort)) ->
  convSpec0 typing Σ (Γ ,,, inst_case_predicate_context p')
    raised (tUp p.(psort) s' return_type) (tSort s') ->
  wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) p.(psort) s' ->
  convSpec0 typing Σ Γ (tCase ci p' c []) (tCase ci p c []) T.
Proof.
  intros p' left_typed right_typed left_return right_return sort_ordering sort_comparison.
  pose proof (empty_case_convert_return _ _ _ _ _ _ left_typed left_return) as lower.
  pose proof (empty_case_convert_return _ _ _ _ _ _ right_typed right_return) as upper.
  pose proof (wf_local_closed_context (typing_wf_local left_typed)) as closed.
  eapply conv_Trans; [exact closed|exact upper|].
  eapply conv_Trans; [exact closed| |exact (conv_Sym _ _ _ _ _ _ lower)].
  pose proof (conv_typing wfΣ _ _ _ _ lower).2 as lowered_typed.
  pose proof (conv_typing wfΣ _ _ _ _ upper).2 as raised_typed.
  set (normalized := mk_predicate p.(pparams) p.(pindices) p.(psort)
    p.(puinst) p.(pcontext) return_type) in *.
  change (convSpec0 typing Σ Γ (tCase ci (lift_predicate normalized s') c [])
    (tCase ci normalized c []) T).
  eapply conv_case_up; eassumption.
Qed.

(** Contract a complete canonical application of the expansion to the
    corresponding match, retaining the typing of the original application. *)
Lemma target_empty_application_beta Γ ind mib idecl u s params motive indices scrutinee body T :
  let uniform := subst_instance u mib.(ind_params) in
  let arguments := PCUICEmptySignature.argument_context ind mib idecl u in
  let context := PCUICEmptySignature.eliminator_context ind mib idecl u s in
  let result := PCUICEmptySignature.result_type ind mib idecl u s in
  let values := params ++ [motive] ++ indices ++ [scrutinee] in
  let application := mkApps body (app_spine context s result values) in
  let cache := ind_predicate_context ind mib idecl in
  let ci := mk_case_info ind mib.(ind_npars) (relevance_of_sort s) in
  PCUICLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
  mib.(ind_bodies) = [idecl] ->
  #|params| = context_assumptions mib.(ind_params) ->
  #|indices| = context_assumptions idecl.(ind_indices) ->
  translate_empty_eliminator Σ ind u s = Some body ->
  typing Σ Γ application T ->
  ∑ parameter_walk : ctx_inst (typing Σ) Γ params (List.rev uniform),
    let supplied_arguments := subst_context (ctx_inst_sub parameter_walk) 0 arguments in
    let preturn := mkApps (lift0 #|cache| motive)
      (app_spine (lift_context #|cache| 0 supplied_arguments) (Sort.super s) (tSort s)
        (to_extended_list cache)) in
    consistent_instance_ext Σ mib.(ind_universes) u ×
    convSpec0 typing Σ Γ application
      (tCase ci (mk_predicate params indices s u cache preturn) scrutinee []) T.
Proof.
  intros uniform arguments context result values application cache ci selected singleton
    params_count indices_count expanded typed.
  pose proof (PCUICLookup.lookup_inductive_declared_gen selected) as declared_gen.
  pose proof (declared_inductive_from_gen declared_gen) as declared.
  pose proof (proj2 declared) as selected_index.
  assert (focus : ind.(inductive_ind) = 0).
  { rw singleton in selected_index. now destruct ind.(inductive_ind) as [|[|i]]. }
  pose proof expanded as definition.
  unfold translate_empty_eliminator in definition. rw selected in definition.
  cbn [bind option_monad] in definition.
  set (original := tCase ci
    (mk_predicate (to_extended_list_k uniform (#|arguments| + 1))
      (to_extended_list_k (subst_instance u idecl.(ind_indices)) 1) s u cache
      (PCUICEmptySignature.apply_motive ind mib idecl u s (#|cache| + #|arguments|)
        (to_extended_list cache))) (tRel 0) []).
  assert (original_wrapped : body = it_mkLambda_or_LetIn context result s original).
  { destruct mib.(ind_finite); cbn [andb] in definition; try discriminate.
    all: destruct (empty_positivity_checker Σ ind.(inductive_mind) mib),
      (is_allowed_ind_elimination idecl.(ind_kelim) s); cbn in definition; try discriminate.
    all: injection definition as <-; rewrite singleton; reflexivity. }
  unfold application in typed |- *. rw original_wrapped in typed |- *.
  assert (nonempty : context <> []).
  { unfold context, PCUICEmptySignature.eliminator_context, arguments,
      PCUICEmptySignature.argument_context.
    rw PCUICLiftSubst.lift_context_snoc Nat.add_0_r. discriminate. }
  destruct (annotated_mkApps_head typed) as [U head_typed].
  pose proof (typed_telescope_body _ _ _ _ _ _ head_typed ltac:(contradiction)) as case_typed.
  pose proof (result_type_sorted Γ ind mib idecl u s selected_index
    (typing_wf_local case_typed)) as result_typed.
  fold context result in result_typed.
  assert (instance : consistent_instance_ext Σ mib.(ind_universes) u).
  { unfold original in case_typed.
    destruct (inversion_tCase case_typed) as
      [mib' [idecl' [indices' [ps [declared' [_ [_ [side [_ _]]]]]]]]].
    pose proof (declared_inductive_to_gen (wfΣ := wfΣ) declared') as declared_gen'.
    destruct (declared_inductive_inj declared_gen declared_gen') as [-> ->].
    destruct side. exact cons. }
  assert (arity : #|values| = context_assumptions context).
  { unfold values, context.
    rw EmptySignatureClosed.eliminator_context_assumptions singleton !length_app
      params_count indices_count. cbn [length]. lia. }
  pose proof (ctx_inst_of_app_spine arity typed) as supplied.
  destruct (annotated_beta_telescope_at Γ context values original result s T arity
    case_typed result_typed typed) as [substitution [made beta]].
  apply make_context_subst_spec in made. rw List.rev_involutive in made.
  set (motive_decl := vass (mkBindAnn (nNamed "P") Relevant)
    (it_sort_of_prod arguments (Sort.super s))
    (it_mkProd_or_LetIn arguments (Sort.super s) (tSort s))).
  assert (context_shape : context = lift_context 1 0 arguments ++ motive_decl :: uniform).
  { unfold context, PCUICEmptySignature.eliminator_context, PCUICEmptySignature.motive_context.
    rw singleton. destruct ind as [kn i]. cbn in focus. subst i.
    cbn. rw lift0_context. reflexivity. }
  assert (uniform_count : #|params| = context_assumptions uniform).
  { unfold uniform. now rw context_assumptions_subst_instance. }
  rw context_shape in made, supplied.
  assert (reassoc : (lift_context 1 0 arguments ++ motive_decl :: uniform) =
    (lift_context 1 0 arguments ++ [motive_decl]) ++ uniform) by now rw -app_assoc.
  rw reassoc List.rev_app_distr in supplied.
  destruct (ctx_inst_app_inv supplied) as [parameters _].
  assert (cut : #|params| = context_assumptions (List.rev uniform))
    by now rw context_assumptions_rev.
  unfold values in parameters. rw (firstn_app_left _ params _ (eq_sym cut)) in parameters.
  unfold values in made.
  change (context_subst (lift_context 1 0 arguments ++ motive_decl :: uniform)
    (params ++ motive :: indices ++ [scrutinee]) substitution) in made.
  unfold arguments, PCUICEmptySignature.argument_context, motive_decl in made.
  destruct (substituted_empty_case_arguments _ _ _ _ _ _ _ _ _ _ _ _ _
    uniform_count made) as [inner [outer [sub_eq [inner_count [outer_values
      [param_values [index_values scrutinee_value]]]]]]].
  pose proof (context_subst_fun outer_values (ctx_inst_context_subst parameters)) as outer_eq.
  exists parameters. split; [exact instance|].
  change (map (subst0 substitution) (to_extended_list_k uniform (#|arguments| + 1)) = params)
    in param_values.
  match type of beta with
  | convSpec0 _ _ _ ?application' _ _ =>
    change (convSpec0 typing Σ Γ application'
      (tCase ci (mk_predicate
        (map (subst0 substitution) (to_extended_list_k uniform (#|arguments| + 1)))
        (map (subst0 substitution) (to_extended_list_k (subst_instance u idecl.(ind_indices)) 1))
        s u cache
        (subst substitution (#|cache| + 0) (PCUICEmptySignature.apply_motive ind mib idecl u s
          (#|cache| + #|arguments|) (to_extended_list cache))))
        (subst0 substitution (tRel 0)) []) T) in beta
  end.
  rw Nat.add_0_r param_values index_values scrutinee_value in beta.
  rw sub_eq (substitute_empty_return _ _ _ _ _ _ _ _ _ singleton focus inner_count)
    outer_eq in beta.
  exact beta.
Qed.

End Typing.
End DependentEmptyCaseTyping.


Module EmptyExpansionUniverses.
Import PCUICAst PCUICEnvironment EmptySignatureClosed.

(** Instance substitution acts on the argument telescope and leaves its
    variable spine unchanged. *)
Lemma argument_context_universes ind mib idecl u v :
  subst_instance v (PCUICEmptySignature.argument_context ind mib idecl u) =
  PCUICEmptySignature.argument_context ind mib idecl (subst_instance_instance v u).
Proof.
  unfold PCUICEmptySignature.argument_context.
  rw subst_instance_context_cons subst_instance_two_context.
  f_equal.
  change
    (vass (mkBindAnn (nNamed "x") idecl.(ind_relevance))
      (subst_instance_sort v (subst_instance_sort u idecl.(ind_sort)))
      (tInd ind (subst_instance_instance v u)
        (map (subst_instance v)
          (to_extended_list (subst_instance u mib.(ind_params) ,,,
            subst_instance u idecl.(ind_indices))))) = vass (mkBindAnn (nNamed "x") idecl.(ind_relevance))
      (subst_instance_sort (subst_instance_instance v u) idecl.(ind_sort))
      (tInd ind (subst_instance_instance v u)
        (to_extended_list (subst_instance (subst_instance_instance v u) mib.(ind_params) ,,,
          subst_instance (subst_instance_instance v u) idecl.(ind_indices))))).
  rw subst_instance_univ_two. do 2 f_equal.
  rw PCUICUnivSubstitutionConv.subst_instance_to_extended_list
    !to_extended_list_subst_instance.
  now rw -!subst_instance_app_ctx !to_extended_list_subst_instance.
Qed.

(** Motive binders are stable under instantiation, including their stored sorts. *)
Lemma motive_context_universes ind mib u s v :
  subst_instance v (PCUICEmptySignature.motive_context ind mib u s) =
  PCUICEmptySignature.motive_context ind mib
    (subst_instance_instance v u) (subst_instance_sort v s).
Proof.
  unfold PCUICEmptySignature.motive_context.
  rw -rev_subst_instance.
  unfold subst_instance at 1.
  unfold subst_instance_context, map_context_su. rw map_mapi. f_equal. apply mapi_ext. intros i idecl.
  unfold subst_instance_decl, map_decl_su. cbn [vass decl_name decl_body decl_sort decl_type].
  rw PCUICUnivSubstitutionConv.subst_instance_it_sort_of_prod
    PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn
    subst_instance_lift_context argument_context_universes.
  replace (subst_instance v (Sort.super s)) with (Sort.super (subst_instance_sort v s))
    by (symmetry; apply subst_instance_univ_super).
  reflexivity.
Qed.

Lemma eliminator_context_universes ind mib idecl u s v :
  subst_instance v (PCUICEmptySignature.eliminator_context ind mib idecl u s) =
  PCUICEmptySignature.eliminator_context ind mib idecl
    (subst_instance_instance v u) (subst_instance_sort v s).
Proof.
  unfold PCUICEmptySignature.eliminator_context.
  rw !subst_instance_app_ctx subst_instance_lift_context argument_context_universes
    motive_context_universes subst_instance_two_context.
  now rw !motive_context_length.
Qed.

Lemma argument_context_length ind mib idecl u v :
  #|PCUICEmptySignature.argument_context ind mib idecl u| =
  #|PCUICEmptySignature.argument_context ind mib idecl (subst_instance_instance v u)|.
Proof. now rw -argument_context_universes subst_instance_length. Qed.

Lemma apply_motive_universes ind mib idecl u s v depth values :
  subst_instance v (PCUICEmptySignature.apply_motive ind mib idecl u s depth values) =
  PCUICEmptySignature.apply_motive ind mib idecl (subst_instance_instance v u)
    (subst_instance_sort v s) depth (subst_instance v values).
Proof.
  unfold PCUICEmptySignature.apply_motive.
  rw PCUICUnivSubst.subst_instance_mkApps.
  change (mkApps (tRel (depth + (#|mib.(ind_bodies)| - S ind.(inductive_ind)))) (subst_instance v (app_spine
    (lift_context (depth + #|mib.(ind_bodies)|) 0
      (PCUICEmptySignature.argument_context ind mib idecl u))
    (Sort.super s) (tSort s) values)) =
    mkApps (tRel (depth + (#|mib.(ind_bodies)| - S ind.(inductive_ind))))
      (app_spine (lift_context (depth + #|mib.(ind_bodies)|) 0
        (PCUICEmptySignature.argument_context ind mib idecl (subst_instance_instance v u)))
        (Sort.super (subst_instance_sort v s)) (tSort (subst_instance_sort v s))
        (subst_instance v values))).
  rw PCUICUnivSubstitutionConv.subst_instance_app_spine
    subst_instance_lift_context argument_context_universes.
  replace (subst_instance v (Sort.super s)) with (Sort.super (subst_instance_sort v s))
    by (symmetry; apply subst_instance_univ_super).
  reflexivity.
Qed.

Lemma extended_variables_universes v (ctx : context) :
  subst_instance v (to_extended_list ctx) = to_extended_list ctx.
Proof.
  change (map (subst_instance v) (to_extended_list ctx) = to_extended_list ctx).
  now rw PCUICUnivSubstitutionConv.subst_instance_to_extended_list to_extended_list_subst_instance.
Qed.

Lemma result_type_universes ind mib idecl u s v :
  subst_instance v (PCUICEmptySignature.result_type ind mib idecl u s) =
  PCUICEmptySignature.result_type ind mib idecl (subst_instance_instance v u)
    (subst_instance_sort v s).
Proof.
  unfold PCUICEmptySignature.result_type.
  rw apply_motive_universes extended_variables_universes
    -argument_context_universes to_extended_list_subst_instance.
  now rw subst_instance_length.
Qed.

(** Universe naturality covers both the motive telescope and the annotated
    motive applications, including the application under the case binders. *)
Lemma target_expansion_universes Σ ind u s v :
  translate_empty_eliminator Σ ind (subst_instance_instance v u) (subst_instance_sort v s) =
  option_map (subst_instance_constr v) (translate_empty_eliminator Σ ind u s).
Proof.
  unfold translate_empty_eliminator.
  destruct (PCUICLookup.lookup_inductive Σ.1 ind) as [[mib idecl]|]; [|reflexivity].
  cbn [bind option_monad].
  assert (allowed :
    is_allowed_ind_elimination idecl.(ind_kelim) (subst_instance_sort v s) =
    is_allowed_ind_elimination idecl.(ind_kelim) s).
  { destruct idecl.(ind_kelim) as [[]|], s; reflexivity. }
  rewrite allowed.
  destruct mib.(ind_finite); cbn [andb]; try reflexivity;
    destruct (empty_positivity_checker Σ ind.(inductive_mind) mib);
    destruct (is_allowed_ind_elimination idecl.(ind_kelim) s); try reflexivity.
  all: cbn [andb option_map].
  all: f_equal; symmetry.
  all: erewrite PCUICUnivSubst.subst_instance_it_mkLambda_or_LetIn.
  all: rw eliminator_context_universes result_type_universes.
  all: f_equal.
  all: cbn [subst_instance subst_instance_constr PCUICAst.map_predicate].
  all: unfold PCUICAst.map_predicate.
  all: cbn [PCUICAst.pparams PCUICAst.pindices PCUICAst.pcontext PCUICAst.preturn PCUICAst.psort PCUICAst.puinst].
  all: repeat erewrite apply_motive_universes.
  all: rw !PCUICUnivSubst.map_subst_instance_to_extended_list_k
    ?extended_variables_universes ?subst_instance_length (argument_context_length ind mib idecl u v)
    ?relevance_subst_eq.
  all: rw -subst_instance_two_context !PCUICLiftSubst.map_subst_instance_to_extended_list_k.
  all: reflexivity.
Qed.

End EmptyExpansionUniverses.

From MetaRocq.PCUIC Require Import PCUICAlphaCase PCUICInduction.

Module EmptyExpansionComparison.
Import PCUICAst PCUICEnvironment EmptySignatureClosed EmptyExpansionUniverses.

(** Pointwise equal universe instances give syntactically equal instantiated
    terms. Cached case and branch contexts are schemas and remain unchanged. *)
Local Lemma eq_term_subst_instance {cf : checker_flags} φ (t : term) u u' :
  cmp_universe_instance (eq_universe φ) u u' ->
  eq_term empty_global_env φ (subst_instance u t) (subst_instance u' t).
Proof.
  intro instances.
  assert (sorts : forall s, eq_sort φ
    (subst_instance_sort u s) (subst_instance_sort u' s)).
  { intro s. now apply compare_sort_instances_agree. }
  assert (universes : forall v, cmp_universe_instance (eq_universe φ)
    (subst_instance_instance u v) (subst_instance_instance u' v)).
  { intro v. eapply subst_equal_inst_inst; [typeclasses eauto|exact instances]. }
  change (eq_term_upto_univ_napp empty_global_env (eq_universe φ)
    (eq_sort φ) 0 (subst_instance u t) (subst_instance u' t)).
  generalize 0 as napp.
  induction t using term_forall_list_ind; intro napp; cbn.
  all: try constructor; eauto.
  all: try reflexivity.
  all: try solve [apply sorts | apply universes].
  all: try solve [eapply All2_map; eapply All_All2; eauto].
  - destruct X as [parameters [indices [context result]]].
    unfold eq_predicate. cbn. repeat split; eauto; try reflexivity; try apply sorts; try apply universes.
    + apply All2_map. eapply All_All2; eauto.
    + apply All2_map. eapply All_All2; eauto.
  - unfold eq_branches, eq_branch. eapply All2_map.
    eapply All_All2; [exact X0|]. intros br [context body]. cbn.
    split; [reflexivity|apply body].
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All_All2; [exact X|]. intros def [ty body]. cbn.
    repeat split; eauto; try reflexivity; apply sorts.
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All_All2; [exact X|]. intros def [ty body]. cbn.
    repeat split; eauto; try reflexivity; apply sorts.
  - destruct p as [? []]; cbn in *; constructor; cbn in *; intuition eauto.
    + now apply eq_universe_instances_agree.
    + apply All2_map. eapply All_All2; eauto.
Qed.

(** Lifting preserves syntactic comparison, including cached binder depths. *)
Local Lemma eq_term_lift {cf : checker_flags} φ n k napp (t t' : term) :
  eq_term_upto_univ_napp empty_global_env (eq_universe φ) (eq_sort φ) napp t t' ->
  eq_term_upto_univ_napp empty_global_env (eq_universe φ) (eq_sort φ) napp
    (lift n k t) (lift n k t').
Proof.
  induction t in t', k, napp |- * using term_forall_list_ind;
    intro compared; inversion compared; subst; cbn; constructor; eauto.
  all: try solve [eapply All2_map; eapply All2_impl'; [eassumption|];
    eapply All_impl; [eassumption|]; eauto].
  all: try solve [rw length_map; assumption].
  - destruct X as [parameters [indices [context result]]].
    destruct X1 as [pars [inds [sorts [instances [contexts returns]]]]].
    unfold eq_predicate. cbn. repeat split; eauto.
    + eapply All2_map. eapply All2_impl'; [exact pars|].
      eapply All_impl; [exact parameters|]. eauto.
    + eapply All2_map. eapply All2_impl'; [exact inds|].
      eapply All_impl; [exact indices|]. eauto.
    + rw (All2_length contexts). now apply result.
  - unfold eq_branches, eq_branch. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X0|].
    intros br [context body] br' [contexts bodies]. cbn.
    split; [exact contexts|]. rw (All2_length contexts). now apply body.
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X|].
    intros def [ty body] def' [types [bodies [rargs [names sorts]]]]. cbn.
    repeat split; eauto. rw (All2_length X0). now apply body.
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X|].
    intros def [ty body] def' [types [bodies [rargs [names sorts]]]]. cbn.
    repeat split; eauto. rw (All2_length X0). now apply body.
  - depelim X0; cbn in X; constructor; cbn in *; intuition eauto.
    eapply All2_map. eapply All2_impl'; [eassumption|].
    eapply All_impl; [eassumption|]. eauto.
Qed.

(** Parallel substitution preserves syntactic comparison when its values are
    compared pairwise. This includes the zeta types threaded by lambda folds. *)
Local Lemma eq_term_subst {cf : checker_flags} φ (values values' : list term) k napp t t' :
  All2 (eq_term empty_global_env φ) values values' ->
  eq_term_upto_univ_napp empty_global_env (eq_universe φ) (eq_sort φ) napp t t' ->
  eq_term_upto_univ_napp empty_global_env (eq_universe φ) (eq_sort φ) napp
    (subst values k t) (subst values' k t').
Proof.
  intros substitutions.
  induction t in t', k, napp |- * using term_forall_list_ind;
    intro compared; inversion compared; subst; cbn.
  1: { destruct (Nat.leb k n); [|constructor].
    destruct (nth_error values (n - k)) as [value|] eqn:found.
    + destruct (All2_nth_error_Some (n - k) value substitutions found) as [value' [found' compared']].
      rw found'. apply eq_term_lift.
      eapply eq_term_upto_univ_empty_impl; try exact compared';
        intros x y same; exact same.
    + assert (found' : nth_error values' (n - k) = None).
      { apply nth_error_None. apply nth_error_None in found.
        now rw -(All2_length substitutions). }
      rw found' (All2_length substitutions). constructor. }
  all: constructor; eauto.
  all: try solve [eapply All2_map; eapply All2_impl'; [eassumption|];
    eapply All_impl; [eassumption|]; eauto].
  all: try solve [rw length_map; assumption].
  - destruct X as [parameters [indices [context result]]].
    destruct X1 as [pars [inds [sorts [instances [contexts returns]]]]].
    unfold eq_predicate. cbn. repeat split; eauto.
    + eapply All2_map. eapply All2_impl'; [exact pars|].
      eapply All_impl; [exact parameters|]. eauto.
    + eapply All2_map. eapply All2_impl'; [exact inds|].
      eapply All_impl; [exact indices|]. eauto.
    + rw (All2_length contexts). now apply result.
  - unfold eq_branches, eq_branch. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X0|].
    intros br [context body] br' [contexts bodies]. cbn.
    split; [exact contexts|]. rw (All2_length contexts). now apply body.
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X|].
    intros def [ty body] def' [types [bodies [rargs [names sorts]]]]. cbn.
    repeat split; eauto. rw (All2_length X0). now apply body.
  - unfold eq_mfixpoint. eapply All2_map.
    eapply All2_impl'; [eassumption|]. eapply All_impl; [exact X|].
    intros def [ty body] def' [types [bodies [rargs [names sorts]]]]. cbn.
    repeat split; eauto. rw (All2_length X0). now apply body.
  - depelim X0; cbn in X; constructor; cbn in *; intuition eauto.
    eapply All2_map. eapply All2_impl'; [eassumption|].
    eapply All_impl; [eassumption|]. eauto.
Qed.

(** Unlike declaration comparison at a fixed recorded sort, this raw relation
    allows universe-equivalent sort annotations in a generated telescope. *)
Local Definition eq_decl_upto_universes {cf : checker_flags} φ
    (decl decl' : context_decl) : Type :=
  eq_binder_annot decl.(decl_name) decl'.(decl_name) ×
  eq_sort φ decl.(decl_sort) decl'.(decl_sort) ×
  rel_option (eq_term empty_global_env φ) decl.(decl_body) decl'.(decl_body) ×
  eq_term empty_global_env φ decl.(decl_type) decl'.(decl_type).

(** Product sort annotations follow comparison of their domain and codomain. *)
Local Lemma eq_sort_product {cf : checker_flags} φ sA sA' sB sB' :
  eq_sort φ sA sA' -> eq_sort φ sB sB' ->
  eq_sort φ (Sort.sort_of_product sA sB) (Sort.sort_of_product sA' sB').
Proof.
  intros domains codomains. apply leq_sort_antisym; apply leq_sort_product_mon;
    apply eq_leq_sort; auto; now symmetry.
Qed.

(** Abstracting universe-equivalent declarations preserves comparison of the
    body and of its threaded type, including zeta substitution at let binders. *)
Local Lemma eq_term_it_mkLambda_or_LetIn {cf : checker_flags} φ ctx ctx' T T' s s' t t' :
  All2 (eq_decl_upto_universes φ) ctx ctx' ->
  eq_term empty_global_env φ T T' -> eq_sort φ s s' ->
  eq_term empty_global_env φ t t' ->
  eq_term empty_global_env φ
    (it_mkLambda_or_LetIn ctx T s t) (it_mkLambda_or_LetIn ctx' T' s' t').
Proof.
  intro contexts.
  induction contexts in T, T', s, s', t, t' |- *; intros types sorts bodies.
  - exact bodies.
  - destruct r as [names [decl_sorts [values decl_types]]].
    unfold it_mkLambda_or_LetIn in *. cbn.
    destruct x as [na [value|] A sA], y as [na' [value'|] A' sA'];
      cbn in *; inversion values; subst; cbn.
    + eapply IHcontexts; [|exact sorts|].
      * apply eq_term_subst; [constructor; [assumption|constructor]|exact types].
      * constructor; assumption.
    + eapply IHcontexts.
      * constructor; assumption.
      * now apply eq_sort_product.
      * constructor; assumption.
Qed.

(** Universe substitution preserves each declaration's shape while comparing
    its instantiated body, type, and recorded sort. *)
Local Lemma eq_context_subst_instance {cf : checker_flags} φ ctx u u' :
  cmp_universe_instance (eq_universe φ) u u' ->
  All2 (eq_decl_upto_universes φ) (subst_instance u ctx) (subst_instance u' ctx).
Proof.
  intro instances. induction ctx as [|decl ctx IH]; constructor; [|exact IH].
  destruct decl as [na [body|] ty s]; unfold eq_decl_upto_universes; cbn; repeat split; try reflexivity;
    try solve [apply compare_sort_instances_agree; exact instances];
    try solve [apply eq_term_subst_instance; exact instances].
  - constructor. apply eq_term_subst_instance; exact instances.
  - constructor.
Qed.

(** Matching telescope lengths give the same lifting cutoff at each binder. *)
Local Lemma eq_context_lift {cf : checker_flags} φ n k ctx ctx' :
  All2 (eq_decl_upto_universes φ) ctx ctx' ->
  All2 (eq_decl_upto_universes φ) (lift_context n k ctx) (lift_context n k ctx').
Proof.
  intro contexts. induction contexts; [constructor|].
  rw !lift_context_snoc0. constructor; [|exact IHcontexts].
  rw (All2_length contexts).
  destruct r as [names [sorts [values types]]].
  unfold eq_decl_upto_universes, lift_decl. cbn. repeat split; try assumption.
  - destruct values; constructor; now apply eq_term_lift.
  - now apply eq_term_lift.
Qed.

Section Comparison.
Context {cf : checker_flags} (Σ : global_env_ext).

(** Comparing declarations suffices to compare the sort of their product fold. *)
Lemma product_context_sort_eq ctx ctx' s s' :
  All2 (eq_decl_upto_universes Σ) ctx ctx' ->
  eq_sort Σ s s' ->
  eq_sort Σ (it_sort_of_prod ctx s) (it_sort_of_prod ctx' s').
Proof.
  intros related. induction related in s, s' |- *; [exact id|].
  intros sorts. apply IHrelated.
  destruct r as [_ [decl_sorts [bodies _]]].
  destruct x as [na [body|] A sa], y as [na' [body'|] A' sa'];
    cbn in bodies, decl_sorts |- *; inversion bodies; auto.
  now apply eq_sort_product.
Qed.

Lemma product_context_type_eq ctx ctx' s s' t t' :
  All2 (eq_decl_upto_universes Σ) ctx ctx' ->
  eq_sort Σ s s' ->
  eq_term empty_global_env Σ t t' ->
  eq_term empty_global_env Σ
    (it_mkProd_or_LetIn ctx s t) (it_mkProd_or_LetIn ctx' s' t').
Proof.
  intros related. induction related in s, s', t, t' |- *; [intros _ typed; exact typed|].
  intros sorts typed. rw !PCUICUnivSubst.it_mkProd_or_LetIn_cons.
  apply IHrelated.
  - destruct r as [_ [decl_sorts [bodies _]]].
    destruct x as [na [body|] A sa], y as [na' [body'|] A' sa'];
      cbn in bodies, decl_sorts |- *; inversion bodies; auto.
    now apply eq_sort_product.
  - destruct r as [names [decl_sorts [bodies types]]].
    destruct x as [na [body|] A sa], y as [na' [body'|] A' sa'];
      cbn in bodies, decl_sorts, names, types |- *; inversion bodies; subst; constructor; try assumption.
    now constructor.
Qed.

(** The argument telescope uses the same de Bruijn indices at either instance. *)
Lemma argument_context_eq ind mib idecl u u' :
  cmp_universe_instance (eq_universe Σ) u u' ->
  All2 (eq_decl_upto_universes Σ)
    (PCUICEmptySignature.argument_context ind mib idecl u)
    (PCUICEmptySignature.argument_context ind mib idecl u').
Proof.
  intro instances. unfold PCUICEmptySignature.argument_context.
  constructor.
  - unfold eq_decl_upto_universes. cbn -[subst_instance_sort to_extended_list].
    repeat split; try reflexivity.
    + now apply compare_sort_instances_agree.
    + constructor.
    + constructor; [exact instances|].
      rw -!subst_instance_app_ctx !to_extended_list_subst_instance.
      apply All2_same. intro arg. apply compare_term_refl.
  - now apply eq_context_subst_instance.
Qed.

Lemma motive_context_eq ind mib u u' s s' :
  cmp_universe_instance (eq_universe Σ) u u' ->
  eq_sort Σ s s' ->
  All2 (eq_decl_upto_universes Σ)
    (PCUICEmptySignature.motive_context ind mib u s)
    (PCUICEmptySignature.motive_context ind mib u' s').
Proof.
  intros instances sorts.
  unfold PCUICEmptySignature.motive_context.
  apply All2_rev, All2_mapi, All2_same. intros idecl i.
  assert (arguments : All2 (eq_decl_upto_universes Σ)
    (lift_context i 0 (PCUICEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mib idecl u))
    (lift_context i 0 (PCUICEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mib idecl u'))).
  { apply eq_context_lift. now apply argument_context_eq. }
  unfold eq_decl_upto_universes. cbn. repeat split; try reflexivity.
  - apply product_context_sort_eq; [exact arguments|now apply compare_sort_super'].
  - constructor.
  - apply product_context_type_eq; [exact arguments|now apply compare_sort_super'|].
    now constructor.
Qed.

Lemma eliminator_context_eq ind mib idecl u u' s s' :
  cmp_universe_instance (eq_universe Σ) u u' ->
  eq_sort Σ s s' ->
  All2 (eq_decl_upto_universes Σ)
    (PCUICEmptySignature.eliminator_context ind mib idecl u s)
    (PCUICEmptySignature.eliminator_context ind mib idecl u' s').
Proof.
  intros instances sorts. unfold PCUICEmptySignature.eliminator_context.
  rw !motive_context_length. apply All2_app.
  - apply eq_context_lift. now apply argument_context_eq.
  - apply All2_app; [now apply motive_context_eq|now apply eq_context_subst_instance].
Qed.

(** Compare a spine in telescope order, extending the related substitutions
    when a parameter let or an actual argument is consumed. *)
Lemma apply_spines_eq tel tel' s s' T T' sub sub' args args' head head' :
  All2 (eq_decl_upto_universes Σ) tel tel' ->
  eq_sort Σ s s' ->
  eq_term empty_global_env Σ T T' ->
  All2 (eq_term empty_global_env Σ) sub sub' ->
  All2 (eq_term empty_global_env Σ) args args' ->
  (forall napp, eq_term_upto_univ_napp empty_global_env (eq_universe Σ)
    (eq_sort Σ) napp head head') ->
  forall napp, eq_term_upto_univ_napp empty_global_env (eq_universe Σ)
    (eq_sort Σ) napp
    (mkApps head (app_spine_tel tel s T sub args))
    (mkApps head' (app_spine_tel tel' s' T' sub' args')).
Proof.
  intros telescopes sorts types.
  induction telescopes in sub, sub', args, args', head, head' |- *.
  - cbn. auto.
  - intros substitutions arguments heads napp.
    destruct r as [names [declaration_sorts [bodies domains]]].
    destruct x as [na [value|] A sa], y as [na' [value'|] A' sa']; inversion bodies; subst;
      cbn [app_spine_tel decl_body decl_sort decl_name decl_type].
    + apply IHtelescopes; [constructor; [|exact substitutions]|exact arguments|exact heads].
      now apply eq_term_subst.
    + inversion arguments; subst; [exact (heads napp)|].
      cbn [mkApps].
      apply IHtelescopes; [now constructor|assumption|].
      intros k. constructor; try assumption.
      * apply product_context_sort_eq; [now apply All2_rev|exact sorts].
      * now apply eq_term_subst.
      * apply eq_term_subst; [exact substitutions|].
        apply product_context_type_eq; [now apply All2_rev|exact sorts|exact types].
      * apply heads.
Qed.

Lemma apply_motive_eq ind mib idecl u u' s s' depth values :
  cmp_universe_instance (eq_universe Σ) u u' ->
  eq_sort Σ s s' ->
  eq_term empty_global_env Σ
    (PCUICEmptySignature.apply_motive ind mib idecl u s depth values)
    (PCUICEmptySignature.apply_motive ind mib idecl u' s' depth values).
Proof.
  intros instances sorts. unfold PCUICEmptySignature.apply_motive, app_spine.
  apply apply_spines_eq.
  - apply All2_rev, eq_context_lift. now apply argument_context_eq.
  - now apply compare_sort_super'.
  - now constructor.
  - constructor.
  - apply All2_same. intro value. apply compare_term_refl.
  - constructor.
Qed.

Lemma extended_context_eq ctx ctx' :
  All2 (eq_decl_upto_universes Σ) ctx ctx' ->
  to_extended_list ctx = to_extended_list ctx'.
Proof.
  unfold to_extended_list, to_extended_list_k.
  generalize (@nil term) as variables, 0 as depth.
  intros variables depth related. induction related in variables, depth |- *; [reflexivity|].
  destruct r as [_ [_ [bodies _]]].
  destruct x as [na [body|] A sa], y as [na' [body'|] A' sa'];
    cbn in bodies |- *; inversion bodies; apply IHrelated.
Qed.

Lemma result_type_eq ind mib idecl u u' s s' :
  cmp_universe_instance (eq_universe Σ) u u' ->
  eq_sort Σ s s' ->
  eq_term empty_global_env Σ
    (PCUICEmptySignature.result_type ind mib idecl u s)
    (PCUICEmptySignature.result_type ind mib idecl u' s').
Proof.
  intros instances sorts. unfold PCUICEmptySignature.result_type.
  pose proof (argument_context_eq ind mib idecl u u' instances) as arguments.
  rw (All2_length arguments) (extended_context_eq _ _ arguments).
  now apply apply_motive_eq.
Qed.
End Comparison.

(** Empty expansions at equivalent head instances and elimination sorts have
    identical syntax up to the target universe constraints. *)
Lemma target_expansion_eq {cf : checker_flags} (Σ : global_env_ext)
    ind u u' s s' body body' :
  translate_empty_eliminator Σ ind u s = Some body ->
  translate_empty_eliminator Σ ind u' s' = Some body' ->
  cmp_universe_instance (eq_universe Σ) u u' ->
  eq_sort Σ s s' ->
  eq_term empty_global_env Σ body body'.
Proof.
  unfold translate_empty_eliminator.
  destruct (PCUICLookup.lookup_inductive Σ.1 ind) as [[mib idecl]|];
    [|discriminate].
  cbn [bind option_monad].
  destruct mib.(ind_finite); cbn; try discriminate;
    destruct (empty_positivity_checker Σ ind.(inductive_mind) mib);
    destruct (is_allowed_ind_elimination idecl.(ind_kelim) s);
    destruct (is_allowed_ind_elimination idecl.(ind_kelim) s'); cbn; try discriminate.
  all: intros generated generated' instances sorts; injection generated as <-;
    injection generated' as <-.
  all: apply eq_term_it_mkLambda_or_LetIn.
  all: try now apply eliminator_context_eq.
  all: try now apply result_type_eq.
  all: try exact sorts.
  all: pose proof (compare_sort_relevance sorts) as relevance.
  all: rw ?subst_instance_length relevance.
  all: constructor; [|constructor|constructor].
  all: unfold eq_predicate; cbn -[to_extended_list_k PCUICEmptySignature.apply_motive];
    rw !PCUICLiftSubst.map_subst_instance_to_extended_list_k;
    repeat split; try assumption; try reflexivity;
    try solve [apply All2_same; intro arg; apply compare_term_refl].
  all: now apply apply_motive_eq.
Qed.

(** Alpha comparison at one target type supplies either conversion or
    cumulativity, without normalization or injectivity assumptions. *)
Lemma target_expansion_congruent {cf : checker_flags}
    {pc : PositivityCriterion} {positivity_stable : @PositivityStable pc}
    {gc : GuardChecker} {guard_correct : @GuardCheckerCorrect cf gc}
    (Σ : global_env_ext) Γ ind u u' s s' body body' T :
  PCUICTyping.wf_ext Σ ->
  translate_empty_eliminator Σ ind u s = Some body ->
  translate_empty_eliminator Σ ind u' s' = Some body' ->
  PCUICTyping.typing Σ Γ body T -> PCUICTyping.typing Σ Γ body' T ->
  cmp_universe_instance (eq_universe Σ) u u' ->
  eq_sort Σ s s' ->
  PCUICCumulativitySpec.convSpec0 PCUICTyping.typing Σ Γ body body' T.
Proof.
  intros formed generated generated' typed typed' instances sorts.
  eapply (alpha_convSpec0_closed (wfΣ := formed.1));
    [exact typed|exact typed'|].
  exact (target_expansion_eq Σ ind u u' s s' body body'
    generated generated' instances sorts).
Qed.

Section MotiveBeta.
Import PCUICTyping.
Context {cf : checker_flags} {pc : PositivityCriterion}
  {positivity_stable : @PositivityStable pc}
  {gc : GuardChecker} {guard_correct : GuardCheckerCorrect}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Application annotations may have the declaration's binder names while
    the motive supplied by a translated case retains the source names. *)
Lemma named_motive_beta Γ names_ctx canonical_ctx args s body :
  eq_context_upto_names canonical_ctx names_ctx ->
  #|args| = context_assumptions canonical_ctx ->
  let motive := it_mkLambda_or_LetIn names_ctx (tSort s) (Sort.super s) body in
  typing Σ Γ (mkApps motive (app_spine canonical_ctx (Sort.super s) (tSort s) args)) (tSort s) ->
  names_ctx <> [] ->
  ∑ values, make_context_subst (List.rev names_ctx) args [] = Some values ×
  convSpec0 typing Σ Γ
    (mkApps motive (app_spine canonical_ctx (Sort.super s) (tSort s) args))
    (subst0 values body) (tSort s).
Proof.
  intros aligned arity motive applied nonempty.
  pose proof (ctx_inst_of_app_spine arity applied) as supplied.
  pose proof (ctx_inst_alpha (All2_rev _ _ _ _ _ aligned) supplied) as named_arguments.
  destruct (annotated_mkApps_head applied) as [U motive_typed].
  pose proof (DependentEmptyCaseTyping.typed_telescope_body _ _ _ _ _ _
    motive_typed ltac:(contradiction)) as body_typed.
  assert (body_sort : typing Σ (Γ ,,, names_ctx) (tSort s) (tSort (Sort.super s))).
  { apply type_Sort; [exact (typing_wf_local body_typed)|exact (typing_wf_sort wfΣ body_typed)]. }
  destruct (annotated_beta_telescope named_arguments body_typed body_sort)
    as [values [substitution beta]].
  change (subst0 values (tSort s)) with (tSort s) in beta.
  fold motive in beta.
  pose proof (conv_typing wfΣ _ _ _ _ beta).1 as named_application.
  exists values. split; [exact substitution|].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local applied))| |exact beta].
  apply (alpha_convSpec0_closed (wfΣ := wfΣ)); [exact applied|exact named_application|].
  unfold app_spine. apply apply_spines_eq.
  - apply All2_rev.
    eapply All2_impl; [exact aligned|].
    intros d d' matched. destruct matched.
    all: unfold eq_decl_upto_universes; cbn.
    all: split; [assumption|].
    all: split; [now apply eq_sort_refl|].
    all: split; [constructor; try apply compare_term_refl|apply compare_term_refl].
  - now apply eq_sort_refl.
  - now apply compare_term_refl.
  - constructor.
  - apply All2_same. intro arg. apply compare_term_refl.
  - intro napp. eapply eq_term_upto_univ_refl; tc.
Qed.

(** Contract the motive installed into a return clause by the outer
    eliminator substitution. Its arguments are the predicate's own variables. *)
Lemma empty_predicate_motive_beta Γ predctx ind mib idecl u s names body params
    (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance u mib.(ind_params)))) :
  let cache := ind_predicate_context ind mib idecl in
  let raw := PCUICEmptySignature.argument_context ind mib idecl u in
  let specialized := subst_context (ctx_inst_sub parameters) 0 raw in
  let named := map2 set_binder_name names specialized in
  let motive := it_mkLambda_or_LetIn named (tSort s) (Sort.super s) body in
  let depth := #|predctx| in
  declared_inductive Σ ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  #|names| = #|raw| ->
  typing Σ (Γ ,,, predctx)
    (mkApps (lift0 depth motive) (app_spine (lift_context depth 0 specialized)
      (Sort.super s) (tSort s) (to_extended_list cache))) (tSort s) ->
  ∑ values,
    make_context_subst (List.rev (lift_context depth 0 named)) (to_extended_list cache) [] = Some values ×
    convSpec0 typing Σ (Γ ,,, predctx)
      (mkApps (lift0 depth motive) (app_spine (lift_context depth 0 specialized)
        (Sort.super s) (tSort s) (to_extended_list cache)))
      (subst0 values (lift depth #|named| body)) (tSort s).
Proof.
  intros cache raw specialized named motive depth declared instance count applied.
  pose proof (typing_wf_local applied) as predctx_formed.
  pose proof (wf_local_app_l _ _ _ predctx_formed) as Γ_formed.
  pose proof (DependentEmptyCaseTyping.closed_case_argument_context ind mib idecl u
    declared instance) as declared_arguments.
  pose proof (DependentEmptyCaseTyping.case_arguments_motive_names ind mib idecl u 0) as raw_names.
  rw !lift0_context in raw_names.
  pose proof (wf_local_alpha_app raw_names declared_arguments) as raw_formed.
  pose proof (PCUICWeakeningTyp.weaken_wf_local _ Γ_formed raw_formed) as raw_and_Γ_formed.
  rw app_context_assoc in raw_and_Γ_formed.
  fold raw in raw_and_Γ_formed.
  pose proof (wf_local_app_l _ _ _ raw_and_Γ_formed) as params_formed.
  pose proof (ctx_inst_subslet params_formed parameters) as params_substitution.
  pose proof (substitution_wf_local params_substitution raw_and_Γ_formed) as specialized_formed.
  fold specialized in specialized_formed.
  pose proof (weakening_wf_local specialized_formed predctx_formed) as canonical_formed.
  fold depth in canonical_formed.
  pose proof applied as applied_lifted.
  unfold motive in applied_lifted. rw lift_it_mkLambda_or_LetIn in applied_lifted.
  cbn [lift] in applied_lifted. rw Nat.add_0_r in applied_lifted.
  destruct (annotated_mkApps_head applied_lifted) as [T motive_typed].
  assert (sizes_match : #|names| = #|specialized|).
  { unfold specialized. now rw subst_context_length. }
  assert (named_length : #|lift_context depth 0 named| = #|raw|).
  { transitivity (Nat.min #|names| #|specialized|).
    - rw lift_context_length. exact (@MRList.map2_length _ _ _ set_binder_name names specialized).
    - rw sizes_match Nat.min_id /specialized subst_context_length. reflexivity. }
  assert (named_nonempty : lift_context depth 0 named <> []).
  { intro empty. rw empty in named_length.
    unfold raw, PCUICEmptySignature.argument_context in named_length. discriminate. }
  pose proof (DependentEmptyCaseTyping.typed_telescope_body _ _ _ _ _ _
    motive_typed ltac:(contradiction)) as body_sorted.
  pose proof (typing_wf_local body_sorted) as names_formed.
  assert (same_names : lift_context depth 0 named =
    map2 set_binder_name names (lift_context depth 0 specialized)).
  { unfold named, lift_context.
    symmetry. apply PCUICRenameConv.map2_set_binder_name_fold.
    exact sizes_match. }
  assert (aligned : eq_context_upto_names (lift_context depth 0 specialized)
    (lift_context depth 0 named)).
  { rw same_names.
    apply (DependentEmptyCaseTyping.wf_local_set_binder_names (Σ := Σ)
      (Γ ,,, predctx) (Γ ,,, predctx)).
    - now rw lift_context_length.
    - exact canonical_formed.
    - now rw -same_names. }
  assert (arity : #|to_extended_list cache| = context_assumptions (lift_context depth 0 specialized)).
  { unfold cache, specialized.
    rw context_assumptions_lift_context context_assumptions_subst_context.
    rw -(DependentEmptyCaseTyping.case_arguments_extended ind mib idecl u).
    unfold raw, DependentEmptyCaseTyping.case_arguments,
      PCUICEmptySignature.argument_context.
    now rw /to_extended_list to_extended_list_k_length. }
  unfold motive. rw lift_it_mkLambda_or_LetIn Nat.add_0_r.
  exact (named_motive_beta _ _ _ _ _ _ aligned arity applied_lifted named_nonempty).
Qed.

Local Lemma empty_case_typed_return Γ ci p scrutinee T :
  typing Σ Γ (tCase ci p scrutinee []) T ->
  typing Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) (tSort p.(psort)).
Proof.
  intro typed.
  destruct (inversion_tCase typed) as [mib [idecl [indices [ps
    [declared [return_sorted [scrutinee_typed [side _]]]]]]]].
  destruct side. subst ps.
  now rw (case_predicate_context_eq conv_pctx) in return_sorted.
Qed.

(** The two applied expansions agree when the raised motive is the original
    motive with an explicit lift around its return code. *)
Lemma target_empty_application_motive_up Γ ind mib idecl u s s' names params indices
    return_type scrutinee head head' T :
  let uniform := subst_instance u mib.(ind_params) in
  let arguments := PCUICEmptySignature.argument_context ind mib idecl u in
  let named := map2 set_binder_name names
    (subst_context (List.rev params) 0 (expand_lets_ctx uniform arguments)) in
  let application r head return_code :=
    mkApps head (app_spine (PCUICEmptySignature.eliminator_context ind mib idecl u r) r
      (PCUICEmptySignature.result_type ind mib idecl u r)
      (params ++ [it_mkLambda_or_LetIn named (tSort r) (Sort.super r) return_code]
        ++ indices ++ [scrutinee])) in
  PCUICLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
  mib.(ind_bodies) = [idecl] ->
  #|params| = context_assumptions mib.(ind_params) ->
  #|indices| = context_assumptions idecl.(ind_indices) ->
  #|names| = #|arguments| ->
  wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) s s' ->
  translate_empty_eliminator Σ ind u s = Some head ->
  translate_empty_eliminator Σ ind u s' = Some head' ->
  typing Σ Γ (application s head return_type) T ->
  typing Σ Γ (application s' head' (tUp s s' return_type)) T ->
  convSpec0 typing Σ Γ (application s' head' (tUp s s' return_type))
    (application s head return_type) T.
Proof.
  intros uniform arguments named application selected singleton param_count index_count
    names_count sorted leq expanded expanded' typed typed'.
  set (motive := it_mkLambda_or_LetIn named (tSort s) (Sort.super s) return_type).
  set (motive' := it_mkLambda_or_LetIn named (tSort s') (Sort.super s') (tUp s s' return_type)).
  destruct (DependentEmptyCaseTyping.target_empty_application_beta Γ ind mib idecl u s params
    motive indices scrutinee head T selected singleton param_count index_count expanded typed)
    as [walk [consistent beta]].
  destruct (DependentEmptyCaseTyping.target_empty_application_beta Γ ind mib idecl u s' params
    motive' indices scrutinee head' T selected singleton param_count index_count expanded' typed')
    as [walk' [consistent' beta']].
  assert (same_values : ctx_inst_sub walk' = ctx_inst_sub walk).
  { eapply context_subst_fun; apply ctx_inst_context_subst. }
  rw same_values in beta'.
  pose proof (wf_local_closed_context (typing_wf_local typed)) as closed.
  eapply conv_Trans; [exact closed|exact beta'|].
  eapply conv_Trans; [exact closed| |exact (conv_Sym _ _ _ _ _ _ beta)].
  pose proof (leq_relevance_eq leq) as relevance.
  rw -relevance.
  pose (cache := ind_predicate_context ind mib idecl).
  pose (predctx := inst_case_context params u cache).
  pose (canonical := subst_context (ctx_inst_sub walk) 0 arguments).
  assert (named_eq : named = map2 set_binder_name names canonical).
  { unfold named, canonical. f_equal.
    pose proof (ctx_inst_context_subst walk) as substituted.
    rw (context_subst_subst_extended_subst _ _ _ substituted).
    symmetry. apply subst_context_map_subst_expand_lets.
    unfold uniform. now rw List.length_rev context_assumptions_subst_instance. }
  fold cache canonical in beta, beta'.
  pose proof (conv_typing wfΣ _ _ _ _ beta).2 as case_typed.
  pose proof (conv_typing wfΣ _ _ _ _ beta').2 as case_typed'.
  pose proof (empty_case_typed_return _ _ _ _ _ case_typed) as return_sorted.
  pose proof (empty_case_typed_return _ _ _ _ _ case_typed') as return_sorted'.
  assert (depth : #|predctx| = #|cache|) by apply inst_case_context_length.
  fold predctx in return_sorted, return_sorted'.
  pose proof (declared_inductive_from_gen (PCUICLookup.lookup_inductive_declared_gen selected))
    as declared.
  unfold motive in return_sorted. rw named_eq -depth in return_sorted.
  unfold motive' in return_sorted'. rw named_eq -depth in return_sorted'.
  destruct (empty_predicate_motive_beta Γ predctx ind mib idecl u s names return_type params walk
    declared consistent names_count return_sorted) as [values [computed local_beta]].
  destruct (empty_predicate_motive_beta Γ predctx ind mib idecl u s' names
    (tUp s s' return_type) params walk declared consistent names_count return_sorted')
    as [values' [computed' local_beta']].
  rw computed in computed'. injection computed' as ->.
  cbn [lift subst] in local_beta'.
  rw depth -named_eq in local_beta, local_beta'.
  fold motive in local_beta. fold motive' in local_beta'.
  rw -relevance in case_typed'.
  lazymatch goal with
  | |- convSpec0 _ _ _ (tCase ?ci ?p' ?c []) (tCase _ ?p _ []) _ =>
      eapply (DependentEmptyCaseTyping.empty_case_lifted_return
        Γ ci p c s' p'.(preturn) T _); eassumption
  end.
Qed.

End MotiveBeta.

End EmptyExpansionComparison.


From MetaRocq.Recursion.Translation Require Import PElimToPCUICLemmas
  PElimToPCUICCorrect.

(** Payload translation preserves the empty block's component count and
    empty constructor list. *)
Lemma empty_translation_positive_inductive Σ ΣP kn mib mibP :
  translate_mutual_inductive_body translate_empty_eliminator ΣP kn mib = Some mibP ->
  @PElimGlobalMaps.positive_inductive pelim_empty_positivity_criterion Σ kn mib ->
  @PCUICAst.positive_inductive empty_positivity_criterion ΣP kn mibP.
Proof.
  intros translated [accepted]. constructor.
  pose proof (translation_block_payload_metadata translate_empty_eliminator
    _ _ _ _ translated) as payloads.
  unfold pelim_empty_positivity_checker, singleton_constructor_free in accepted.
  unfold empty_positivity_checker, singleton_constructor_free.
  destruct (PElimEnvironment.ind_bodies mib) as [|body [|other rest]]; try discriminate.
  destruct (PElimEnvironment.ind_ctors body) as [|ctor ctors] eqn:constructors; try discriminate.
  inversion payloads as [|? bodyP ? bodiesP payload tail]; subst.
  inversion tail; subst.
  destruct payload as [_ [same_ctors _]].
  rewrite constructors in same_ctors.
  destruct (PCUICEnvironment.ind_ctors bodyP); [reflexivity|discriminate].
Qed.

Module EmptySignatureTranslation.
Import PCUICAst.

Section Translation.
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext).

(** Relate the indices and structural value. *)
Lemma argument_context_translates ind mib mibP idecl ideclP u :
  translate_context translate_empty_eliminator Σ mib.(PElimAst.PElimEnvironment.ind_params) =
    Some mibP.(PCUICAst.PCUICEnvironment.ind_params) ->
  translate_context translate_empty_eliminator Σ idecl.(PElimAst.PElimEnvironment.ind_indices) =
    Some ideclP.(PCUICAst.PCUICEnvironment.ind_indices) ->
  ideclP.(PCUICAst.PCUICEnvironment.ind_sort) = idecl.(PElimAst.PElimEnvironment.ind_sort) ->
  ideclP.(PCUICAst.PCUICEnvironment.ind_relevance) = idecl.(PElimAst.PElimEnvironment.ind_relevance) ->
  translate_context translate_empty_eliminator Σ
    (PElimEmptySignature.argument_context ind mib idecl u) =
    Some (PCUICEmptySignature.argument_context ind mibP ideclP u).
Proof.
  intros parameters indices sorts relevances.
  pose proof (translate_context_universes translate_empty_eliminator Σ u
    (fun ind v s => EmptyExpansionUniverses.target_expansion_universes Σ ind v s u)
    _ _ parameters) as parameters_instantiated.
  pose proof (translate_context_universes translate_empty_eliminator Σ u
    (fun ind v s => EmptyExpansionUniverses.target_expansion_universes Σ ind v s u)
    _ _ indices) as indices_instantiated.
  pose proof (translate_context_app translate_empty_eliminator Σ _ _ _ _
    indices_instantiated parameters_instantiated) as telescope.
  pose proof (translate_to_extended_list_k translate_empty_eliminator Σ _ _ 0 telescope)
    as arguments.
  apply translate_context_of_all2.
  unfold PElimEmptySignature.argument_context, PCUICEmptySignature.argument_context.
  constructor.
  - unfold translated_decl, PElimAst.PElimEnvironment.vass, PCUICEnvironment.vass.
    cbn [decl_name decl_sort decl_body decl_type].
    repeat split.
    + now rw relevances.
    + now rw sorts.
    + cbn [translate_term].
      unfold PElimAst.PElimEnvironment.to_extended_list,
        PCUICEnvironment.to_extended_list, app_context.
      match type of arguments with
      | ?lhs = Some ?argsP =>
          change ((mlet args <- lhs ;; Some (PCUICAst.tInd ind u args)) =
            Some (PCUICAst.tInd ind u argsP))
      end.
      rw arguments. reflexivity.
  - exact (translate_context_all2 _ _ 0 _ _ indices_instantiated).
Qed.

Lemma translated_context_sort_of_prod Γ ΓP s :
  translate_context translate_empty_eliminator Σ Γ = Some ΓP ->
  PElimAst.PElimEnvironment.it_sort_of_prod Γ s = PCUICEnvironment.it_sort_of_prod ΓP s.
Proof.
  intro translated.
  pose proof (translate_context_all2 _ _ 0 _ _ translated) as contexts.
  clear translated. induction contexts in s |- *; [reflexivity|].
  change (PElimAst.PElimEnvironment.it_sort_of_prod l
    (PElimAst.PElimEnvironment.sort_of_prod_or_LetIn x s) =
    PCUICEnvironment.it_sort_of_prod l'
      (PCUICEnvironment.sort_of_prod_or_LetIn y s)).
  rw (translated_sort_of_prod_or_LetIn _ _ _ _ _ r).
  apply IHcontexts.
Qed.

Hypothesis expansions_closed : forall ind u s body,
  translate_empty_eliminator Σ ind u s = Some body -> PCUICAst.closedn 0 body = true.

(** The annotations on each argument are computed from a translated
    telescope, using translation's compatibility with parallel substitution. *)
Lemma app_spine_tel_translates tel telP s T TP sub subP args argsP :
  All2 (translated_decl translate_empty_eliminator Σ) tel telP ->
  translate_term translate_empty_eliminator Σ T = Some TP ->
  map_option_out (map (translate_term translate_empty_eliminator Σ) sub) = Some subP ->
  map_option_out (map (translate_term translate_empty_eliminator Σ) args) = Some argsP ->
  map_option_out (map (translate_app_annot translate_empty_eliminator Σ)
    (PElimAst.PElimEnvironment.app_spine_tel tel s T sub args)) =
  Some (PCUICEnvironment.app_spine_tel telP s TP subP argsP).
Proof.
  intros telescopes types.
  induction telescopes in sub, subP, args, argsP |- *;
    simpl PElimAst.PElimEnvironment.app_spine_tel; [reflexivity|].
  intros substitutions arguments.
  destruct r as [names [sorts [domains bodies]]].
  destruct x as [na [body|] A sa], y as [na' [body'|] A' sa'];
    cbn in names, sorts, domains, bodies |- *; try contradiction; subst na' sa'.
  - apply IHtelescopes; [|exact arguments].
    cbn. rw (translate_term_subst _ _ expansions_closed _ _ _ _ substitutions)
      bodies substitutions. reflexivity.
  - destruct args as [|arg args].
    + cbn in arguments. inversion arguments. reflexivity.
    + cbn [map map_option_out] in arguments.
      destruct (translate_term translate_empty_eliminator Σ arg) as [argP|] eqn:argument;
        [|discriminate].
      destruct (map_option_out (map (translate_term translate_empty_eliminator Σ) args))
        as [tailP|] eqn:tail; [|discriminate].
      inversion arguments; subst argsP.
      pose proof (translate_context_of_all2 _ _ _ _ (All2_rev _ _ _ _ _ telescopes))
        as telescope.
      cbn [map map_option_out].
      unfold translate_app_annot at 1.
      cbn [map map_option_out translate_app_annot PElimAst.aa_dom PElimAst.aa_cod
        PElimAst.aa_name PElimAst.aa_sdom PElimAst.aa_scod PElimAst.aa_arg].
      rw !(translate_term_subst _ _ expansions_closed _ _ _ _ substitutions).
      rw domains (translate_it_mkProd_or_LetIn _ _ _ _ _ _ s telescope types) argument.
      erewrite (IHtelescopes (arg :: sub) (argP :: subP) args tailP).
      2: { cbn [map map_option_out]. now rw argument substitutions. }
      2: { exact tail. }
      erewrite translated_context_sort_of_prod; [reflexivity|exact telescope].
Qed.

Lemma result_type_translates ind mib mibP idecl ideclP u s :
  #|mib.(PElimAst.PElimEnvironment.ind_bodies)| =
    #|mibP.(PCUICEnvironment.ind_bodies)| ->
  translate_context translate_empty_eliminator Σ
    (PElimEmptySignature.argument_context ind mib idecl u) =
    Some (PCUICEmptySignature.argument_context ind mibP ideclP u) ->
  translate_term translate_empty_eliminator Σ
    (PElimEmptySignature.result_type ind mib idecl u s) =
    Some (PCUICEmptySignature.result_type ind mibP ideclP u s).
Proof.
  intros counts context.
  unfold PElimEmptySignature.result_type, PCUICEmptySignature.result_type,
    PElimEmptySignature.apply_motive, PCUICEmptySignature.apply_motive.
  rw counts (translate_context_length _ _ _ _ context).
  apply translate_mkApps; [|reflexivity].
  unfold PElimAst.PElimEnvironment.app_spine, PCUICEnvironment.app_spine.
  apply app_spine_tel_translates.
  - eapply translate_context_all2.
    apply translate_context_rev, translate_lift_context; [exact expansions_closed|exact context].
  - reflexivity.
  - reflexivity.
  - exact (translate_to_extended_list_k _ _ _ _ 0 context).
Qed.

Lemma motive_context_translates ind mib mibP u s :
  translate_context translate_empty_eliminator Σ mib.(PElimAst.PElimEnvironment.ind_params) =
    Some mibP.(PCUICAst.PCUICEnvironment.ind_params) ->
  All2 (translated_inductive_signature translate_empty_eliminator Σ)
    mib.(PElimAst.PElimEnvironment.ind_bodies) mibP.(PCUICEnvironment.ind_bodies) ->
  translate_context translate_empty_eliminator Σ
    (PElimEmptySignature.motive_context ind mib u s) =
    Some (PCUICEmptySignature.motive_context ind mibP u s).
Proof.
  intros parameters components.
  unfold PElimEmptySignature.motive_context, PCUICEmptySignature.motive_context.
  apply translate_context_rev, translate_context_of_all2, All2_mapi.
  eapply All2_impl; [exact components|].
  intros idecl ideclP [indices [_ [sorts [_ relevances]]]] i.
  pose proof (argument_context_translates (mkInd ind.(inductive_mind) i)
    mib mibP idecl ideclP u parameters indices sorts relevances) as arguments.
  pose proof (translate_lift_context _ _ expansions_closed _ _ i 0 arguments) as lifted.
  unfold translated_decl. cbn [decl_name decl_sort decl_type decl_body].
  repeat split.
  - symmetry. eapply translated_context_sort_of_prod. exact lifted.
  - apply translate_it_mkProd_or_LetIn; [exact lifted|reflexivity].
Qed.

(** Source generation translates to the target telescope and motive application. *)
Lemma eliminator_type_translates ind mib mibP idecl ideclP u s :
  translate_context translate_empty_eliminator Σ mib.(PElimAst.PElimEnvironment.ind_params) =
    Some mibP.(PCUICAst.PCUICEnvironment.ind_params) ->
  translate_context translate_empty_eliminator Σ idecl.(PElimAst.PElimEnvironment.ind_indices) =
    Some ideclP.(PCUICAst.PCUICEnvironment.ind_indices) ->
  ideclP.(PCUICAst.PCUICEnvironment.ind_sort) = idecl.(PElimAst.PElimEnvironment.ind_sort) ->
  ideclP.(PCUICAst.PCUICEnvironment.ind_relevance) = idecl.(PElimAst.PElimEnvironment.ind_relevance) ->
  All2 (translated_inductive_signature translate_empty_eliminator Σ)
    mib.(PElimAst.PElimEnvironment.ind_bodies) mibP.(PCUICEnvironment.ind_bodies) ->
  translate_term translate_empty_eliminator Σ
    (PElimEmptySignature.eliminator_type ind mib idecl u s) =
    Some (PCUICEmptySignature.eliminator_type ind mibP ideclP u s).
Proof.
  intros parameters indices sorts relevances components.
  pose proof (argument_context_translates ind mib mibP idecl ideclP u
    parameters indices sorts relevances) as arguments.
  pose proof (motive_context_translates ind mib mibP u s parameters components) as motives.
  unfold PElimEmptySignature.eliminator_type, PCUICEmptySignature.eliminator_type.
  apply translate_it_mkProd_or_LetIn.
  - unfold PElimEmptySignature.eliminator_context, PCUICEmptySignature.eliminator_context.
    apply translate_context_app.
    + rw (translate_context_length _ _ _ _ motives).
      now apply translate_lift_context.
    + apply translate_context_app; [exact motives|].
      eapply translate_context_universes; [|exact parameters].
      intros ind' v s'. apply EmptyExpansionUniverses.target_expansion_universes.
  - apply result_type_translates; [exact (All2_length components)|exact arguments].
Qed.

(** An annotated motive telescope exposes both its translated body and the
    exact abstraction assembled with the translated binder annotations. *)
Local Lemma motive_lambda_translation Δ ΔP T TP s body out :
  translate_context translate_empty_eliminator Σ Δ = Some ΔP ->
  translate_term translate_empty_eliminator Σ T = Some TP ->
  translate_term translate_empty_eliminator Σ
    (PElimAst.PElimEnvironment.it_mkLambda_or_LetIn Δ T s body) = Some out ->
  ∑ bodyP, translate_term translate_empty_eliminator Σ body = Some bodyP ×
    out = PCUICEnvironment.it_mkLambda_or_LetIn ΔP TP s bodyP.
Proof.
  intros translated_context.
  pose proof (translate_context_all2 _ _ 0 _ _ translated_context) as contexts.
  clear translated_context.
  induction contexts as [|[na [value|] A sd] [naP [valueP|] AP sdP] Δ ΔP
    [names [sorts [domain definition]]] rest IH] in T, TP, s, body, out |- *;
    try (cbn in names, sorts, domain, definition); try contradiction.
  - intros types translated. now exists out.
  - subst naP sdP. intros type_at translated.
    change (translate_term translate_empty_eliminator Σ
      (PElimAst.PElimEnvironment.it_mkLambda_or_LetIn Δ
        (PElimAst.subst [value] 0 T) s (PElimAst.tLetIn na sd value A body T)) =
      Some out) in translated.
    assert (values : map_option_out (map (translate_term translate_empty_eliminator Σ) [value]) =
      Some [valueP]) by (cbn; now rw definition).
    pose proof (translate_term_subst _ _ expansions_closed _ _ T 0 values) as type_subst.
    rw type_at in type_subst.
    destruct (IH _ _ _ _ _ type_subst translated) as [inner [inner_at ->]].
    cbn [translate_term bind option_monad] in inner_at.
    rw definition domain type_at in inner_at.
    destruct (translate_term translate_empty_eliminator Σ body) as [bodyP|]; [|discriminate].
    injection inner_at as <-. now exists bodyP.
  - subst naP sdP. intros type_at translated.
    change (translate_term translate_empty_eliminator Σ
      (PElimAst.PElimEnvironment.it_mkLambda_or_LetIn Δ
        (PElimAst.tProd na sd s A T) (Sort.sort_of_product sd s)
        (PElimAst.tLambda na sd s A T body)) = Some out) in translated.
    assert (product_at : translate_term translate_empty_eliminator Σ (PElimAst.tProd na sd s A T) =
      Some (PCUICAst.tProd na sd s AP TP)) by (cbn; now rw domain type_at).
    destruct (IH _ _ _ _ _ product_at translated) as [inner [inner_at ->]].
    cbn [translate_term bind option_monad] in inner_at.
    rw domain type_at in inner_at.
    destruct (translate_term translate_empty_eliminator Σ body) as [bodyP|]; [|discriminate].
    injection inner_at as <-. now exists bodyP.
Qed.

Local Lemma spine_argument_translations spine spineP :
  map_option_out (map (translate_app_annot translate_empty_eliminator Σ) spine) = Some spineP ->
  map_option_out (map (translate_term translate_empty_eliminator Σ) (map PElimAst.aa_arg spine)) =
    Some (map PCUICAst.aa_arg spineP).
Proof.
  induction spine as [|annotation spine IH] in spineP |- *; cbn [map map_option_out].
  - intros [= <-]. reflexivity.
  - destruct (translate_app_annot translate_empty_eliminator Σ annotation)
      as [annotationP|] eqn:annotation_at; [|discriminate].
    destruct (map_option_out _) as [tailP|] eqn:tail_at; [|discriminate].
    intros [= <-].
    destruct (translate_app_annot_fields _ _ _ _ annotation_at) as [_ [_ [_ [_ [_ arg_at]]]]].
    cbn [map map_option_out]. now rw arg_at (IH _ eq_refl).
Qed.

Local Lemma translate_arguments_app args args' :
  map_option_out (map (translate_term translate_empty_eliminator Σ) (args ++ args')) =
    match map_option_out (map (translate_term translate_empty_eliminator Σ) args),
      map_option_out (map (translate_term translate_empty_eliminator Σ) args') with
    | Some argsP, Some argsP' => Some (argsP ++ argsP')
    | _, _ => None
    end.
Proof.
  induction args as [|arg args IH]; cbn [app map map_option_out].
  - now destruct (map_option_out _).
  - rw IH.
    destruct (translate_term translate_empty_eliminator Σ arg),
      (map_option_out (map (translate_term translate_empty_eliminator Σ) args)),
      (map_option_out (map (translate_term translate_empty_eliminator Σ) args')); reflexivity.
Qed.

(** Translation of a fully applied empty eliminator exposes the translated
    arguments and reconstructs its canonical PCUIC application. *)
Lemma empty_case_application_translation ind mib mibP idecl ideclP u s names
    params indices return_type scrutinee out :
  mib.(PElimAst.PElimEnvironment.ind_bodies) = [idecl] ->
  translate_context translate_empty_eliminator Σ mib.(PElimAst.PElimEnvironment.ind_params) =
    Some mibP.(PCUICEnvironment.ind_params) ->
  translate_context translate_empty_eliminator Σ idecl.(PElimAst.PElimEnvironment.ind_indices) =
    Some ideclP.(PCUICEnvironment.ind_indices) ->
  ideclP.(PCUICEnvironment.ind_sort) = idecl.(PElimAst.PElimEnvironment.ind_sort) ->
  ideclP.(PCUICEnvironment.ind_relevance) = idecl.(PElimAst.PElimEnvironment.ind_relevance) ->
  All2 (translated_inductive_signature translate_empty_eliminator Σ)
    mib.(PElimAst.PElimEnvironment.ind_bodies) mibP.(PCUICEnvironment.ind_bodies) ->
  #|params| = PElimAst.PElimEnvironment.context_assumptions mib.(PElimAst.PElimEnvironment.ind_params) ->
  #|indices| = PElimAst.PElimEnvironment.context_assumptions idecl.(PElimAst.PElimEnvironment.ind_indices) ->
  #|names| = #|PElimEliminators.motive_arguments ind mib idecl u params| ->
  translate_term translate_empty_eliminator Σ
    (PElimEliminators.empty_case_application ind mib idecl u s names params indices return_type scrutinee) = Some out ->
  ∑ paramsP indicesP returnP scrutineeP namedP headP,
    map_option_out (map (translate_term translate_empty_eliminator Σ) params) = Some paramsP ×
    map_option_out (map (translate_term translate_empty_eliminator Σ) indices) = Some indicesP ×
    translate_term translate_empty_eliminator Σ return_type = Some returnP ×
    translate_term translate_empty_eliminator Σ scrutinee = Some scrutineeP ×
    namedP = map2 PCUICEnvironment.set_binder_name names
      (PCUICEnvironment.subst_context (List.rev paramsP) 0
        (PCUICEnvironment.expand_lets_ctx (PCUICEnvironment.subst_instance_context u mibP.(PCUICEnvironment.ind_params))
          (PCUICEmptySignature.argument_context ind mibP ideclP u))) ×
    translate_context translate_empty_eliminator Σ
      (map2 PElimAst.PElimEnvironment.set_binder_name names
        (PElimEliminators.motive_arguments ind mib idecl u params)) = Some namedP ×
    #|names| = #|PCUICEmptySignature.argument_context ind mibP ideclP u| ×
    translate_empty_eliminator Σ ind u s = Some headP ×
    out = PCUICAst.mkApps headP
      (PCUICEnvironment.app_spine (PCUICEmptySignature.eliminator_context ind mibP ideclP u s)
        s (PCUICEmptySignature.result_type ind mibP ideclP u s)
        (paramsP ++ [PCUICEnvironment.it_mkLambda_or_LetIn namedP (PCUICAst.tSort s) (Sort.super s) returnP]
          ++ indicesP ++ [scrutineeP])).
Proof.
  intros singleton parameters indices_at sorts relevances components parameter_count index_count
    names_count translated.
  pose (named := map2 PElimAst.PElimEnvironment.set_binder_name names
    (PElimEliminators.motive_arguments ind mib idecl u params)).
  pose (motive := PElimAst.PElimEnvironment.it_mkLambda_or_LetIn
    named (PElimAst.tSort s) (Sort.super s) return_type).
  pose (arguments := params ++ [motive] ++ indices ++ [scrutinee]).
  pose (telescope := PElimEmptySignature.eliminator_context ind mib idecl u s).
  pose (result := PElimEmptySignature.result_type ind mib idecl u s).
  unfold PElimEliminators.empty_case_application in translated.
  fold named motive arguments telescope result in translated.
  destruct (translate_mkApps_success_inv _ _ _ _ _ translated)
    as [spineP [headP [spine_at [head_at ->]]]].
  pose proof (spine_argument_translations _ _ spine_at) as arguments_at.
  assert (count : #|arguments| = PElimAst.PElimEnvironment.context_assumptions (List.rev telescope)).
  { unfold arguments, telescope.
    rw PElimAst.PElimEnvironment.context_assumptions_rev
      PElimEmptySignatureLemmas.eliminator_context_assumptions
      -parameter_count -index_count singleton !length_app. cbn. lia. }
  destruct (PElimAnnotatedSpine.spine_substitution_succeeds (List.rev telescope) arguments [] count)
    as [values values_at].
  unfold PElimAst.PElimEnvironment.app_spine in arguments_at.
  rw (PElimAnnotatedSpine.app_spine_tel_arguments _ _ _ _ _ _ values_at) in arguments_at.
  unfold arguments in arguments_at.
  rw translate_arguments_app in arguments_at.
  destruct (map_option_out (map (translate_term translate_empty_eliminator Σ) params))
    as [paramsP|] eqn:params_at; [|discriminate].
  cbn [app map map_option_out] in arguments_at.
  destruct (translate_term translate_empty_eliminator Σ motive) as [motiveP|] eqn:motive_at;
    [|discriminate].
  rw translate_arguments_app in arguments_at.
  destruct (map_option_out (map (translate_term translate_empty_eliminator Σ) indices))
    as [indicesP|] eqn:index_terms; [|discriminate].
  cbn [map map_option_out] in arguments_at.
  destruct (translate_term translate_empty_eliminator Σ scrutinee) as [scrutineeP|] eqn:scrutinee_at;
    [|discriminate].
  pose proof (argument_context_translates ind mib mibP idecl ideclP u
    parameters indices_at sorts relevances) as raw_at.
  pose proof (translate_context_universes translate_empty_eliminator Σ u
    (fun ind v s => EmptyExpansionUniverses.target_expansion_universes Σ ind v s u)
    _ _ parameters) as parameter_context_at.
  pose proof (translate_motive_arguments _ _ expansions_closed _ _ _ _ _ _ _ _
    parameter_context_at raw_at params_at) as motive_context_at.
  pose (namedP := map2 PCUICEnvironment.set_binder_name names
    (PCUICEnvironment.subst_context (List.rev paramsP) 0
      (PCUICEnvironment.expand_lets_ctx (PCUICEnvironment.subst_instance_context u mibP.(PCUICEnvironment.ind_params))
        (PCUICEmptySignature.argument_context ind mibP ideclP u)))).
  pose proof (translate_context_set_names _ _ names _ _ motive_context_at) as named_at.
  fold namedP in named_at.
  destruct (motive_lambda_translation named _ (PElimAst.tSort s) (PCUICAst.tSort s) (Sort.super s) return_type motiveP
    named_at eq_refl motive_at) as [returnP [return_at ->]].
  exists paramsP, indicesP, returnP, scrutineeP, namedP, headP.
  repeat split; try assumption; try reflexivity.
  - rw names_count /PElimEliminators.motive_arguments
      PElimAst.PElimEnvironment.subst_context_length PElimAst.PElimEnvironment.expand_lets_ctx_length.
    now apply (translate_context_length _ _ _ _ raw_at).
  - assert (telescope_at : translate_context translate_empty_eliminator Σ telescope =
      Some (PCUICEmptySignature.eliminator_context ind mibP ideclP u s)).
    { unfold telescope, PElimEmptySignature.eliminator_context, PCUICEmptySignature.eliminator_context.
      pose proof (motive_context_translates ind mib mibP u s parameters components) as motives.
      apply translate_context_app.
      - rw (translate_context_length _ _ _ _ motives).
        now apply translate_lift_context.
      - now apply translate_context_app. }
    pose proof (result_type_translates ind mib mibP idecl ideclP u s
      (All2_length components) raw_at) as result_at.
    assert (spine_at' : map_option_out (map (translate_app_annot translate_empty_eliminator Σ)
      (PElimAst.PElimEnvironment.app_spine telescope s result arguments)) =
      Some (PCUICEnvironment.app_spine (PCUICEmptySignature.eliminator_context ind mibP ideclP u s)
        s (PCUICEmptySignature.result_type ind mibP ideclP u s)
        (paramsP ++ [PCUICEnvironment.it_mkLambda_or_LetIn namedP (PCUICAst.tSort s) (Sort.super s) returnP] ++
          indicesP ++ [scrutineeP]))).
    { unfold PElimAst.PElimEnvironment.app_spine, PCUICEnvironment.app_spine.
      apply app_spine_tel_translates.
      - eapply translate_context_all2. now apply translate_context_rev.
      - exact result_at.
      - reflexivity.
      - unfold arguments. rw !translate_arguments_app params_at index_terms.
        cbn [map map_option_out]. now rw motive_at scrutinee_at. }
    rw spine_at in spine_at'. injection spine_at' as same.
    exact (f_equal (PCUICAst.mkApps headP) same).
Qed.

End Translation.
End EmptySignatureTranslation.

Section EmptyTranslationTyping.
Context {cf : checker_flags} {pc : PCUICAst.PositivityCriterion}
  {positivity_stable : @PositivityStable pc}
  {gc : PCUICGuard.GuardChecker} {guard_correct : GuardCheckerCorrect}.

(** The primitive translation is typed at the translated generated signature.
    Declaration agreement supplies all target metadata, and the translated
    signature's sorting supplies the local telescope. *)
Lemma empty_eliminator_translation_typing Σ ΣP ΓP ind u s mib idecl T TP q :
  PElimTyping.wf pelim_empty_positivity_criterion empty_positivity_induction_hypotheses Σ.1 ->
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_empty_eliminator Σ ΣP ->
  PElimLookup.declared_inductive Σ.1 ind mib idecl ->
  PElimLookup.consistent_instance_ext Σ mib.(PElimAst.PElimEnvironment.ind_universes) u ->
  forallb (fun component => is_allowed_ind_elimination
    component.(PElimAst.PElimEnvironment.ind_kelim) s)
    mib.(PElimAst.PElimEnvironment.ind_bodies) = true ->
  generate_eliminator_type empty_positivity_induction_hypotheses Σ mib ind u s = Some T ->
  translate_term translate_empty_eliminator ΣP T = Some TP ->
  PCUICTyping.typing ΣP ΓP TP (PCUICAst.tSort q) ->
  ∑ body, translate_empty_eliminator ΣP ind u s = Some body ×
    PCUICTyping.typing ΣP ΓP body TP.
Proof.
  intros source_formed formed agreement declared instance allowed generated translated sorted.
  destruct (native_empty_eliminator_type_inv Σ.1 source_formed Σ mib ind idecl u s T
    declared generated) as [finite ->].
  destruct declared as [declared selected_component].
  pose proof (empty_positivity_declared_components_empty Σ.1 source_formed _ _ declared) as empty.
  pose proof (All_nth_error _ _ _ _ _ empty selected_component) as constructors.
  destruct (translation_declared_minductive translate_empty_eliminator
    _ _ _ _ agreement declared) as [mibP [declaredP block_translation]].
  pose proof (translation_block_signatures translate_empty_eliminator _ _ _ _ block_translation)
    as signatures.
  destruct (All2_nth_error_Some ind.(inductive_ind) idecl signatures selected_component)
    as [ideclP [selectedP signature]].
  destruct signature as [indices [arity [sorts [arity_sort relevances]]]].
  destruct (translation_block_parameters translate_empty_eliminator _ _ _ _ block_translation)
    as [parameters universes].
  pose proof (EmptySignatureTranslation.eliminator_type_translates ΣP
    (fun ind' u' s' body expanded =>
      EmptySignatureClosed.target_expansion_closed ΣP ind' u' s' body formed expanded)
    ind mib mibP idecl ideclP u s parameters indices sorts relevances signatures)
    as signature_translation.
  rw signature_translation in translated. injection translated as <-.
  destruct (translation_block_metadata translate_empty_eliminator _ _ _ _ block_translation)
    as [finiteness [npars [nparsrec [universes' variance]]]].
  pose proof (translation_block_payload_metadata translate_empty_eliminator
    _ _ _ _ block_translation) as payloads.
  destruct (All2_nth_error _ _ _ payloads selected_component selectedP)
    as [kelim [constructor_count projection_count]].
  assert (target_instance : PCUICLookup.consistent_instance_ext ΣP
    mibP.(PCUICEnvironment.ind_universes) u).
  { rw universes. eapply translation_consistent_instance; eassumption. }
  assert (target_constructors : ideclP.(PCUICEnvironment.ind_ctors) = []).
  { rw constructors in constructor_count.
    destruct ideclP.(PCUICEnvironment.ind_ctors); [reflexivity|discriminate]. }
  assert (target_finite : isCoFinite mibP.(PCUICEnvironment.ind_finite) = false).
  { rw finiteness. destruct mib.(PElimAst.PElimEnvironment.ind_finite);
      try reflexivity; discriminate finite. }
  assert (target_allowed : is_allowed_ind_elimination ideclP.(PCUICEnvironment.ind_kelim) s).
  { rw kelim. pose proof (forallb_nth_error _ _ ind.(inductive_ind) allowed) as selected_allowed.
    rw selected_component in selected_allowed. exact selected_allowed. }
  assert (completed : idecl.(PElimEnvironment.ind_kelim) <> None).
  { pose proof (forallb_nth_error _ _ ind.(inductive_ind) allowed) as selected_allowed.
    rewrite selected_component in selected_allowed.
    intro missing. change (idecl.(PElimEnvironment.ind_kelim) = None) in missing.
    change (is_allowed_ind_elimination idecl.(PElimEnvironment.ind_kelim) s = true) in selected_allowed.
    now rw missing in selected_allowed. }
  assert (positive : @PElimGlobalMaps.positive_inductive pelim_empty_positivity_criterion
    Σ ind.(inductive_mind) mib).
  { constructor. unfold pelim_empty_positivity_checker, singleton_constructor_free.
    rewrite (empty_positivity_declared_singleton Σ.1 source_formed ind mib idecl
      (conj declared selected_component) completed). now rw constructors. }
  destruct (empty_translation_positive_inductive _ _ _ _ _ block_translation positive)
    as [target_positive].
  eapply DependentEmptyCaseTyping.target_expansion_typed;
    [|exact target_positive|exact target_constructors|exact target_finite|exact target_instance|
      exact target_allowed|exact sorted].
  apply PCUICLookup.declared_inductive_lookup_gen.
  apply (declared_inductive_to_gen (wfΣ := formed.1)). split; assumption.
Qed.

End EmptyTranslationTyping.

(** Source declaration formation rules out constructors and projections. Thus
    variance only checks the copied variance and universe declarations; its
    term traversal is empty on every translated component. *)
Lemma empty_translation_variance P Σ ΣP kn mib mibP :
  PElimGlobalMaps.on_inductive
    (pc := pelim_empty_positivity_criterion)
    P Σ kn mib ->
  translate_mutual_inductive_body translate_empty_eliminator ΣP kn mib = Some mibP ->
  PCUICAst.pcuic_inductive_variance_ok kn mibP = true.
Proof.
  intros source_formed translated.
  pose proof (translation_block_payload_metadata translate_empty_eliminator
    _ _ _ _ translated) as payloads.
  assert (source_empty : All (fun component =>
    (component.(PElimAst.PElimEnvironment.ind_ctors) = []) ×
    (component.(PElimAst.PElimEnvironment.ind_projs) = []))
      mib.(PElimAst.PElimEnvironment.ind_bodies)).
  { exact (formed_block_empty_components _ _ _ _ source_formed). }
  assert (target_empty : All (fun component =>
    (component.(PCUICEnvironment.ind_ctors) = []) ×
    (component.(PCUICEnvironment.ind_projs) = [])) mibP.(PCUICEnvironment.ind_bodies)).
  { clear translated. induction payloads as
      [|component componentP components componentsP metadata tail IH].
    - constructor.
    - inversion source_empty as [|? ? [constructors projections] remaining]; subst.
      destruct metadata as [_ [constructor_count projection_count]].
      constructor; [split|exact (IH remaining)].
      + rw constructors in constructor_count.
        destruct componentP.(PCUICEnvironment.ind_ctors); [reflexivity|discriminate].
      + rw projections in projection_count.
        destruct componentP.(PCUICEnvironment.ind_projs); [reflexivity|discriminate]. }
  destruct (translation_block_metadata translate_empty_eliminator _ _ _ _ translated)
    as [finite [npars [nparsrec [universes variance]]]].
  pose proof (PElimGlobalMaps.onVariance source_formed) as source_variance.
  unfold PElimEnvironmentTyping.pelim_inductive_variance_ok in source_variance.
  apply andb_and in source_variance as [source_universes _].
  unfold PCUICAst.pcuic_inductive_variance_ok. apply/andP. split.
  - unfold PCUICAst.variance_universes_ok, PElimEnvironmentTyping.variance_universes_ok in *.
    now rw universes variance.
  - unfold PCUICAst.irrelevant_variance_ok.
    destruct mibP.(PCUICEnvironment.ind_variance) as [v|]; [|reflexivity].
    apply All_forallb. eapply All_impl; [exact target_empty|].
    intros component [constructors projections].
    unfold PCUICAst.irrelevant_variance_ok_body. now rw constructors projections.
Qed.

(** Quotient lifting requires a singleton equality constructor. Such a
    declaration cannot occur in a well-formed rejecting-positive environment. *)
Lemma empty_translation_no_quot_eq {cf : checker_flags} Σ name :
  PElimTyping.wf pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses Σ ->
  PElimGlobalMaps.quot_eq_shape Σ name -> False.
Proof.
  intros formed shape. unfold PElimGlobalMaps.quot_eq_shape in shape.
  destruct name as [kn|]; [|exact shape].
  destruct (PElimAst.PElimEnvironment.lookup_env Σ kn)
    as [[constant|mib]|] eqn:found; try exact shape.
  destruct mib.(PElimAst.PElimEnvironment.ind_bodies)
    as [|component [|component' components]] eqn:bodies;
    try tauto.
  assert (selected : nth_error mib.(PElimAst.PElimEnvironment.ind_bodies) 0 = Some component).
  { rw bodies. reflexivity. }
  pose proof (EmptyEliminatorLemmas.declared_component_empty
    Σ kn mib 0 component formed found selected) as constructors.
  rw constructors in shape. tauto.
Qed.

Module EmptyEnvironmentAgreement.

(** Successful expansions need only fresh target names to survive extension.
    The prefix need not itself carry a typing certificate. *)
Lemma expansion_preserves_success Σ Σ' :
  NoDup (map fst Σ'.1.(PCUICEnvironment.declarations)) ->
  PCUICEnvironment.extends Σ.1 Σ'.1 ->
  forall ind u s body,
    translate_empty_eliminator Σ ind u s = Some body ->
    translate_empty_eliminator Σ' ind u s = Some body.
Proof.
  intros fresh extension ind u s body generated.
  pose proof generated as shape. unfold translate_empty_eliminator in shape.
  destruct (PCUICLookup.lookup_inductive Σ.1 ind) as [[mib idecl]|] eqn:found;
    [|discriminate].
  rw -(EmptyEliminatorLemmas.target_expansion_extends
    Σ Σ' ind u s mib idecl fresh extension found).
  exact generated.
Qed.

Section CallbackExtension.
Context (Σ Σ' : PCUICEnvironment.global_env_ext).
Hypothesis expansions : forall ind u s body,
  translate_empty_eliminator Σ ind u s = Some body ->
  translate_empty_eliminator Σ' ind u s = Some body.

(** Constants traverse their type and optional body in a single environment. *)
Lemma constant_preserves_success constant constantP :
  DeclarationTranslation.translate_constant_body
    (fun _ => translate_term translate_empty_eliminator Σ) constant = Some constantP ->
  DeclarationTranslation.translate_constant_body
    (fun _ => translate_term translate_empty_eliminator Σ') constant = Some constantP.
Proof.
  unfold DeclarationTranslation.translate_constant_body.
  destruct (translate_term translate_empty_eliminator Σ
    constant.(PElimAst.PElimEnvironment.cst_type)) as [ty|] eqn:types; [|discriminate].
  pose proof (translate_term_preserves_success _ _ _ _ expansions _ _ types) as types'.
  rw types'.
  destruct constant.(PElimAst.PElimEnvironment.cst_body) as [body|].
  - destruct (translate_term translate_empty_eliminator Σ body) as [bodyP|] eqn:bodies;
      [|discriminate].
    rw (translate_term_preserves_success _ _ _ _ expansions _ _ bodies).
    exact (fun h => h).
  - exact (fun h => h).
Qed.

(** With no constructor or projection payload, a component translates only
    its index telescope and arity. *)
Lemma empty_component_preserves_success nparams nprojectionparams component componentP :
  component.(PElimAst.PElimEnvironment.ind_ctors) = [] ->
  component.(PElimAst.PElimEnvironment.ind_projs) = [] ->
  DeclarationTranslation.translate_one_inductive_body
    (fun _ => translate_term translate_empty_eliminator Σ)
    nparams nprojectionparams component = Some componentP ->
  DeclarationTranslation.translate_one_inductive_body
    (fun _ => translate_term translate_empty_eliminator Σ')
    nparams nprojectionparams component = Some componentP.
Proof.
  intros constructors projections.
  unfold DeclarationTranslation.translate_one_inductive_body.
  rw constructors projections. cbn.
  destruct (DeclarationTranslation.translate_context
    (fun _ => translate_term translate_empty_eliminator Σ) nparams
    component.(PElimAst.PElimEnvironment.ind_indices)) as [indices|] eqn:indices_translated;
    [|discriminate].
  assert (indices_translated' : DeclarationTranslation.translate_context
    (fun _ => translate_term translate_empty_eliminator Σ') nparams
    component.(PElimAst.PElimEnvironment.ind_indices) = Some indices).
  { rw (translate_context_depth _ _ nparams 0).
    apply (translate_context_preserves_success _ _ _ _ expansions).
    now rw /translate_context -(translate_context_depth _ _ nparams 0). }
  rw indices_translated'.
  destruct (translate_term translate_empty_eliminator Σ
    component.(PElimAst.PElimEnvironment.ind_type)) as [ty|] eqn:types; [|discriminate].
  rw (translate_term_preserves_success _ _ _ _ expansions _ _ types).
  exact (fun h => h).
Qed.

(** Empty blocks use only the structural parameter and arity traversals. *)
Lemma empty_structural_block_preserves_success mib mibP :
  All (fun component =>
    (component.(PElimAst.PElimEnvironment.ind_ctors) = []) ×
    (component.(PElimAst.PElimEnvironment.ind_projs) = []))
    mib.(PElimAst.PElimEnvironment.ind_bodies) ->
  DeclarationTranslation.translate_mutual_inductive_body
    (fun _ => translate_term translate_empty_eliminator Σ) mib = Some mibP ->
  DeclarationTranslation.translate_mutual_inductive_body
    (fun _ => translate_term translate_empty_eliminator Σ') mib = Some mibP.
Proof.
  intro components_empty.
  assert (body_translations : All (fun component => forall componentP,
    DeclarationTranslation.translate_one_inductive_body
      (fun _ => translate_term translate_empty_eliminator Σ)
      #|mib.(PElimAst.PElimEnvironment.ind_params)|
      (PElimAst.PElimEnvironment.context_assumptions mib.(PElimAst.PElimEnvironment.ind_params))
      component = Some componentP ->
    DeclarationTranslation.translate_one_inductive_body
      (fun _ => translate_term translate_empty_eliminator Σ')
      #|mib.(PElimAst.PElimEnvironment.ind_params)|
      (PElimAst.PElimEnvironment.context_assumptions mib.(PElimAst.PElimEnvironment.ind_params))
      component = Some componentP) mib.(PElimAst.PElimEnvironment.ind_bodies)).
  { eapply All_impl; [exact components_empty|]. intros component [constructors projections].
    intros componentP translated. eapply empty_component_preserves_success; eassumption. }
  unfold DeclarationTranslation.translate_mutual_inductive_body.
  destruct (DeclarationTranslation.translate_context
    (fun _ => translate_term translate_empty_eliminator Σ) 0
    mib.(PElimAst.PElimEnvironment.ind_params)) as [paramsP|] eqn:parameters; [|discriminate].
  pose proof (translate_context_preserves_success _ _ _ _ expansions _ _ parameters)
    as parameters'.
  unfold translate_context in parameters'. rw parameters'.
  destruct (map_option_out _) as [componentsP|] eqn:components; [|discriminate].
  rw (translate_sequence_preserves_success _ _ _ body_translations _ components).
  exact (fun h => h).
Qed.

(** Completing an empty component reads no term in the provisional block. *)
Lemma empty_completion_independent view view' params component arity :
  component.(PElimAst.PElimEnvironment.ind_ctors) = [] ->
  component.(PElimAst.PElimEnvironment.ind_projs) = [] ->
  complete_inductive_body translate_empty_eliminator view params component arity =
  complete_inductive_body translate_empty_eliminator view' params component arity.
Proof.
  intros constructors projections. unfold complete_inductive_body.
  now rw constructors projections.
Qed.

(** The completion map is independent of its environment for empty payloads. *)
Lemma empty_completions_independent view view' params components arities :
  All (fun component =>
    (component.(PElimAst.PElimEnvironment.ind_ctors) = []) ×
    (component.(PElimAst.PElimEnvironment.ind_projs) = [])) components ->
  map2i (fun _ => complete_inductive_body translate_empty_eliminator view params)
    components arities =
  map2i (fun _ => complete_inductive_body translate_empty_eliminator view' params)
    components arities.
Proof.
  intro components_empty. unfold map2i. generalize 0.
  induction components_empty as [|component components [constructors projections] remaining IH]
    in arities |- *; intros pos; destruct arities as [|arity arities]; cbn; try reflexivity.
  f_equal; [now apply empty_completion_independent|apply IH].
Qed.

(** Arity translation weakens normally; completing empty payloads does not
    inspect either staged environment. No well-formedness premise on those
    provisional environments is needed. *)
Lemma empty_block_preserves_success kn mib mibP :
  All (fun component =>
    (component.(PElimAst.PElimEnvironment.ind_ctors) = []) ×
    (component.(PElimAst.PElimEnvironment.ind_projs) = []))
    mib.(PElimAst.PElimEnvironment.ind_bodies) ->
  translate_mutual_inductive_body translate_empty_eliminator Σ kn mib = Some mibP ->
  translate_mutual_inductive_body translate_empty_eliminator Σ' kn mib = Some mibP.
Proof.
  intro components_empty.
  assert (arities_empty : All (fun component =>
    (component.(PElimAst.PElimEnvironment.ind_ctors) = []) ×
    (component.(PElimAst.PElimEnvironment.ind_projs) = []))
    (PElimAst.PElimEnvironment.arities_decl mib).(PElimAst.PElimEnvironment.ind_bodies)).
  { cbn [PElimAst.PElimEnvironment.arities_decl]. apply All_map.
    eapply All_impl; [exact components_empty|]. intros component _. split; reflexivity. }
  unfold translate_mutual_inductive_body.
  destruct (DeclarationTranslation.translate_mutual_inductive_body
    (fun _ => translate_term translate_empty_eliminator Σ)
    (PElimAst.PElimEnvironment.arities_decl mib)) as [arities|] eqn:translated_arities;
    [|discriminate].
  rw (empty_structural_block_preserves_success _ _ arities_empty translated_arities).
  cbn. rw (empty_completions_independent
    (PCUICEnvironment.add_global_decl Σ.1
      (kn, PCUICEnvironment.InductiveDecl arities), Σ.2)
    (PCUICEnvironment.add_global_decl Σ'.1
      (kn, PCUICEnvironment.InductiveDecl arities), Σ'.2)
    _ _ _ components_empty).
  exact (fun h => h).
Qed.

(** A formed rejecting-positive declaration has no staged payload to inspect.
    Successful declaration translation therefore follows callback extension. *)
Lemma declaration_preserves_success P source_view kn declaration declarationP :
  PElimGlobalMaps.on_global_decl
    (pc := pelim_empty_positivity_criterion)
    P source_view kn declaration ->
  translate_global_decl translate_empty_eliminator Σ kn declaration = Some declarationP ->
  translate_global_decl translate_empty_eliminator Σ' kn declaration = Some declarationP.
Proof.
  destruct declaration as [constant|mib]; intros formed;
    cbn [translate_global_decl].
  - destruct (DeclarationTranslation.translate_constant_body
      (fun _ => translate_term translate_empty_eliminator Σ) constant)
      as [constantP|] eqn:translated; [|discriminate].
    rw (constant_preserves_success _ _ translated). exact (fun h => h).
  - destruct (translate_mutual_inductive_body translate_empty_eliminator Σ kn mib)
      as [mibP|] eqn:translated; [|discriminate].
    rw (empty_block_preserves_success _ _ _
      (formed_block_empty_components _ _ _ _ formed) translated).
    exact (fun h => h).
Qed.

End CallbackExtension.

(** An unchanged universe/retroknowledge view extends any earlier declaration
    prefix, independently of the universe extension used by its next term. *)
Lemma prefix_extends_final univs retro prefix newer :
  PCUICEnvironment.extends
    (PCUICEnvironment.mk_global_env univs prefix retro)
    (PCUICEnvironment.mk_global_env univs (newer ++ prefix) retro).
Proof.
  apply PCUICEnvironment.extends_decls_extends.
  apply PCUICEnvironment.strictly_extends_decls_extends_decls.
  split; cbn; try reflexivity. exists newer. reflexivity.
Qed.

(** Each source declaration was translated in its earlier prefix. Fresh final
    names let that successful translation be reused in the completed view. *)
Lemma declarations_agree P univs retro declarations :
  PElimGlobalMaps.on_global_decls
    (pc := pelim_empty_positivity_criterion)
    P univs retro declarations ->
  forall declarationsP newer extension,
    DeclarationTranslation.translate_global_declarations
      (translate_global_decl translate_empty_eliminator) univs retro declarations =
      Some declarationsP ->
    NoDup (map fst (newer ++ declarationsP)) ->
    forall kn declaration, In (kn, declaration) declarations ->
      exists declarationP,
        In (kn, declarationP) (newer ++ declarationsP) /\
        translate_global_decl translate_empty_eliminator
          (PCUICEnvironment.mk_global_env univs (newer ++ declarationsP) retro, extension)
          kn declaration = Some declarationP.
Proof.
  intro formed. induction formed as
    [|declarations kn declaration formed IH checked];
    intros declarationsP newer extension translated fresh name decl member.
  - contradiction.
  - cbn [snoc DeclarationTranslation.translate_global_declarations] in translated.
    destruct (DeclarationTranslation.translate_global_declarations
      (translate_global_decl translate_empty_eliminator) univs retro declarations)
      as [prefixP|] eqn:prefix_translation; cbn in translated; [|discriminate].
    destruct (translate_global_decl translate_empty_eliminator
      (PCUICEnvironment.mk_global_env univs prefixP retro,
        DeclarationTranslation.declaration_universes declaration) kn declaration)
      as [declarationP|] eqn:head_translation; cbn in translated; [|discriminate].
    inversion translated; subst declarationsP.
    assert (regroup : (newer ++ [(kn, declarationP)]) ++ prefixP =
      newer ++ (kn, declarationP) :: prefixP).
    { rw -app_assoc. reflexivity. }
    destruct member as [same|earlier].
    + inversion same; subst name decl. exists declarationP. split.
      * apply in_or_app. right. now left.
      * pose proof (prefix_extends_final univs retro prefixP (newer ++ [(kn, declarationP)]))
          as prefix_extension. rw regroup in prefix_extension.
        pose proof (expansion_preserves_success
          (PCUICEnvironment.mk_global_env univs prefixP retro,
            DeclarationTranslation.declaration_universes declaration)
          (PCUICEnvironment.mk_global_env univs (newer ++ (kn, declarationP) :: prefixP) retro,
            extension) fresh prefix_extension) as expansion_stable.
        exact (declaration_preserves_success _ _ expansion_stable _ _ _ _ _
          (PElimGlobalMaps.on_global_decl_d P univs retro declarations kn declaration checked) head_translation).
    + assert (fresh_regrouped : NoDup
        (map fst ((newer ++ [(kn, declarationP)]) ++ prefixP))).
      { now rw regroup. }
      destruct (IH _ _ extension eq_refl fresh_regrouped name decl earlier)
        as [declP [present success]].
      rw regroup in present success. exists declP. split; assumption.
Qed.

(** A successful environment traversal agrees with declaration translation in
    the final target view. Target lookup chooses the witness computationally;
    source membership is used only to prove its translation equation. *)
Lemma environment_agreement {cf : checker_flags}
    {pc : PCUICAst.PositivityCriterion} {gc : PCUICGuard.GuardChecker} Σ ΣP :
  PElimTyping.wf_ext pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses Σ ->
  PCUICTyping.wf_ext ΣP ->
  translate_environment translate_empty_eliminator Σ = Some ΣP ->
  translation_environment_agreement translate_empty_eliminator Σ ΣP.
Proof.
  intros source_formed target_formed translated.
  destruct Σ as [[univs declarations retro] extension].
  unfold translate_environment, DeclarationTranslation.translate_environment,
    DeclarationTranslation.translate_global_env in translated. cbn in translated.
  destruct (DeclarationTranslation.translate_global_declarations
    (translate_global_decl translate_empty_eliminator) univs retro declarations)
    as [declarationsP|] eqn:declarations_translation; [|discriminate].
  inversion translated; subst ΣP.
  destruct source_formed as [[universes_formed declarations_formed] extension_formed].
  assert (fresh : NoDup (map fst declarationsP)).
  { eapply PCUICGlobalMaps.NoDup_on_global_decls. exact target_formed.1.2. }
  constructor; try reflexivity.
  intros kn declaration member.
  pose proof (declarations_agree _ _ _ _ declarations_formed
    _ [] extension declarations_translation fresh kn declaration member) as aligned.
  assert (aligned_lookup : exists declarationP,
    PCUICEnvironment.lookup_env (PCUICEnvironment.mk_global_env univs declarationsP retro) kn =
      Some declarationP /\ translate_global_decl translate_empty_eliminator
      (PCUICEnvironment.mk_global_env univs declarationsP retro, extension) kn declaration =
      Some declarationP).
  { destruct aligned as [declarationP [present equation]]. exists declarationP. split; [|exact equation].
    apply (proj1 (PCUICEnvironment.lookup_global_Some_iff_In_NoDup _ _ _ fresh)).
    exact present. }
  destruct (PCUICEnvironment.lookup_env
    (PCUICEnvironment.mk_global_env univs declarationsP retro) kn)
    as [declarationP|] eqn:found.
  - exists declarationP. split.
    + apply PCUICEnvironment.lookup_global_Some_if_In. exact found.
    + destruct aligned_lookup as [chosen [chosen_lookup equation]].
      injection chosen_lookup as <-. exact equation.
  - exfalso. destruct aligned_lookup as [chosen [chosen_lookup _]]. discriminate chosen_lookup.
Qed.

End EmptyEnvironmentAgreement.

(** Membership in a well-formed source environment recovers the declaration
    checked in its original prefix, where constructor rejection was certified. *)
Lemma source_declared_component_empty {cf : checker_flags} Σ ind mib idecl :
  PElimTyping.wf_ext pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses Σ ->
  PElimLookup.declared_inductive Σ.1 ind mib idecl ->
  idecl.(PElimEnvironment.ind_ctors) = [].
Proof.
  intros formed [declared selected].
  pose proof (empty_positivity_declared_components_empty Σ.1 formed.1 _ _ declared) as empty.
  exact (All_nth_error _ _ _ _ _ empty selected).
Qed.
