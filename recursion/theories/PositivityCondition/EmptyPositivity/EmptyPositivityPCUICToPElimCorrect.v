(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PElim Require Import PElimEnvironmentTyping PElimEmptyInductiveFormation PElimClosedTyping.
From MetaRocq.Recursion.Translation Require Import PCUICToPElimInductiveFormation.
From MetaRocq.PElim Require PElimTyping PElimTypingProperties PElimAnnotatedSpine PElimWeakening PElimSubstitution.
From MetaRocq.PElim.Syntax Require Import PElimClosed PElimUnivSubst.
From MetaRocq.PElim Require PElimUniverseTransport PElimUniverseCongruence PElimWeakeningEnv.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv PCUICWfUniverses PCUICWeakeningEnvTyp
  PCUICUnivSubstitutionTyp PCUICGlobalEnv.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import
  EmptyPositivityEliminators EmptyPositivityEliminatorLemmas EmptyPositivityPCUICToPElim EmptyPositivityPCUICToPElimLemmas
  EmptyPositivity.
From MetaRocq.PElim Require Import PElimEliminators.
From MetaRocq.PCUIC Require PCUICAst PCUICGuard PCUICTyping PCUICCases PCUICCumulativitySpec PCUICCumulSize.
From MetaRocq.Recursion.Translation Require Import PCUICToPElim PCUICToPElimLemmas.
From MetaRocq.Common Require Import config.
From MetaRocq.Recursion.Specification Require Import PCUICToPElimSpecification.

Local Lemma map_option_out_map_Some {A B} (f : A -> option B) l l' :
  map_option_out (map f l) = Some l' -> All2 (fun a b => f a = Some b) l l'.
Proof.
  induction l in l' |- *; cbn.
  - intros [= <-]. constructor.
  - destruct (f a) eqn:e; [|discriminate].
    destruct map_option_out eqn:e'; [|discriminate].
    intros [= <-]. constructor; auto.
Qed.

Local Lemma All2_map_option_out {A B} (f : A -> option B) l l' :
  All2 (fun a b => f a = Some b) l l' -> map_option_out (map f l) = Some l'.
Proof. induction 1; cbn; auto. rw r IHX //. Qed.

(** A completed empty declaration admits only component zero. Temporary
    arities views can have other components, but no elimination permissions. *)
Lemma formed_source_block_admitted P Σ kn mib :
  PCUICAst.PCUICGlobalMaps.on_inductive
    (pc := empty_positivity_criterion) P Σ kn mib ->
  admit_inductive mib = true.
Proof.
  intros formed. destruct (PCUICAst.PCUICGlobalMaps.on_inductive_positive formed)
    as [staged|accepted].
  - apply orb_true_iff. right.
    rewrite <- staged at 1. unfold arities_only.
    cbn [PCUICAst.PCUICEnvironment.arities_decl].
    rewrite forallb_map. apply forallb_forall. intros. reflexivity.
  - apply orb_true_iff. left. exact (unbox accepted).
Qed.

Lemma admitted_source_component_empty mib i idecl :
  admit_inductive mib = true ->
  nth_error mib.(PCUICAst.PCUICEnvironment.ind_bodies) i = Some idecl ->
  idecl.(PCUICAst.PCUICEnvironment.ind_ctors) = [].
Proof.
  unfold admit_inductive. intros admitted selected.
  apply orb_true_iff in admitted as [empty|staged].
  - destruct mib.(PCUICAst.PCUICEnvironment.ind_bodies) as [|component [|other rest]];
      cbn in empty; try discriminate.
    destruct i as [|i]; [|now destruct i].
    cbn in selected. injection selected as <-.
    now destruct component.(PCUICAst.PCUICEnvironment.ind_ctors).
  - unfold arities_only in staged. destruct mib.(PCUICAst.PCUICEnvironment.ind_variance);
      try discriminate.
    apply forallb_forall with (x := idecl) in staged; [|eapply nth_error_In; exact selected].
    destruct idecl.(PCUICAst.PCUICEnvironment.ind_kelim),
      idecl.(PCUICAst.PCUICEnvironment.ind_ctors),
      idecl.(PCUICAst.PCUICEnvironment.ind_projs); try discriminate; reflexivity.
Qed.

(** Constructor rejection can be read in the declaration's original
    prefix. No weakening of its arity typing judgment is needed. *)
Lemma declared_source_block_admitted {cf : checker_flags} {gc : PCUICGuard.GuardChecker}
    Σ kn mib :
  @PCUICTyping.wf empty_positivity_criterion cf gc Σ ->
  PCUICAst.PCUICEnvironment.lookup_env Σ kn =
    Some (PCUICAst.PCUICEnvironment.InductiveDecl mib) ->
  admit_inductive mib = true.
Proof.
  intros formed found.
  destruct (PCUICAst.PCUICGlobalMaps.lookup_on_global_env formed found)
    as [prefix [prefix_formed [extension checked]]].
  cbn in checked. eapply formed_source_block_admitted. exact checked.
Qed.

(** Source rules requiring a declared constructor are impossible in the
    AlwaysReject fragment. This covers projections and iota as well. *)
Lemma source_constructor_absent {cf : checker_flags} {gc : PCUICGuard.GuardChecker}
    Σ ind k mib idecl cdecl :
  @PCUICTyping.wf empty_positivity_criterion cf gc Σ ->
  PCUICAst.PCUICLookup.declared_constructor Σ (ind, k) mib idecl cdecl -> False.
Proof.
  intros formed [[declared selected] constructor_at].
  pose proof (PCUICTyping.declared_minductive_to_gen
    (wfΣ := formed) declared) as found.
  destruct (PCUICAst.PCUICGlobalMaps.lookup_on_global_env formed found)
    as [prefix [prefix_formed [extension checked]]].
  cbn in checked, selected, constructor_at.
  pose proof (admitted_source_component_empty _ _ _
    (formed_source_block_admitted _ _ _ _ checked) selected) as constructors.
  rw constructors in constructor_at.
  now destruct k.
Qed.

Local Definition empty_component (idecl : one_inductive_body) : bool :=
  match idecl.(ind_ctors), idecl.(ind_projs) with
  | [], [] => true
  | _, _ => false
  end.

Section EmptyPayload.
Context {cf : checker_flags} (Σ : global_env).
Context (formed : PElimTyping.wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses Σ).

(** Every declared target component has an empty constructor and projection list. *)
Lemma target_declared_block_empty kn mib :
  PElimLookup.declared_minductive Σ kn mib ->
  forallb empty_component mib.(ind_bodies).
Proof.
  intros declared.
  assert (found : lookup_env Σ kn = Some (InductiveDecl mib)).
  { apply lookup_global_Some_iff_In_NoDup; [|exact declared].
    eapply PElimGlobalMaps.NoDup_on_global_decls. exact formed.2. }
  destruct (PElimGlobalMaps.lookup_on_global_env formed found)
    as [prefix [_ [_ checked]]].
  apply All_forallb. eapply All_impl; [exact (formed_block_empty_components _ _ _ _ checked)|].
  intros idecl [constructors projections]. unfold empty_component.
  now rewrite constructors projections.
Qed.

(** The target weakening and substitution proofs can discard constructor rules. *)
Lemma target_declared_constructor_absent c mib idecl cdecl :
  ~ PElimLookup.declared_constructor Σ c mib idecl cdecl.
Proof.
  destruct c as [ind k].
  exact (empty_positivity_no_declared_constructor Σ formed ind k mib idecl cdecl).
Qed.
End EmptyPayload.

(** The source checks give the parameter, index, and binder counts needed
    by the empty-case callback. Index lets count only as predicate binders. *)
Lemma source_case_counts {cf : checker_flags} {gc : PCUICGuard.GuardChecker}
    Σ Γ ci p ps mib idecl indices :
  PCUICAst.PCUICEnvironment.context_assumptions mib.(PCUICAst.PCUICEnvironment.ind_params) =
    mib.(PCUICAst.PCUICEnvironment.ind_npars) ->
  PCUICCumulativitySpec.case_side_conditions
    (fun Σ Γ => PCUICAst.PCUICEnvTyping.All_local_env
      (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing Σ)) Γ) PCUICTyping.typing
    Σ Γ ci p ps mib idecl indices (PCUICCases.case_predicate_context ci.(ci_ind) mib idecl p) ->
  (#|p.(PCUICAst.pparams)| =
    PCUICAst.PCUICEnvironment.context_assumptions mib.(PCUICAst.PCUICEnvironment.ind_params)) ×
  (#|p.(PCUICAst.pindices)| =
    PCUICAst.PCUICEnvironment.context_assumptions idecl.(PCUICAst.PCUICEnvironment.ind_indices)) ×
  (#|p.(PCUICAst.pcontext)| = S #|idecl.(PCUICAst.PCUICEnvironment.ind_indices)|).
Proof.
  intros number side. destruct side.
  pose proof (PCUICCases.wf_predicate_length_pars wf_pred) as params.
  pose proof (PCUICTyping.ctx_inst_length ind_inst) as spine.
  unfold PCUICCumulativitySpec.ind_telescope in spine.
  rw List.length_app PCUICAst.PCUICEnvironment.context_assumptions_rev
    PCUICAst.PCUICEnvironment.context_assumptions_subst_instance in spine.
  unfold app_context in spine.
  rw PCUICAst.PCUICEnvironment.context_assumptions_app in spine.
  split; [lia|]. split; [rw indices_eq; lia|].
  exact (PCUICCases.wf_predicate_length_pcontext wf_pred).
Qed.

(** A fresh target extension retains the declarations used by the case handler. *)
Lemma empty_positivity_term_preserves_success Σ Σ' t tE :
  NoDup (map fst Σ'.1.(declarations)) ->
  extends Σ.1 Σ'.1 ->
  translate_term translate_case reject_recursive_block reject_recursive_block Σ t = Some tE ->
  translate_term translate_case reject_recursive_block reject_recursive_block Σ' t = Some tE.
Proof.
  intros fresh extension.
  apply translate_reject_term_preserves_success.
  intros kn declaration found.
  exact (lookup_env_extends_NoDup _ _ _ _ fresh found extension).
Qed.

(** Expanding and substituting parameter lets preserves the shape of each
    component's predicate telescope, including its index lets. *)
Lemma motive_arguments_length ind mib idecl u params :
  #|motive_arguments ind mib idecl u params| = S #|idecl.(ind_indices)|.
Proof.
  unfold motive_arguments.
  rw subst_context_length expand_lets_ctx_length.
  unfold PElimEmptySignature.argument_context.
  cbn [length]. now rw subst_instance_length.
Qed.

(** The case handler succeeds once lookup, permissions, and telescope lengths
    have been established. These conditions do not require target typing. *)
Lemma empty_case_succeeds Σ ind u s names params indices result scrutinee mib idecl :
  PElimLookup.lookup_inductive Σ.1 ind = Some (mib, idecl) ->
  (match mib.(ind_finite) with CoFinite => false | _ => true end) = true ->
  pelim_empty_positivity_checker Σ ind.(inductive_mind) mib = true ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  #|params| = context_assumptions mib.(ind_params) ->
  #|indices| = context_assumptions idecl.(ind_indices) ->
  #|names| = #|motive_arguments ind mib idecl u params| ->
  ∑ output, translate_empty_case Σ ind u s names params indices result scrutinee =
    Some output.
Proof.
  intros found finite eligible allowed parameter_count index_count name_count.
  unfold translate_empty_case.
  rw found. cbn.
  now rw finite eligible allowed parameter_count index_count name_count !Nat.eqb_refl; eexists.
Qed.

Section CaseSuccess.
Context (ΣE : global_env_ext).
Local Abbreviation trans :=
  (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).

Lemma translated_context_counts Γ ΓE depth :
  DeclarationTranslation.translate_context (fun _ => trans) depth Γ = Some ΓE ->
  #|Γ| = #|ΓE| × Source.context_assumptions Γ = context_assumptions ΓE.
Proof.
  intros translated.
  pose proof ((ContextLemmas.translate_context_declarations trans depth _ _).1 translated) as decls.
  clear translated.
  induction decls as [|[na [body|] A s] dE Γ ΓE decl rest [length_eq assumptions_eq]];
    [now split| |].
  all: unfold ContextLemmas.Translation.translate_decl in decl.
  all: cbn [decl_type decl_body decl_sort decl_name] in decl.
  all: destruct (trans A) as [AE|]; [|discriminate].
  all: cbn [bind] in decl.
  - destruct (trans body) as [bodyE|]; [|discriminate].
    injection decl as <-. cbn. now rw length_eq assumptions_eq.
  - injection decl as <-. cbn. now rw length_eq assumptions_eq.
Qed.

Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (formed : PElimTyping.wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses ΣE.1).

(** The callback's checks follow from declaration lookup and the source case
    certificate. Success is independent of typing the generated application. *)
Lemma empty_case_from_source_success Σ Γ ci p ps mib idecl indices mibE ideclE
    paramsE indicesE resultE scrutineeE :
  (* The lookup and telescope translations identify the target declaration. *)
  PElimLookup.lookup_inductive ΣE.1 ci.(ci_ind) = Some (mibE, ideclE) ->
  translate_context translate_case reject_recursive_block reject_recursive_block ΣE
    mib.(Source.ind_params) = Some mibE.(ind_params) ->
  DeclarationTranslation.translate_context (fun _ => trans) #|mib.(Source.ind_params)|
    idecl.(Source.ind_indices) = Some ideclE.(ind_indices) ->
  mibE.(ind_finite) = mib.(Source.ind_finite) ->
  (forall s, is_allowed_ind_elimination idecl.(Source.ind_kelim) s ->
    forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) s)
      mibE.(ind_bodies)) ->
  (* Source typing checks fix the number of supplied terms and binders. *)
  Source.context_assumptions mib.(Source.ind_params) = mib.(Source.ind_npars) ->
  PCUICCumulativitySpec.case_side_conditions
    (fun Σ Γ => PCUICAst.PCUICEnvTyping.All_local_env
      (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing Σ)) Γ) PCUICTyping.typing
    Σ Γ ci p ps mib idecl indices (PCUICCases.case_predicate_context ci.(ci_ind) mib idecl p) ->
  All2 (fun t tE => trans t = Some tE) p.(PCUICAst.pparams) paramsE ->
  All2 (fun t tE => trans t = Some tE) p.(PCUICAst.pindices) indicesE ->
  ∑ output, translate_empty_case ΣE ci.(ci_ind) p.(PCUICAst.puinst) p.(PCUICAst.psort)
    (map decl_name p.(PCUICAst.pcontext)) paramsE indicesE resultE scrutineeE = Some output.
Proof.
  intros lookup_at params_at indices_at finite_at elimination count side params indices'.
  destruct (source_case_counts _ _ _ _ _ _ _ _ count side)
    as [param_count [index_count name_count]].
  destruct (PElimLookup.lookup_inductive_declared_gen lookup_at) as [declared selected].
  assert (declaredE : PElimLookup.declared_minductive ΣE.1 ci.(ci_ind).(inductive_mind) mibE).
  { eapply lookup_global_Some_if_In. exact declared. }
  pose proof (target_declared_block_empty _ formed _ _ declaredE) as empty.
  destruct side.
  assert (permitted : forallb (fun component =>
    is_allowed_ind_elimination component.(ind_kelim) p.(PCUICAst.psort)) mibE.(ind_bodies)).
  { apply elimination. now rw sort_eq. }
  assert (member : In ideclE mibE.(ind_bodies)) by (eapply nth_error_In; exact selected).
  pose proof (proj1 (forallb_forall _ _) permitted ideclE member) as allowed.
  assert (completed : ideclE.(ind_kelim) <> None).
  { intro absent. now rw absent in allowed. }
  pose proof (empty_positivity_declared_singleton _ formed ci.(ci_ind) _ _ (conj declaredE selected) completed)
    as singleton.
  eapply empty_case_succeeds; [exact lookup_at| | |exact allowed| | |].
  - rw finite_at. destruct mib.(Source.ind_finite); [reflexivity|discriminate|reflexivity].
  - unfold pelim_empty_positivity_checker. rewrite singleton. cbn.
    pose proof (proj1 (forallb_forall _ _) empty ideclE member) as ctors.
    unfold empty_component in ctors. now destruct ideclE.(ind_ctors).
  - destruct (translated_context_counts _ _ 0 params_at) as [_ same_assumptions].
    now rw -(All2_length params) param_count same_assumptions.
  - destruct (translated_context_counts _ _ _ indices_at) as [_ same_assumptions].
    now rw -(All2_length indices') index_count same_assumptions.
  - destruct (translated_context_counts _ _ _ indices_at) as [same_length _].
    now rw length_map name_count same_length motive_arguments_length.
Qed.
End CaseSuccess.

Section EmptyCaseResult.
Context {cf : checker_flags} (ΣE : global_env_ext).
Context (formed : PElimTyping.wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses ΣE.1).
Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation context_at := (DeclarationTranslation.translate_context (fun _ => trans)).
Local Abbreviation related := (fun t tE => trans t = Some tE).

(** Relate the translated source case type to the application of its
    single generated motive, and identify the emitted eliminator spine. *)
Lemma translate_reject_case_result ind mib mibE idecl ideclE p
    paramsE indicesE bodyE scrutinee scrutineeE output :
  context_at 0 mib.(Source.ind_params) = Some mibE.(ind_params) ->
  context_at #|mib.(Source.ind_params)| idecl.(Source.ind_indices) =
    Some ideclE.(ind_indices) ->
  idecl.(Source.ind_sort) = ideclE.(ind_sort) ->
  idecl.(Source.ind_relevance) = ideclE.(ind_relevance) ->
  subst_instance_instance p.(PCUICAst.puinst) (abstract_instance mib.(Source.ind_universes)) =
    p.(PCUICAst.puinst) ->
  PElimLookup.lookup_inductive ΣE.1 ind = Some (mibE, ideclE) ->
  All2 related p.(PCUICAst.pparams) paramsE ->
  All2 related p.(PCUICAst.pindices) indicesE ->
  related p.(PCUICAst.preturn) bodyE ->
  related scrutinee scrutineeE ->
  translate_empty_case ΣE ind p.(PCUICAst.puinst) p.(PCUICAst.psort)
    (forget_types p.(PCUICAst.pcontext)) paramsE indicesE bodyE scrutineeE = Some output ->
  let s := p.(PCUICAst.psort) in
  let u := p.(PCUICAst.puinst) in
  let focused := map2 set_binder_name (forget_types p.(PCUICAst.pcontext))
    (motive_arguments ind mibE ideclE u paramsE) in
  let motive := it_mkLambda_or_LetIn focused (tSort s) (Sort.super s) bodyE in
  let result_type := mkApps motive
    (app_spine focused (Sort.super s) (tSort s) (indicesE ++ [scrutineeE])) in
  let motives := [motive] in
  related (PCUICCumulativitySpec.case_type
    (PCUICCases.case_predicate_context ind mib idecl p) p p.(PCUICAst.pindices) scrutinee)
    result_type ×
  output = mkApps (tElim ind u s)
    (app_spine (PElimEmptySignature.eliminator_context ind mibE ideclE u s)
      s (PElimEmptySignature.result_type ind mibE ideclE u s)
      (paramsE ++ motives ++ indicesE ++ [scrutineeE])).
Proof.
  intros params indices sorts relevance instance lookup params_at indices_at body_at scrutinee_at
    success s u focused motive result_type motives.
  split.
  - pose proof (translate_reject_case_predicate_context ΣE formed ind mib mibE idecl ideclE p paramsE
      params indices sorts relevance instance params_at) as predicate_at.
    unfold result_type, motive, focused, u, s.
    eapply translate_case_result.
    + intros values valuesE k value translated.
      now apply translate_reject_term_subst.
    + exact ((ContextLemmas.translate_context_declarations trans 0 _ _).1 predicate_at).
    + exact body_at.
    + exact indices_at.
    + exact scrutinee_at.
  - unfold translate_empty_case in success.
    rw lookup in success. cbn [bind option_monad] in success.
    destruct ((match ind_finite mibE with CoFinite => false | _ => true end) &&
      pelim_empty_positivity_checker ΣE ind.(inductive_mind) mibE &&
      is_allowed_ind_elimination ideclE.(ind_kelim) p.(PCUICAst.psort) &&
      Nat.eqb #|paramsE| (context_assumptions mibE.(ind_params)) &&
      Nat.eqb #|indicesE| (context_assumptions ideclE.(ind_indices))); [|discriminate].
    destruct (Nat.eqb #|forget_types p.(PCUICAst.pcontext)|
      #|motive_arguments ind mibE ideclE p.(PCUICAst.puinst) paramsE|); [|discriminate].
    now injection success as <-.
Qed.
End EmptyCaseResult.

Section SignatureClosure.
Context {cf : checker_flags} (Σ : global_env_ext).
Context (formed : PElimTyping.wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses Σ.1).

(** Signature closure follows from the declared parameter and index telescopes. *)
Lemma target_eliminator_type_closed mib ind idecl u s ty :
  PElimLookup.declared_inductive Σ.1 ind mib idecl ->
  generate_eliminator_type empty_positivity_induction_hypotheses Σ mib ind u s = Some ty ->
  closedn 0 ty.
Proof.
  intros declared generated.
  destruct (native_empty_eliminator_type_inv Σ.1 formed Σ mib ind idecl u s ty
    declared generated) as [_ ->].
  destruct declared as [declared selected].
  apply (lookup_global_Some_iff_In_NoDup _ _ _) in declared.
  2: { eapply PElimGlobalMaps.NoDup_on_global_decls. exact formed.2. }
  apply empty_eliminator_signature_closed; [exact selected|].
  intros component member.
  eapply declared_inductive_arity_context_closed; [exact formed|exact declared|exact member].
Qed.
End SignatureClosure.

Section MotiveTyping.
Context {cf : checker_flags}.

Local Abbreviation typed :=
  (PElimTyping.typing empty_positivity_induction_hypotheses).

(** Close a motive over its own predicate telescope. This applies to the
    focused return type and to the sibling identity codomains alike. *)
Lemma empty_motive_typed Σ Γ Δ body s :
  (forall Γ' na sd value A T q,
    typed Σ (vdef na sd value A :: Γ') T (tSort q) ->
    typed Σ Γ' (subst [value] 0 T) (tSort q)) ->
  All (fun d : context_decl => PElimLookup.wf_sort Σ d.(decl_sort)) Δ ->
  PElimLookup.wf_sort Σ s ->
  typed Σ (Γ ,,, Δ) body (tSort s) ->
  typed Σ Γ (it_mkLambda_or_LetIn Δ (tSort s) (Sort.super s) body)
    (it_mkProd_or_LetIn Δ (Sort.super s) (tSort s)).
Proof.
  intros subst_let telescope wf_result body_typed.
  eapply PElimAnnotatedSpine.type_annotated_lambda_prod.
  - exact subst_let.
  - exact telescope.
  - now apply PElimAnnotatedSpine.wf_sort_super.
  - exact body_typed.
  - apply PElimTyping.type_Sort; [|exact wf_result].
    exact (@PElimTypingProperties.typing_wf_local cf empty_positivity_induction_hypotheses Σ _ _ _ body_typed).
Qed.

(** The unused motive's return type is at the same sort as the focused
    result. The lifted judgment is the local weakening obligation. *)
Lemma identity_motive_codomain_sorted Σ Γ A s :
  typed Σ Γ A (tSort s) ->
  typed Σ (vass (mkBindAnn nAnon (relevance_of_sort s)) s A :: Γ)
    (lift0 1 A) (tSort s) ->
  typed Σ Γ (tProd (mkBindAnn nAnon (relevance_of_sort s)) s s A (lift0 1 A))
    (tSort s).
Proof.
  intros domain codomain.
  assert (binder : PElimEnvTyping.lift_typing typed Σ Γ
    (j_vass_s (mkBindAnn nAnon (relevance_of_sort s)) A s)).
  { split; [exact tt|].
    exists s. split; [exact domain|]. constructor. now split. }
  pose proof (PElimTyping.type_Prod _ _ _ _ _ _ _ _ binder codomain) as product.
  now rw sort_of_product_idem in product.
Qed.

(** Once the result types compare under the sibling binders, the identity
    codomains compare by the ordinary rule for dependent products. *)
Lemma identity_motive_codomain_compares Σ Γ A A' s s' :
  let na := mkBindAnn nAnon (relevance_of_sort s) in
  let na' := mkBindAnn nAnon (relevance_of_sort s') in
  eq_binder_annot na na' ->
  compare_sort (PElimLookup.global_ext_constraints Σ) Conv s s' ->
  PElimLookup.wf_sort Σ s' ->
  typed Σ Γ A (tSort s) ->
  PElimCumulativitySpec.convSpec0 empty_positivity_induction_hypotheses typed Σ Γ A A' (tSort s) ->
  PElimCumulativitySpec.convSpec0 empty_positivity_induction_hypotheses typed Σ (vass na s A :: Γ)
    (lift0 1 A) (lift0 1 A') (tSort s) ->
  PElimCumulativitySpec.convSpec0 empty_positivity_induction_hypotheses typed Σ Γ
    (tProd na s s A (lift0 1 A)) (tProd na' s' s' A' (lift0 1 A')) (tSort s).
Proof.
  intros na na' relevance sorts wellformed domain compared lifted.
  assert (binder : PElimEnvTyping.lift_typing typed Σ Γ (j_vass_s na A s)).
  { split; [exact tt|].
    exists s. split; [exact domain|]. constructor. now split. }
  pose proof (PElimCumulativitySpec.conv_Prod _ _ _ _ na na'
    A A' (lift0 1 A) (lift0 1 A') s s' s s'
    relevance sorts wellformed sorts wellformed binder compared lifted) as product.
  now rw sort_of_product_idem in product.
Qed.

(** Type the eliminator head once its generated signature has been sorted. *)
Lemma empty_eliminator_head_typed Σ Γ ind u s mib idecl q :
  PElimEnvTyping.All_local_env (PElimEnvTyping.lift_typing1 (typed Σ)) Γ ->
  PElimLookup.declared_inductive Σ.1 ind mib idecl ->
  PElimLookup.consistent_instance_ext Σ mib.(ind_universes) u ->
  PElimLookup.wf_sort Σ s ->
  forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) s)
    mib.(ind_bodies) = true ->
  (match mib.(ind_finite) with CoFinite => false | _ => true end) = true ->
  All (fun component => component.(ind_ctors) = []) mib.(ind_bodies) ->
  typed Σ Γ (PElimEmptySignature.eliminator_type ind mib idecl u s) (tSort q) ->
  typed Σ Γ (tElim ind u s) (PElimEmptySignature.eliminator_type ind mib idecl u s).
Proof.
  intros local [declared selected] instance sorted permissions finite constructors signature.
  eapply PElimTyping.type_Elim with (mib := mib) (idecl := idecl) (q := q);
    try eassumption.
  - now split.
  - now apply native_empty_eliminator_type.
Qed.

End MotiveTyping.

Section ComputedMotivesTyping.
Import PElimTyping PElimTypingProperties PElimAnnotatedSpine PElimEnvTyping PElimLookup.
Context {cf : checker_flags} (Σ : global_env_ext) (Γ : context).
Local Abbreviation typing := (PElimTyping.typing
  empty_positivity_induction_hypotheses).
Local Abbreviation typed := (typing Σ).
Local Abbreviation formed := (All_local_env (lift_typing1 typed)).
Local Abbreviation sorts_valid := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).
Context (subst_let_sorted : forall Γ' na sd value A T q,
  typed (vdef na sd value A :: Γ') T (tSort q) ->
  typed Γ' (subst [value] 0 T) (tSort q)).

Local Lemma renamed_motive_sorts raw named :
  All2 same_decl_up_to_name raw named -> sorts_valid raw -> sorts_valid named.
Proof.
  intros names sorts. eapply All2_All_right.
  - exact (All2_All_mix_left sorts names).
  - intros left right [sort_ok [_ [_ [<- _]]]]. exact sort_ok.
Qed.

(** The focused motive uses the names kept on the source predicate. Its
    product type compares with the product of the declared component. *)
Lemma focused_motive_at_declared_product raw named body s :
  All2 same_decl_up_to_name raw named ->
  formed (Γ ,,, raw) ->
  sorts_valid raw ->
  wf_sort Σ s ->
  typed (Γ ,,, named) body (tSort s) ->
  typed Γ (it_mkLambda_or_LetIn named (tSort s) (Sort.super s) body)
    (it_mkProd_or_LetIn raw (Sort.super s) (tSort s)).
Proof.
  intros names raw_ctx raw_sorts s_ok body_typed.
  pose proof (renamed_motive_sorts raw named names raw_sorts) as named_sorts.
  pose proof (empty_motive_typed Σ Γ named body s subst_let_sorted named_sorts s_ok body_typed) as typed_motive.
  assert (reverse_names : All2 same_decl_up_to_name named raw).
  { eapply All2_symmetry; [|exact names].
    intros d d' [body_eq [type_eq [sort_eq relevance_eq]]].
    unfold same_decl_up_to_name, eq_binder_annot in *.
    repeat split; symmetry; assumption. }
  assert (raw_sorted : typed (Γ ,,, raw) (tSort s) (tSort (Sort.super s)))
    by (now apply type_Sort).
  assert (named_sorted : typed (Γ ,,, named) (tSort s) (tSort (Sort.super s))).
  { apply type_Sort; [|exact s_ok].
    exact (typing_wf_local _ _ _ _ _ body_typed). }
  eapply type_Conv; [exact typed_motive| |].
  - eapply type_annotated_prod; [exact raw_sorts|now apply wf_sort_super|exact raw_sorted].
  - rw (same_decls_sort_of_prod _ _ _ names).
    eapply cumul_annotated_prod_names; [exact reverse_names|exact named_sorts|
      now apply wf_sort_super|exact named_sorted|now apply conv_Refl].
Qed.

End ComputedMotivesTyping.


(** Structural translation preserves both ways of forming a block. *)
Lemma empty_block_positivity P Σ ΣE kn mib mibE :
  PCUICAst.PCUICGlobalMaps.on_inductive (pc := empty_positivity_criterion)
    P Σ kn mib ->
  mibE.(Target.ind_variance) = mib.(Source.ind_variance) ->
  All2 (fun src dst => dst.(Target.ind_kelim) = src.(Source.ind_kelim))
    mib.(Source.ind_bodies) mibE.(Target.ind_bodies) ->
  (forall idecl, In idecl mibE.(Target.ind_bodies) ->
    idecl.(Target.ind_ctors) = [] /\ idecl.(Target.ind_projs) = []) ->
  (Target.arities_decl mibE = mibE) +
    @PElimGlobalMaps.positive_inductive pelim_empty_positivity_criterion ΣE kn mibE.
Proof.
  intros formed variance permissions empty.
  destruct (PCUICAst.PCUICGlobalMaps.on_inductive_positive formed) as [staged|positive].
  - left.
    assert (no_variance : mibE.(Target.ind_variance) = None).
    { rewrite variance. now apply (f_equal Source.ind_variance) in staged. }
    assert (no_elimination : forall component, In component mibE.(Target.ind_bodies) ->
      component.(Target.ind_kelim) = None).
    { intros component member. apply In_nth_error in member as [i at_i].
      destruct (All2_nth_error_Some_r _ _ permissions at_i) as [src [at_src kelim]].
      rewrite kelim. apply nth_error_In in at_src.
      rewrite <- staged in at_src. cbn [Source.arities_decl Source.ind_bodies] in at_src.
      apply in_map_iff in at_src as [original [<- _]]. reflexivity. }
    destruct mibE as [finite npars npars_rec params bodies universes target_variance].
    clear variance. cbn in *. subst target_variance.
    unfold Target.arities_decl; cbn. f_equal.
    rewrite <- (map_id bodies) at 2. apply map_ext_in.
    intros component member. destruct (empty component member) as [ctors projs].
    pose proof (no_elimination component member) as kelim.
    destruct component; cbn in *; now subst.
  - right. constructor.
    change (singleton_constructor_free Target.ind_ctors mibE.(Target.ind_bodies) = true).
    pose proof (unbox positive) as accepted.
    unfold empty_positivity_checker, singleton_constructor_free in accepted.
    pose proof (All2_length permissions) as count.
    destruct mib.(Source.ind_bodies) as [|component [|other rest]]; try discriminate.
    destruct mibE.(Target.ind_bodies) as [|target [|other rest]]; cbn in count; try discriminate.
    cbn. now rewrite (proj1 (empty target (or_introl eq_refl))).
Qed.

Section DeclarationStep.
Context {cf : checker_flags}.
Context (source_judgment : Source.global_env_ext -> Source.context ->
  judgment_ sort PCUICAst.term -> Type).
Context (target_judgment : Target.global_env_ext -> Target.context ->
  judgment_ sort PElimAst.term -> Type).
Context (Σ : Source.global_env_ext) (ΣE : Target.global_env_ext).

Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).

(** The AlwaysReject declaration step uses only parameter and arity judgments
    translated against the prior prefix. *)
Lemma empty_positivity_inductive_declaration kn mib paramsE :
  PCUICAst.PCUICGlobalMaps.on_inductive (pc := empty_positivity_criterion)
    source_judgment Σ kn mib ->
  translate_context translate_case reject_recursive_block reject_recursive_block ΣE
    mib.(Source.ind_params) = Some paramsE ->
  PElimGlobalMaps.on_context target_judgment ΣE paramsE ->
  (forall i idecl, nth_error mib.(Source.ind_bodies) i = Some idecl ->
    ∑ arity, trans idecl.(Source.ind_type) = Some arity ×
      target_judgment ΣE [] (TypRel arity rel_of_Type)) ->
  ∑ mibE,
    translate_global_decl translate_case reject_recursive_block reject_recursive_block
      admit_inductive (fun mib => mib) ΣE kn (Source.InductiveDecl mib) =
      Some (Target.InductiveDecl mibE) ×
    PElimGlobalMaps.on_inductive (pc := pelim_empty_positivity_criterion) target_judgment ΣE kn mibE.
Proof.
  intros formed params params_formed arities.
  assert (empty_arities : forall i idecl, nth_error mib.(Source.ind_bodies) i = Some idecl ->
    idecl.(Source.ind_ctors) = [] × idecl.(Source.ind_projs) = [] ×
    ∑ arity, trans idecl.(Source.ind_type) = Some arity ×
      target_judgment ΣE [] (TypRel arity rel_of_Type)).
  { intros i idecl selected.
    pose proof (Alli_nth_error _ _ _ _ _ _ (PCUICAst.PCUICGlobalMaps.onInductives formed)
      selected) as component.
    cbn [Nat.add] in component.
    pose proof (admitted_source_component_empty _ _ _
      (formed_source_block_admitted _ _ _ _ formed) selected) as ctors.
    assert (projs : idecl.(Source.ind_projs) = []).
    { pose proof (PCUICAst.PCUICGlobalMaps.onProjections component) as checked_projs.
      rw ctors in checked_projs.
      destruct idecl.(Source.ind_projs); [reflexivity|contradiction]. }
    split; [exact ctors|]. split; [exact projs|]. exact (arities i idecl selected). }
  destruct (translate_empty_inductive_formation source_judgment target_judgment translate_case
    reject_recursive_block reject_recursive_block Σ ΣE kn mib paramsE formed params
    params_formed empty_arities (fun mibE => empty_block_positivity _ _ _ _ _ _ formed))
    as [mibE [block [block_formed block_empty]]].
  exists ((fun mib => mib) mibE). split.
  - cbn [translate_global_decl].
    now rw (formed_source_block_admitted _ _ _ _ formed) block.
  - exact block_formed.
Qed.
End DeclarationStep.

From MetaRocq.Recursion.Translation Require Import PCUICToPElimCorrect.

Section FromLocalTyping.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : global_env_ext).

Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation source_judgment := (PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing).
Local Abbreviation target_judgment := (PElimEnvTyping.lift_typing
  (PElimTyping.typing empty_positivity_induction_hypotheses)).
Local Abbreviation target_positivity := pelim_empty_positivity_criterion.
Local Abbreviation local_preservation :=
  (translated_typing empty_positivity_induction_hypotheses
    translate_case reject_recursive_block reject_recursive_block ΣE).

Context (preserves_local_typing : forall Γ t A, PCUICTyping.typing Σ Γ t A ->
  local_preservation Γ t A).

(** Recover the arity witness from local typing in the empty context. *)
Lemma empty_positivity_arity_from_local_typing kn mib i idecl :
  PCUICAst.PCUICGlobalMaps.on_ind_body
    source_judgment Σ kn mib i idecl ->
  ∑ arity, trans idecl.(PCUICAst.PCUICEnvironment.ind_type) = Some arity ×
    target_judgment ΣE [] (TypRel arity rel_of_Type).
Proof.
  intros component.
  destruct (PCUICAst.PCUICGlobalMaps.onArity component) as [_ [s [sorted relevance]]].
  destruct (preserves_local_typing _ _ _ sorted)
    as [ΓE [arity [typeE [translated_context [translated [translated_type typed]]]]]].
  cbn [translate_context DeclarationTranslation.translate_context] in translated_context.
  injection translated_context as <-.
  cbn [translate_term] in translated_type. injection translated_type as <-.
  exists arity. split; [exact translated|].
  split; [exact tt|]. exists s. split; assumption.
Qed.

(** Discharge the induction premises of the widened declaration step using
    local preservation at the old prefix. *)
Lemma empty_positivity_inductive_from_local_typing kn mib :
  PCUICAst.PCUICGlobalMaps.on_inductive (pc := empty_positivity_criterion)
    source_judgment Σ kn mib ->
  ∑ mibE,
    translate_global_decl translate_case reject_recursive_block reject_recursive_block
      admit_inductive (fun mib => mib) ΣE kn
      (PCUICAst.PCUICEnvironment.InductiveDecl mib) =
      Some (PElimEnvironment.InductiveDecl mibE) ×
    PElimGlobalMaps.on_inductive (pc := target_positivity) target_judgment ΣE kn mibE.
Proof.
  intros formed.
  assert (conjoined : PCUICAst.PCUICEnvTyping.All_local_env
    (PCUICAst.PCUICEnvTyping.lift_typing_conj (PCUICTyping.typing Σ)
      local_preservation) mib.(PCUICAst.PCUICEnvironment.ind_params)).
  { eapply PCUICAst.PCUICEnvTyping.All_local_env_impl;
      [exact (PCUICAst.PCUICGlobalMaps.onParams formed)|].
    intros Γ judgment lifted. eapply PCUICAst.PCUICEnvTyping.lift_typing_impl; [exact lifted|].
    intros t A typed. split; [exact typed|]. now apply preserves_local_typing. }
  destruct (translation_local_context
    empty_positivity_induction_hypotheses translate_case
    reject_recursive_block reject_recursive_block Σ ΣE _ conjoined)
    as [paramsE [parameters typed_parameters]].
  eapply empty_positivity_inductive_declaration; [exact formed|exact parameters|exact typed_parameters|].
  intros i idecl found.
  eapply empty_positivity_arity_from_local_typing.
  exact (Alli_nth_error _ _ _ _ _ _ (PCUICAst.PCUICGlobalMaps.onInductives formed) found).
Qed.

(** A constant's type and optional body translate using the same local
    theorem. Quotient name and schema checks depend on the global correspondence. *)
Lemma empty_positivity_constant_from_local_typing kn constant :
  PCUICAst.PCUICGlobalMaps.on_constant_decl source_judgment Σ kn constant ->
  (forall constantE,
    DeclarationTranslation.translate_constant_body (fun _ => trans) constant = Some constantE ->
    PCUICAst.PCUICGlobalMaps.on_quot_decl Σ kn constant ->
    PElimGlobalMaps.on_quot_decl ΣE kn constantE) ->
  ∑ constantE,
    translate_global_decl translate_case reject_recursive_block reject_recursive_block
      admit_inductive (fun mib => mib) ΣE kn
      (PCUICAst.PCUICEnvironment.ConstantDecl constant) =
      Some (PElimEnvironment.ConstantDecl constantE) ×
    PElimGlobalMaps.on_constant_decl target_judgment ΣE kn constantE.
Proof.
  intros [[body [s [sorted [annotation]]]] [quotient]] quotient_transport.
  destruct (preserves_local_typing _ _ _ sorted)
    as [ΓE [tyE [sortE [context_translation [type_translation [sort_translation typed_type]]]]]].
  cbn [translate_context DeclarationTranslation.translate_context] in context_translation.
  injection context_translation as <-.
  cbn [translate_term] in sort_translation. injection sort_translation as <-.
  destruct constant.(PCUICAst.PCUICEnvironment.cst_body) as [value|] eqn:source_body.
  - destruct (preserves_local_typing _ _ _ body)
      as [ΓE [valueE [AE [context_translation [body_translation [translated_type typed_body]]]]]].
    cbn [translate_context DeclarationTranslation.translate_context] in context_translation.
    injection context_translation as <-.
    rw type_translation in translated_type. injection translated_type as <-.
    pose (constantE := {| PElimEnvironment.cst_type := tyE;
      PElimEnvironment.cst_body := Some valueE;
      PElimEnvironment.cst_universes := constant.(PCUICAst.PCUICEnvironment.cst_universes);
      PElimEnvironment.cst_relevance := constant.(PCUICAst.PCUICEnvironment.cst_relevance);
      PElimEnvironment.cst_quot := constant.(PCUICAst.PCUICEnvironment.cst_quot);
      PElimEnvironment.cst_height := constant.(PCUICAst.PCUICEnvironment.cst_height);
      PElimEnvironment.cst_abbrev := constant.(PCUICAst.PCUICEnvironment.cst_abbrev) |}).
    assert (translated : DeclarationTranslation.translate_constant_body (fun _ => trans)
      constant = Some constantE).
    { unfold DeclarationTranslation.translate_constant_body.
      now rw type_translation source_body body_translation. }
    exists constantE. split.
    + cbn [translate_global_decl]. unfold DeclarationTranslation.translate_global_decl.
      now rw translated.
    + split.
      * split; [exact typed_body|]. exists s. split; [exact typed_type|]. constructor. exact annotation.
      * constructor. exact (quotient_transport _ translated quotient).
  - pose (constantE := {| PElimEnvironment.cst_type := tyE;
      PElimEnvironment.cst_body := None;
      PElimEnvironment.cst_universes := constant.(PCUICAst.PCUICEnvironment.cst_universes);
      PElimEnvironment.cst_relevance := constant.(PCUICAst.PCUICEnvironment.cst_relevance);
      PElimEnvironment.cst_quot := constant.(PCUICAst.PCUICEnvironment.cst_quot);
      PElimEnvironment.cst_height := constant.(PCUICAst.PCUICEnvironment.cst_height);
      PElimEnvironment.cst_abbrev := constant.(PCUICAst.PCUICEnvironment.cst_abbrev) |}).
    assert (translated : DeclarationTranslation.translate_constant_body (fun _ => trans)
      constant = Some constantE).
    { unfold DeclarationTranslation.translate_constant_body.
      now rw type_translation source_body. }
    exists constantE. split.
    + cbn [translate_global_decl]. unfold DeclarationTranslation.translate_global_decl.
      now rw translated.
    + split.
      * split; [exact tt|]. exists s. split; [exact typed_type|]. constructor. exact annotation.
      * constructor. exact (quotient_transport _ translated quotient).
Qed.

End FromLocalTyping.

From MetaRocq.Utils Require Import MROption.

Section Extension.
Context (Σ Σ' : global_env_ext).
Context (preserves_lookup : forall kn declaration,
  lookup_env Σ.1 kn = Some declaration -> lookup_env Σ'.1 kn = Some declaration).

Local Abbreviation trans environment :=
  (translate_term translate_case reject_recursive_block reject_recursive_block environment).
Local Abbreviation trans_context environment :=
  (DeclarationTranslation.translate_context (fun _ => trans environment)).

Lemma reverse_context_preserves_success depth Γ ΓE :
  trans_context Σ depth Γ = Some ΓE -> trans_context Σ' depth Γ = Some ΓE.
Proof.
  apply translate_context_preserves_success_at.
  - intros ci p c brs t. exact (translate_reject_case_preserves_success Σ Σ' ci p c brs t preserves_lookup).
  - discriminate.
  - discriminate.
Qed.

Lemma reverse_constructor_preserves_success nparams ctor ctorE :
  DeclarationTranslation.translate_constructor_body (fun _ => trans Σ) nparams ctor = Some ctorE ->
  DeclarationTranslation.translate_constructor_body (fun _ => trans Σ') nparams ctor = Some ctorE.
Proof.
  unfold DeclarationTranslation.translate_constructor_body.
  destruct (trans_context Σ nparams ctor.(PCUICAst.PCUICEnvironment.cstr_args))
    as [args|] eqn:args_at; [|discriminate].
  destruct (map_option_out (map (trans Σ) ctor.(PCUICAst.PCUICEnvironment.cstr_indices)))
    as [indices|] eqn:indices_at; [|discriminate].
  destruct (trans Σ ctor.(PCUICAst.PCUICEnvironment.cstr_type)) as [ty|] eqn:type_at; [|discriminate].
  rw (reverse_context_preserves_success _ _ _ args_at)
    (map_option_out_impl _ _ _ _ (fun t tE =>
      translate_reject_term_preserves_success Σ Σ' t tE preserves_lookup) indices_at)
    (translate_reject_term_preserves_success _ _ _ _ preserves_lookup type_at).
  exact (fun h => h).
Qed.

Lemma reverse_projection_preserves_success nparams proj projE :
  DeclarationTranslation.translate_projection_body (fun _ => trans Σ) nparams proj = Some projE ->
  DeclarationTranslation.translate_projection_body (fun _ => trans Σ') nparams proj = Some projE.
Proof.
  unfold DeclarationTranslation.translate_projection_body.
  destruct (trans Σ proj.(PCUICAst.PCUICEnvironment.proj_type)) as [ty|] eqn:type_at; [|discriminate].
  now rw (translate_reject_term_preserves_success _ _ _ _ preserves_lookup type_at).
Qed.

Lemma reverse_component_preserves_success nparams nprojs idecl ideclE :
  DeclarationTranslation.translate_one_inductive_body (fun _ => trans Σ) nparams nprojs idecl = Some ideclE ->
  DeclarationTranslation.translate_one_inductive_body (fun _ => trans Σ') nparams nprojs idecl = Some ideclE.
Proof.
  unfold DeclarationTranslation.translate_one_inductive_body.
  destruct (trans_context Σ nparams idecl.(PCUICAst.PCUICEnvironment.ind_indices))
    as [indices|] eqn:indices_at; [|discriminate].
  destruct (trans Σ idecl.(PCUICAst.PCUICEnvironment.ind_type)) as [ty|] eqn:type_at; [|discriminate].
  destruct (map_option_out (map (DeclarationTranslation.translate_constructor_body
    (fun _ => trans Σ) nparams) idecl.(PCUICAst.PCUICEnvironment.ind_ctors))) as [ctors|]
    eqn:ctors_at; [|discriminate].
  destruct (map_option_out (map (DeclarationTranslation.translate_projection_body
    (fun _ => trans Σ) nprojs) idecl.(PCUICAst.PCUICEnvironment.ind_projs))) as [projs|]
    eqn:projs_at; [|discriminate].
  rw (reverse_context_preserves_success _ _ _ indices_at)
    (translate_reject_term_preserves_success _ _ _ _ preserves_lookup type_at)
    (map_option_out_impl _ _ _ _ (reverse_constructor_preserves_success nparams) ctors_at)
    (map_option_out_impl _ _ _ _ (reverse_projection_preserves_success nprojs) projs_at).
  exact (fun h => h).
Qed.

Lemma reverse_block_preserves_success mib mibE :
  DeclarationTranslation.translate_mutual_inductive_body (fun _ => trans Σ) mib = Some mibE ->
  DeclarationTranslation.translate_mutual_inductive_body (fun _ => trans Σ') mib = Some mibE.
Proof.
  unfold DeclarationTranslation.translate_mutual_inductive_body.
  destruct (trans_context Σ 0 mib.(PCUICAst.PCUICEnvironment.ind_params)) as [params|] eqn:params_at;
    [|discriminate].
  set (nparams := #|mib.(PCUICAst.PCUICEnvironment.ind_params)|).
  set (nprojs := PCUICAst.PCUICEnvironment.context_assumptions mib.(PCUICAst.PCUICEnvironment.ind_params)).
  destruct (map_option_out (map (DeclarationTranslation.translate_one_inductive_body
    (fun _ => trans Σ) nparams nprojs) mib.(PCUICAst.PCUICEnvironment.ind_bodies))) as [bodies|]
    eqn:bodies_at; [|discriminate].
  rw (reverse_context_preserves_success _ _ _ params_at)
    (map_option_out_impl _ _ _ _ (reverse_component_preserves_success nparams nprojs) bodies_at).
  exact (fun h => h).
Qed.

Lemma reverse_constant_preserves_success constant constantE :
  DeclarationTranslation.translate_constant_body (fun _ => trans Σ) constant = Some constantE ->
  DeclarationTranslation.translate_constant_body (fun _ => trans Σ') constant = Some constantE.
Proof.
  unfold DeclarationTranslation.translate_constant_body.
  destruct (trans Σ constant.(PCUICAst.PCUICEnvironment.cst_type)) as [ty|] eqn:type_at; [|discriminate].
  rw (translate_reject_term_preserves_success _ _ _ _ preserves_lookup type_at).
  destruct constant.(PCUICAst.PCUICEnvironment.cst_body) as [body|]; [|exact (fun h => h)].
  destruct (trans Σ body) as [bodyE|] eqn:body_at; [|discriminate].
  now rw (translate_reject_term_preserves_success _ _ _ _ preserves_lookup body_at).
Qed.

(** Extending the target prefix leaves successful declaration translations unchanged. *)
Lemma empty_positivity_declaration_preserves_success kn declaration declarationE :
  translate_global_decl translate_case reject_recursive_block reject_recursive_block
    admit_inductive (fun mib => mib) Σ kn declaration = Some declarationE ->
  translate_global_decl translate_case reject_recursive_block reject_recursive_block
    admit_inductive (fun mib => mib) Σ' kn declaration = Some declarationE.
Proof.
  destruct declaration as [constant|mib];
    cbn [translate_global_decl DeclarationTranslation.translate_global_decl].
  - destruct (DeclarationTranslation.translate_constant_body (fun _ => trans Σ) constant)
      as [constantE|] eqn:translated; [|discriminate].
    now rw (reverse_constant_preserves_success _ _ translated).
  - destruct (admit_inductive mib); [|discriminate].
    destruct (DeclarationTranslation.translate_mutual_inductive_body (fun _ => trans Σ) mib)
      as [mibE|] eqn:translated; [|discriminate].
    now rw (reverse_block_preserves_success _ _ translated).
Qed.

End Extension.
(** Declared constants and inductives can be replayed in the completed target
    environment. This is a consequence of the shared traversal and the
    stability of the empty-case handler under lookup extension. *)
Lemma empty_positivity_declaration_lookup Σ ΣE kn decl :
  translate_environment translate_case reject_recursive_block reject_recursive_block
    admit_inductive (fun mib => mib) Σ = Some ΣE ->
  NoDup (map fst ΣE.1.(declarations)) ->
  PCUICAst.PCUICEnvironment.lookup_env Σ.1 kn = Some decl ->
  ∑ declE, lookup_env ΣE.1 kn = Some declE ×
    translate_global_decl translate_case reject_recursive_block reject_recursive_block
      admit_inductive (fun mib => mib) ΣE kn decl = Some declE.
Proof.
  intros environment_at fresh source_at.
  eapply translate_declaration_lookup; [exact environment_at|exact source_at|].
  intros declE prefix newer shape step.
  eapply empty_positivity_declaration_preserves_success; [|exact step].
  intros name declaration found.
  eapply lookup_env_extends_NoDup; [exact fresh|exact found|].
  destruct (DeclarationLemmas.translate_environment_metadata _ _ _ environment_at)
    as [same_universes [same_retro _]].
  apply extends_decls_extends, strictly_extends_decls_extends_decls.
  split; cbn; try congruence.
  exists (newer ++ [(kn, declE)]). now rw shape -app_assoc.
Qed.

(** Source lookup recovers precisely the target declaration used by the
    case callback, along with the translations of its two telescopes. *)
Lemma empty_positivity_inductive_lookup {cf : checker_flags} Σ ΣE ind mib idecl :
  translate_environment translate_case reject_recursive_block reject_recursive_block
    admit_inductive (fun mib => mib) Σ = Some ΣE ->
  NoDup (map fst ΣE.1.(declarations)) ->
  PElimTyping.wf pelim_empty_positivity_criterion empty_positivity_induction_hypotheses ΣE.1 ->
  Source.lookup_env Σ.1 ind.(inductive_mind) = Some (Source.InductiveDecl mib) ->
  nth_error mib.(Source.ind_bodies) ind.(inductive_ind) = Some idecl ->
  ∑ mibE ideclE, PElimLookup.lookup_inductive ΣE.1 ind = Some (mibE, ideclE) ×
    translate_context translate_case reject_recursive_block reject_recursive_block ΣE
      mib.(Source.ind_params) = Some mibE.(ind_params) ×
    DeclarationTranslation.translate_context
      (fun _ => translate_term translate_case reject_recursive_block reject_recursive_block ΣE)
      #|mib.(Source.ind_params)| idecl.(Source.ind_indices) = Some ideclE.(ind_indices) ×
    mibE.(ind_universes) = mib.(Source.ind_universes) ×
    ideclE.(ind_sort) = idecl.(Source.ind_sort) ×
    mibE.(ind_finite) = mib.(Source.ind_finite) ×
    mibE.(ind_npars) = mib.(Source.ind_npars) ×
    (forall s, is_allowed_ind_elimination idecl.(Source.ind_kelim) s ->
      forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) s)
        mibE.(ind_bodies)) ×
    ideclE.(ind_relevance) = idecl.(Source.ind_relevance).
Proof.
  intros environment_at fresh formed source_at selected.
  destruct (empty_positivity_declaration_lookup _ _ _ _ environment_at fresh source_at)
    as [declE [target_at translated]].
  cbn [translate_global_decl] in translated.
  destruct (admit_inductive mib); [|discriminate].
  destruct (DeclarationTranslation.translate_mutual_inductive_body
    (fun _ => translate_term translate_case reject_recursive_block reject_recursive_block ΣE) mib)
    as [raw|] eqn:raw_at; [|discriminate].
  injection translated as <-.
  destruct (translate_inductive_component_at _ _ _ _ _ raw_at selected)
    as [idecl_raw [raw_selected [params_at [indices_at [same_kelim [same_univs [same_sort [same_finite [same_npars same_relevance]]]]]]]]].
  exists raw, idecl_raw. split.
  - unfold PElimLookup.lookup_inductive, PElimLookup.lookup_inductive_gen,
      PElimLookup.lookup_minductive_gen.
    now rw target_at raw_selected.
  - split; [exact params_at|]. split; [exact indices_at|].
    split; [exact same_univs|]. split; [exact same_sort|].
    split; [exact same_finite|]. split; [exact same_npars|]. split; [|exact same_relevance].
    intros s allowed. rewrite <- same_kelim in allowed.
    assert (completed : idecl_raw.(ind_kelim) <> None).
    { intro absent. now rewrite absent in allowed. }
    assert (declared : PElimLookup.declared_inductive ΣE.1 ind raw idecl_raw).
    { split; [|exact raw_selected]. apply lookup_global_Some_if_In. exact target_at. }
    rewrite (empty_positivity_declared_singleton _ formed _ _ _ declared completed).
    cbn. now rewrite allowed.

Qed.

(** Quotient lifting needs an equality declaration with one constructor.
    Such a block cannot be admitted by the source criterion. *)
Lemma empty_positivity_no_quot_eq {cf : checker_flags} {gc : PCUICGuard.GuardChecker} Σ name :
  @PCUICTyping.wf empty_positivity_criterion cf gc Σ ->
  PCUICAst.PCUICGlobalMaps.quot_eq_shape Σ name -> False.
Proof.
  intros formed shape. unfold PCUICAst.PCUICGlobalMaps.quot_eq_shape in shape.
  destruct name as [kn|]; [|exact shape].
  destruct (Source.lookup_env Σ kn) as [[constant|mib]|] eqn:found; try exact shape.
  pose proof (declared_source_block_admitted Σ kn mib formed found) as admitted.
  destruct mib.(Source.ind_bodies) as [|component [|other components]] eqn:bodies; try tauto.
  assert (selected : nth_error mib.(Source.ind_bodies) 0 = Some component) by now rw bodies.
  pose proof (admitted_source_component_empty _ _ _ admitted selected) as empty.
  cbn -[Source.ind_ctors] in shape. now rw empty in shape.
Qed.

(** Instantiate quotient transport using names looked up in the complete
    translated prefix. *)
Lemma empty_positivity_quotient_formation {cf : checker_flags} {gc : PCUICGuard.GuardChecker}
    Σ ΣE kn constant constantE :
  @PCUICTyping.wf empty_positivity_criterion cf gc Σ.1 ->
  translate_environment translate_case reject_recursive_block reject_recursive_block
    admit_inductive (fun mib => mib) Σ = Some ΣE ->
  NoDup (map fst ΣE.1.(declarations)) ->
  DeclarationTranslation.translate_constant_body
    (fun _ => translate_term translate_case reject_recursive_block reject_recursive_block ΣE) constant =
    Some constantE ->
  PCUICAst.PCUICGlobalMaps.on_quot_decl Σ kn constant ->
  PElimGlobalMaps.on_quot_decl ΣE kn constantE.
Proof.
  intros formed translated fresh constant_at quotient.
  eapply translate_quot_decl; try eassumption.
  - destruct (DeclarationLemmas.translate_environment_metadata _ _ _ translated) as [_ [same_retro _]]. exact same_retro.
  - intros name d found.
    destruct (empty_positivity_declaration_lookup _ _ _ _ translated fresh found)
      as [declE [lookup replayed]].
    cbn [translate_global_decl DeclarationTranslation.translate_global_decl] in replayed.
    unfold DeclarationTranslation.translate_constant_body in replayed.
    destruct (translate_term translate_case reject_recursive_block reject_recursive_block ΣE
      d.(Source.cst_type)); [|discriminate].
    destruct d.(Source.cst_body) as [body|].
    + cbn in replayed. destruct (translate_term translate_case reject_recursive_block
        reject_recursive_block ΣE body); [|discriminate].
      injection replayed as <-. eexists. now split.
    + injection replayed as <-. eexists. now split.
  - intros name. exact (empty_positivity_no_quot_eq _ _ formed).
Qed.

Module SourceMaps := PCUICAst.PCUICGlobalMaps.

Local Abbreviation declaration_translation := (translate_global_decl translate_case
  reject_recursive_block reject_recursive_block admit_inductive (fun mib => mib)).
Local Abbreviation environment_translation := (translate_environment translate_case
  reject_recursive_block reject_recursive_block admit_inductive (fun mib => mib)).

(** The component permission update preserves the block's universe instance. *)
Lemma empty_positivity_declaration_universes ΣE kn decl declE :
  declaration_translation ΣE kn decl = Some declE ->
  universes_decl_of_decl declE = PCUICAst.universes_decl_of_decl decl.
Proof.
  destruct decl as [constant|mib].
  - cbn [translate_global_decl DeclarationTranslation.translate_global_decl].
    unfold DeclarationTranslation.translate_constant_body.
    destruct (translate_term translate_case reject_recursive_block reject_recursive_block ΣE
      constant.(Source.cst_type)); [|discriminate].
    destruct constant.(Source.cst_body) as [body|].
    + cbn. destruct (translate_term translate_case reject_recursive_block reject_recursive_block ΣE body);
        [|discriminate]. intro translated. injection translated as <-. reflexivity.
    + intro translated. injection translated as <-. reflexivity.
  - cbn [translate_global_decl].
    destruct (admit_inductive mib); [|discriminate].
    unfold DeclarationTranslation.translate_mutual_inductive_body.
    destruct (DeclarationTranslation.translate_context
      (fun _ => translate_term translate_case reject_recursive_block reject_recursive_block ΣE)
      0 mib.(Source.ind_params)); [|discriminate].
    cbn. destruct (map_option_out _); [|discriminate].
    intro translated. injection translated as <-.
    reflexivity.
Qed.

Section Formation.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Local Abbreviation source_judgment :=
  (PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing).
Local Abbreviation target_judgment := (PElimEnvTyping.lift_typing
  (PElimTyping.typing empty_positivity_induction_hypotheses)).
Local Abbreviation target_positivity := pelim_empty_positivity_criterion.
Local Existing Instance empty_positivity_criterion.
Local Abbreviation target_wf := (PElimTyping.wf_ext pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses).

Context (preserves_local_typing : forall Σ ΣE,
  @PCUICTyping.wf_ext empty_positivity_criterion cf gc Σ ->
  target_wf ΣE -> environment_translation Σ = Some ΣE ->
  forall Γ t A, PCUICTyping.typing Σ Γ t A ->
  translated_typing empty_positivity_induction_hypotheses
    translate_case reject_recursive_block reject_recursive_block ΣE Γ t A).

(** Build formation through the already translated prefix of each source
    declaration. The declaration step uses local typing preservation exactly
    at that prefix and at the declaration's own universe extension. *)
Theorem empty_positivity_environment_formation Σ :
  @PCUICTyping.wf_ext empty_positivity_criterion cf gc Σ ->
  ∑ ΣE, environment_translation Σ = Some ΣE × target_wf ΣE.
Proof.
  destruct Σ as [[univs decls retro] extension].
  intros [[global_univs source_decls] universe_ext].
  cbn in global_univs, source_decls, universe_ext.
  assert (head_step : forall kn decl prefix prefixE,
    SourceMaps.on_global_decls source_judgment univs retro ((kn, decl) :: prefix) ->
    DeclarationTranslation.translate_global_declarations declaration_translation
      univs retro prefix = Some prefixE ->
    PElimGlobalMaps.on_global_decls (pc := target_positivity) target_judgment univs retro prefixE ->
    ∑ declE,
      declaration_translation
        (mk_global_env univs prefixE retro, DeclarationTranslation.declaration_universes decl)
        kn decl = Some declE ×
      PElimGlobalMaps.on_global_decls_data (pc := target_positivity) target_judgment
        univs retro prefixE kn declE).
  { intros kn decl prefix prefixE source_prefix_added prefix_at target_prefix.
    inversion source_prefix_added as [|? ? ? source_prefix source_head]; subst.
    set (src := (Source.mk_global_env univs prefix retro, PCUICAst.universes_decl_of_decl decl)).
    set (dst := (mk_global_env univs prefixE retro, PCUICAst.universes_decl_of_decl decl)).
    assert (wf_source : @PCUICTyping.wf_ext empty_positivity_criterion cf gc src).
    { split.
      - split; assumption.
      - constructor. exact (SourceMaps.on_udecl_udecl _ _ _ _ _ _ source_head). }
    assert (wf_target : target_wf dst).
    { split.
      - split; assumption.
      - constructor. exact (SourceMaps.on_udecl_udecl _ _ _ _ _ _ source_head). }
    assert (translated_prefix : environment_translation src = Some dst).
    { unfold translate_environment, DeclarationTranslation.translate_environment,
        DeclarationTranslation.translate_global_env, src, dst.
      cbn. now rw prefix_at. }
    assert (fresh_target : NoDup (map fst prefixE)).
    { eapply PElimGlobalMaps.NoDup_on_global_decls. exact target_prefix. }
    assert (decl_step : ∑ declE, declaration_translation dst kn decl = Some declE ×
      PElimGlobalMaps.on_global_decl (pc := target_positivity) target_judgment dst kn declE).
    { pose proof (SourceMaps.on_global_decl_d _ _ _ _ _ _ source_head) as formed_decl.
      destruct decl as [constant|mib].
      - destruct (empty_positivity_constant_from_local_typing src dst
          (preserves_local_typing src dst wf_source wf_target translated_prefix)
          kn constant formed_decl)
          as [declE [head_t target_formed]].
        + intros constantE translated quot.
          eapply empty_positivity_quotient_formation; eassumption || exact wf_source.1.
        + now exists (ConstantDecl declE).
      - destruct (empty_positivity_inductive_from_local_typing src dst
          (preserves_local_typing src dst wf_source wf_target translated_prefix)
          kn mib formed_decl)
          as [declE [head_t target_formed]].
        now exists (InductiveDecl declE). }
    destruct decl_step as [declE [decl_at decl_formed]].
    exists declE. split; [exact decl_at|].
    pose proof (empty_positivity_declaration_universes _ _ _ _ decl_at) as same_udecl.
    constructor.
    - apply PElimGlobalMaps.fresh_global_iff_not_In.
      rw (DeclarationLemmas.translate_global_declarations_names _ _ _ _ _ prefix_at).
      apply SourceMaps.fresh_global_iff_not_In.
      exact (SourceMaps.kn_fresh _ _ _ _ _ _ source_head).
    - rw same_udecl. exact (SourceMaps.on_udecl_udecl _ _ _ _ _ _ source_head).
    - now rw same_udecl. }
  destruct (translate_formed_declarations pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses declaration_translation
    univs retro decls head_step source_decls) as [declsE [translated formed]].
  exists (mk_global_env univs declsE retro, extension). split.
  - unfold translate_environment, DeclarationTranslation.translate_environment,
      DeclarationTranslation.translate_global_env. cbn. now rw translated.
  - split; [split; assumption|exact universe_ext].
Qed.

End Formation.

From MetaRocq.Recursion.GuardCondition.AlwaysRejectGuard Require AlwaysRejectGuard.

Section LocalTypingPreservation.
Context {cf : checker_flags}.
Local Existing Instance empty_positivity_criterion.
Local Existing Instance AlwaysRejectGuard.always_reject_guard.
Context (Σ : Source.global_env_ext) (ΣE : global_env_ext).
Context (source_formed : PCUICTyping.wf_ext Σ).
Context (target_formed : PElimTyping.wf_ext pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses ΣE).
Context (environment_at : environment_translation Σ = Some ΣE).

Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation trans_context := (translate_context translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation typing_witness := (translated_typing empty_positivity_induction_hypotheses translate_case reject_recursive_block reject_recursive_block ΣE).

Local Lemma target_declaration_names_unique : NoDup (map fst ΣE.1.(declarations)).
Proof.
  eapply PElimGlobalMaps.NoDup_on_global_decls. exact target_formed.1.2.
Qed.

(** Replay the source constant in the complete target environment. *)
Lemma empty_positivity_constant_typing_data kn constant :
  PCUICAst.PCUICLookup.declared_constant Σ.1 kn constant ->
  ∑ constantE, PElimLookup.declared_constant ΣE.1 kn constantE ×
    constantE.(cst_universes) = constant.(Source.cst_universes) ×
    DeclarationTranslation.translate_constant_body (fun _ => trans) constant = Some constantE ×
    trans constant.(Source.cst_type) = Some constantE.(cst_type).
Proof.
  intro declared.
  pose proof (PCUICTyping.declared_constant_to_gen (wfΣ := source_formed.1) declared) as found.
  destruct (empty_positivity_declaration_lookup _ _ _ _ environment_at
    target_declaration_names_unique found) as [declE [target_at replayed]].
  destruct (translated_constant_lookup_inv _ _ _ _ _ _ _ _ _ target_at replayed)
    as [constantE [_ [declaredE [constant_at [type_at [univs _]]]]]].
  now exists constantE.
Qed.

(** Instantiate the translated parameter and index contexts at the same
    universe instance, then put them in the order used by the argument walk. *)
Lemma empty_positivity_inductive_typing_data ind u mib idecl :
  PCUICAst.PCUICLookup.declared_inductive Σ.1 ind mib idecl ->
  ∑ mibE ideclE, PElimLookup.declared_inductive ΣE.1 ind mibE ideclE ×
    mibE.(ind_universes) = mib.(Source.ind_universes) ×
    ideclE.(ind_sort) = idecl.(Source.ind_sort) ×
    trans_context (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl u)) =
      Some (List.rev (ind_telescope mibE ideclE u)).
Proof.
  intros [declared selected].
  pose proof (PCUICTyping.declared_minductive_to_gen (wfΣ := source_formed.1) declared) as found.
  destruct (empty_positivity_inductive_lookup _ _ _ _ _ environment_at
    target_declaration_names_unique target_formed.1 found selected)
    as [mibE [ideclE [target_at [params_at [indices_at [same_univs [same_sort _]]]]]]].
  destruct (PElimLookup.lookup_inductive_declared_gen target_at) as [declaredE selectedE].
  exists mibE, ideclE. split.
  - split; [|exact selectedE]. eapply lookup_global_Some_if_In; exact declaredE.
  - split; [exact same_univs|]. split; [exact same_sort|].
    unfold translate_context, PCUICCumulativitySpec.ind_telescope, ind_telescope.
    apply translate_context_rev. apply translate_context_universes; [intro term; apply translate_reject_term_universes|].
    apply (DeclarationLemmas.translate_context_declarations _ _ _ _).2. apply All2_app.
    + eapply (DeclarationLemmas.translate_context_declarations _ _ _ _).1. exact indices_at.
    + eapply (DeclarationLemmas.translate_context_declarations _ _ _ _).1. exact params_at.
Qed.

Local Abbreviation conjoined_typing :=
  (fun (_ : Source.global_env_ext) Γ t A => PCUICTyping.typing Σ Γ t A × typing_witness Γ t A).
Local Abbreviation conjoined_context :=
  (fun (_ : Source.global_env_ext) Γ =>
    PCUICAst.PCUICEnvTyping.All_local_env
      (PCUICAst.PCUICEnvTyping.lift_typing1 (conjoined_typing Σ)) Γ).

(** The instance-specific judgment supplied for source case analysis. *)
Definition empty_positivity_case_typing : Type :=
  forall Γ ci p scrutinee branches indices ps mib idecl,
  let predctx := PCUICCases.case_predicate_context ci.(ci_ind) mib idecl p in
  let motive := PCUICCumulativitySpec.case_motive predctx p in
  PCUICAst.PCUICLookup.declared_inductive Σ.1 ci.(ci_ind) mib idecl ->
  typing_witness (app_context Γ predctx) p.(PCUICAst.preturn) (PCUICAst.tSort ps) ->
  typing_witness Γ scrutinee
    (PCUICAst.tInd ci.(ci_ind) p.(PCUICAst.puinst) (p.(PCUICAst.pparams) ++ indices)) ->
  PCUICCumulativitySpec.case_side_conditions conjoined_context conjoined_typing
    Σ Γ ci p ps mib idecl indices predctx ->
  PCUICCumulativitySpec.case_branch_typing conjoined_context conjoined_typing
    Σ Γ ci p ps mib idecl motive branches ->
  conjoined_typing Σ Γ (PCUICCumulativitySpec.case_type predctx p indices scrutinee)
    (PCUICAst.tSort ps) ->
  typing_witness Γ (PCUICAst.tCase ci p scrutinee branches)
    (PCUICCumulativitySpec.case_type predctx p indices scrutinee).

Local Lemma empty_positivity_typing_step Γ t A
    (derivation : PCUICTyping.typing Σ Γ t A) :
  empty_positivity_case_typing ->
  bounded_conversion_translation empty_positivity_induction_hypotheses
    translate_case reject_recursive_block reject_recursive_block Σ ΣE
    (PCUICCumulSize.typing_size' derivation) ->
  (forall Δ u B (d : PCUICTyping.typing Σ Δ u B),
    PCUICCumulSize.typing_size' d < PCUICCumulSize.typing_size' derivation ->
    typing_witness Δ u B) ->
  typing_witness Γ t A.
Proof.
  intros case_typing conversion_translation smaller.
  eapply translation_typing_step with (derivation := derivation).
  - eapply translation_universe_constraints; exact environment_at.
  - intros s valid. eapply translation_wf_sort; [exact environment_at|exact valid].
  - intros n' k value valueE translated.
    now rw (translate_reject_term_lift ΣE target_formed.1) translated.
  - intros value valueE body bodyE value_at body_at.
    assert (related : All2 (fun t tE => trans t = Some tE) [value] [valueE])
      by (constructor; [exact value_at|constructor]).
    now rw (translate_reject_term_subst ΣE target_formed.1 body [value] [valueE] 0 related) body_at.
  - intros v value valueE translated. now rw translate_reject_term_universes translated.
  - intros univs v valid. eapply translation_consistent_instance; [exact environment_at|exact valid].
  - destruct (DeclarationLemmas.translate_environment_metadata _ _ _ environment_at)
      as [_ [same_retro _]]. exact same_retro.
  - exact empty_positivity_constant_typing_data.
  - exact empty_positivity_inductive_typing_data.
  - intros value valueE ctx ctxE value_at context_at.
    unfold translate_context. apply translate_subst_telescope; [|exact context_at].
    intros term cutoff. apply translate_reject_term_subst; [exact target_formed.1|].
    constructor; [exact value_at|constructor].
  - intros [ind i] mib idecl ctor declared. eapply source_constructor_absent;
    [exact source_formed.1|exact declared].
  - intros ? ? rejected. exact rejected.
  - intros ? ? rejected. exact rejected.
  - exact case_typing.
  - exact conversion_translation.
  - exact smaller.
Qed.

End LocalTypingPreservation.


Section RejectedReduction.
Context {cf : checker_flags}.
Context (scheme : induction_hypothesis_scheme).
Context (ΣE : global_env_ext).

Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation typing_witness := (translated_typing scheme
  translate_case reject_recursive_block reject_recursive_block ΣE).

Lemma translation_fix_application_rejected Γ mfix focus args T :
  typing_witness Γ (PCUICAst.mkApps (PCUICAst.tFix mfix focus) args) T -> False.
Proof.
  intros [ΓE [redexE [TE [_ [redex_at _]]]]].
  destruct (translate_mkApps_inv _ _ _ _ _ _ _ redex_at)
    as [spineE [headE [_ [head_at _]]]].
  discriminate head_at.
Qed.

Lemma translation_cofix_projection_rejected Γ projection u params s mfix focus args T :
  typing_witness Γ
    (PCUICAst.tProj projection u params s (PCUICAst.mkApps (PCUICAst.tCoFix mfix focus) args)) T ->
  False.
Proof.
  intros [ΓE [redexE [TE [_ [redex_at _]]]]].
  cbn [translate_term] in redex_at.
  destruct (map_option_out (map trans params)); [|discriminate].
  cbn [bind] in redex_at.
  destruct (trans (PCUICAst.mkApps (PCUICAst.tCoFix mfix focus) args))
    as [scrutineeE|] eqn:scrutinee_at; [|discriminate].
  destruct (translate_mkApps_inv _ _ _ _ _ _ _ scrutinee_at)
    as [spineE [headE [_ [head_at _]]]].
  discriminate head_at.
Qed.
End RejectedReduction.


Section OrdinaryComparison.
Import PCUICCumulSize.
Context {cf : checker_flags}.
Local Existing Instance empty_positivity_criterion.
Local Existing Instance AlwaysRejectGuard.always_reject_guard.
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : PElimEnvironment.global_env_ext).
Context (source_formed : PCUICTyping.wf_ext Σ).
Context (target_formed : PElimTyping.wf_ext pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses ΣE).
Local Abbreviation environment_translation := (translate_environment translate_case
  reject_recursive_block reject_recursive_block admit_inductive (fun mib => mib)).
Context (environment_at : environment_translation Σ = Some ΣE).
Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation trans_context := (translate_context translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation typing_witness := (translated_typing empty_positivity_induction_hypotheses translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation comparison_witness := (translated_comparison empty_positivity_induction_hypotheses translate_case reject_recursive_block reject_recursive_block ΣE).

Local Lemma target_context_from_bounded Γ bound
    (typingIH : forall Γ t A (d : PCUICTyping.typing Σ Γ t A),
      typing_size' d < bound -> typing_witness Γ t A)
    (local : PCUICAst.PCUICEnvTyping.All_local_env
      (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing Σ)) Γ) :
  PCUICAst.PCUICEnvTyping.All_local_env_size (@typing_size' cf _ Σ) _ local < bound ->
  ∑ ΓE, trans_context Γ = Some ΓE ×
    PElimEnvTyping.All_local_env (PElimEnvTyping.lift_typing1
      (PElimTyping.typing empty_positivity_induction_hypotheses ΣE)) ΓE.
Proof.
  intro smaller. eapply translation_local_context.
  eapply (wfl_conj Σ typing_witness (fun _ _ _ _ => unit) bound typingIH
    (fun _ _ _ _ _ _ => tt) local).
  exact smaller.
Qed.

Local Lemma translate_telescope_subst_one b bE Δ ΔE :
  trans b = Some bE -> trans_context Δ = Some ΔE ->
  trans_context (PCUICAst.PCUICEnvironment.subst_telescope [b] 0 Δ) =
    Some (subst_telescope [bE] 0 ΔE).
Proof.
  intros translated_b translated_Δ.
  unfold translate_context. apply translate_subst_telescope; [|exact translated_Δ].
  intros term cutoff. apply translate_reject_term_subst; [exact target_formed.1|].
  now constructor; [exact translated_b|constructor].
Qed.

Local Definition is_case_congruence Γ t u A
    (derivation : PCUICCumulativitySpec.convSpec0 PCUICTyping.typing Σ Γ t u A) : Prop :=
  match derivation with
  | @PCUICCumulativitySpec.conv_Case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | @PCUICCumulativitySpec.conv_case_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _ => False
  end.

(** The empty-match case receives only witnesses for smaller derivations. *)
Definition empty_case_comparison :=
  forall Γ t u A (derivation : PCUICCumulativitySpec.convSpec0 PCUICTyping.typing Σ Γ t u A),
  is_case_congruence _ _ _ _ derivation ->
  (forall Δ x T (d : PCUICTyping.typing Σ Δ x T),
    typing_size' d < conv_size derivation -> typing_witness Δ x T) ->
  (forall Δ x y T (d : PCUICCumulativitySpec.convSpec0 PCUICTyping.typing Σ Δ x y T),
    conv_size d < conv_size derivation -> comparison_witness Δ x y T) ->
  comparison_witness Γ t u A.

Lemma empty_positivity_comparison_step Γ t u A
    (comparison : PCUICCumulativitySpec.convSpec0 PCUICTyping.typing Σ Γ t u A) :
  empty_case_comparison ->
  (forall Δ x T (d : PCUICTyping.typing Σ Δ x T),
    typing_size' d < conv_size comparison -> typing_witness Δ x T) ->
  (forall Δ x y T (d : PCUICCumulativitySpec.convSpec0 PCUICTyping.typing Σ Δ x y T),
    conv_size d < conv_size comparison -> comparison_witness Δ x y T) ->
  comparison_witness Γ t u A.
Proof.
  intros compare_case typingIH comparisonIH.
  pose proof (translation_universe_constraints _ _ _ environment_at) as universe_constraints.
  assert (sort_well_formed : forall s, PCUICAst.PCUICLookup.wf_sort Σ s ->
    PElimLookup.wf_sort ΣE s).
  { intros s valid. eapply translation_wf_sort; eassumption. }
  destruct (DeclarationLemmas.translate_environment_metadata _ _ _ environment_at)
    as [_ [same_retroknowledge _]].
  assert (trans_subst_one : forall value valueE body bodyE,
    trans value = Some valueE -> trans body = Some bodyE ->
    trans (PCUICAst.subst [value] 0 body) = Some (PElimAst.subst [valueE] 0 bodyE)).
  { intros value valueE body bodyE value_at body_at.
    assert (related : All2 (fun t tE => trans t = Some tE) [value] [valueE])
      by (constructor; [exact value_at|constructor]).
    now rw (translate_reject_term_subst ΣE target_formed.1 body [value] [valueE] 0 related) body_at. }
  assert (trans_lift : forall n' k value valueE,
    trans value = Some valueE -> trans (PCUICAst.lift n' k value) = Some (PElimAst.lift n' k valueE)).
  { intros n' k value valueE translated.
    now rw (translate_reject_term_lift ΣE target_formed.1) translated. }
  destruct comparison as
    [t u v A closed left right
    |t u A compared
    |t A typed
    |t u A B s compared sorted compared_types
    |ind u u' args args' mib idecl local declared valid valid' instances arguments
    |ind ctor u u' args args' mib idecl cdecl local declared valid valid' instances arguments
    |s s' local valid valid' sorts
    |kn constant u u' local declared valid valid' instances
    |na na' t t' u u' A A' B B' sA sA' sB sB' names sortsA sort_validA sortsB sort_validB binder domains codomains functions arguments
    |na na' A A' B B' sA sA' sB sB' t t' names sortsA sort_validA sortsB sort_validB binder domains codomains bodies
    |na na' A A' B B' sA sA' sB sB' names sortsA sort_validA sortsB sort_validB binder domains codomains
    |na na' value value' A A' B B' s s' sB t t' names sorts sort_valid binder values domains codomains bodies
    |ci p p' ps ps' c c' brs brs' typs indices indices' mib idecl
      predctx motive predctx' motive' declared sorts
      return_typed sides branches result_typed return_typed' sides' branches'
      predicates scrutinees branch_comparison right_typed
    |projection c c' u u' mib idecl cdecl pdecl args args' s s' declared
    |mfix mfix' focus declaration selected local accepted
    |mfix mfix' focus declaration selected local accepted
    |primitive primitive' prim_ty constant local registered declared invariants payload payload' compared_payload
    |na A body argument B sA sB na' A' B' sA' sB' binder sorted typed argument_typed lambda_typed
    |na A body argument B sA sB binder typed sorted
    |n body declaration local selected has_body
    |ci mib idecl cdecl c u args p ps brs br indices declared instances relevance typed relevant selected
      arguments type_eq return_typed side branches result_typed branch_at nargs
    |ci mib idecl cdecl indices c p ps brs br s declared relevance allowed fields typed irrelevant
      return_typed side branches result_typed selected branch_at compared
    |mfix focus args narg fn argument Targ T typed unfolded constructor_shape selected argument_typed relevant
    |projection u params s mfix focus args narg fn T typed typed_result unfolded
    |kn constant body declared u typed has_body
    |projection u params s mib idecl cdecl pdecl args u' argument T typed typed_arg selected declared arguments type_eq
    |lift u constant mk u' constructor n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
      declared tag declared' tag' payload_eq argument_eq nonpropositional quotient_typed relevant typed typed_result
    |ind u constant mk u' constructor n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
      declared tag declared' tag' payload_eq argument_eq quotient_typed relevant typed typed_result
    |t u A typed typed' irrelevant
    |na t u A B sA sB binder sorted typed typed' compared
    |t u ind mib idecl cdecl instance args declared
    |t u A s s' compared sorted valid ordered
    |t u A s s' compared sorted valid ordered
    |A A' s s' t t' valid valid' valid_right valid_right' same_sort same_sort' ordered ordered' compared
    |A s s' sorted valid same_sort
    |A s s' s'' sorted valid valid' ordered ordered'
    |na A B sA sB s' binder sorted valid ordered
    |na A B s1 s1' s2 binder sorted sorted' valid valid' ordered
    |ci p scrutinee branches s' T valid ordered raised original
    |mfix mfix' idx T typed typed' related
    |mfix mfix' idx T typed typed' related
    |T T' s' t' f f' sU typed typed' arities equal compared
    |na sA sB A B na' sA' sB' A' B' s s' f a binder sorted argument conclusion lifted contracted
    |ind u u' args args' mib idecl variance upper local declared variance_at movable valid valid'
      instances instantiated instantiated' shape wf_upper leq equal
    |ind ctor u u' params params' fields fields' mib idecl cdecl variance T local declared
      variance_at valid valid' instances params_count params_count' typed typed' compared
    |ind value T literal viewed].
  all: cbn [convSpec0_size] in typingIH, comparisonIH.
  - pose proof (comparisonIH _ _ _ _ left ltac:(lia)) as compared_left.
    pose proof (comparisonIH _ _ _ _ right ltac:(lia)) as compared_right.
    destruct compared_left as [ΓE [tE [uE [AE [context_at [left_at [middle_at [type_at compared]]]]]]]].
    eapply translation_comparison_trans with (ΓE := ΓE); [exact context_at| | |exact compared_right].
    + eapply PElimTypingProperties.cumulSpec0_wf_local. exact compared.
    + exists ΓE, tE, uE, AE. repeat split; assumption.
  - apply translation_comparison_sym. exact (comparisonIH _ _ _ _ compared ltac:(lia)).
  - apply translation_comparison_refl. exact (typingIH _ _ _ typed ltac:(lia)).
  - eapply translation_comparison_cumul.
    + exact (comparisonIH _ _ _ _ compared ltac:(lia)).
    + exact (typingIH _ _ _ sorted ltac:(lia)).
    + exact (comparisonIH _ _ _ _ compared_types ltac:(lia)).
  - destruct (target_context_from_bounded Γ _ typingIH local ltac:(lia))
      as [ΓE [context_at formed]].
    destruct (empty_positivity_inductive_typing_data Σ ΣE source_formed target_formed
      environment_at ind u mib idecl declared)
      as [mibE [ideclE [declaredE [same_univs [same_sort tel_at]]]]].
    assert (arguments_with_translation :
      PCUICCumulativitySpec.conv_ctx_inst
        (fun Δ x y T => PCUICCumulativitySpec.convSpec0 PCUICTyping.typing Σ Δ x y T ×
          comparison_witness Δ x y T)
        Γ args args' (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl u))).
    { eapply (conv_ctx_inst_conj Σ typing_witness comparison_witness _ typingIH comparisonIH arguments).
      lia. }
    destruct (translate_cumul_ctx_inst translate_case reject_recursive_block reject_recursive_block ΣE
      _ (fun Δ => PElimCumulativitySpec.convSpec0 empty_positivity_induction_hypotheses
        (PElimTyping.typing empty_positivity_induction_hypotheses) ΣE Δ) Γ ΓE
      (fun x y T witness =>
        translated_comparison_at_context empty_positivity_induction_hypotheses translate_case reject_recursive_block reject_recursive_block
          ΣE Γ ΓE x y T context_at witness.2)
      translate_telescope_subst_one
      _ _ _ _ arguments_with_translation tel_at)
      as [argsE [argsE' [args_at [args_at' compared_args]]]].
    eapply translation_inductive_comparison; try eassumption.
    + rewrite same_univs. eapply translation_consistent_instance; [exact environment_at|exact valid].
    + rewrite same_univs. eapply translation_consistent_instance; [exact environment_at|exact valid'].
    + rewrite <- (translation_universe_constraints _ _ _ environment_at). exact instances.
    + now rewrite same_sort.
  - exfalso. eapply source_constructor_absent; [exact source_formed.1|exact declared].
  - destruct (target_context_from_bounded Γ _ typingIH local ltac:(lia))
      as [ΓE [context_at formed]].
    exists ΓE, (tSort s), (tSort s'), (tSort (Sort.super s')).
    repeat split; try assumption.
    apply PElimCumulativitySpec.conv_Sort; [exact formed| | |].
    + eapply translation_wf_sort; [exact environment_at|exact valid].
    + eapply translation_wf_sort; [exact environment_at|exact valid'].
    + rewrite <- (translation_universe_constraints _ _ _ environment_at). exact sorts.
  - destruct (target_context_from_bounded Γ _ typingIH local ltac:(lia))
      as [ΓE [context_at formed]].
    destruct (empty_positivity_constant_typing_data Σ ΣE source_formed target_formed
      environment_at kn constant declared)
      as [constantE [declaredE [same_univs [constant_at type_at]]]].
    eapply translation_constant_comparison; try eassumption.
    + rewrite same_univs. eapply translation_consistent_instance; [exact environment_at|exact valid].
    + rewrite same_univs. eapply translation_consistent_instance; [exact environment_at|exact valid'].
    + rewrite <- (translation_universe_constraints _ _ _ environment_at). exact instances.
    + now rewrite translate_reject_term_universes type_at.
  - assert (domain_witness : typing_witness Γ A (PCUICAst.tSort sA)).
    { destruct binder as [binder_unit [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. apply (typingIH _ _ _ sortedA). cbn. lia. }
    eapply translation_application_comparison with (Σ := Σ).
    + exact names.
    + now rewrite <- universe_constraints.
    + now apply sort_well_formed.
    + now rewrite <- universe_constraints.
    + now apply sort_well_formed.
    + exact binder.
    + exact domain_witness.
    + apply (comparisonIH _ _ _ _ domains). lia.
    + apply (comparisonIH _ _ _ _ codomains). lia.
    + apply (comparisonIH _ _ _ _ functions). lia.
    + apply (comparisonIH _ _ _ _ arguments). lia.
    + intros argE codomainE arg_at codomain_at.
      exact (trans_subst_one u argE B codomainE arg_at codomain_at).
  - assert (domain_witness : typing_witness Γ A (PCUICAst.tSort sA)).
    { destruct binder as [binder_unit [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. apply (typingIH _ _ _ sortedA). cbn. lia. }
    eapply translation_lambda_comparison with (Σ := Σ).
    + exact names.
    + now rewrite <- universe_constraints.
    + now apply sort_well_formed.
    + now rewrite <- universe_constraints.
    + now apply sort_well_formed.
    + exact binder.
    + exact domain_witness.
    + apply (comparisonIH _ _ _ _ domains). lia.
    + apply (comparisonIH _ _ _ _ codomains). lia.
    + apply (comparisonIH _ _ _ _ bodies). lia.
  - assert (domain_witness : typing_witness Γ A (PCUICAst.tSort sA)).
    { destruct binder as [binder_unit [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. apply (typingIH _ _ _ sortedA). cbn. lia. }
    eapply translation_product_comparison with (Σ := Σ).
    + exact names.
    + now rewrite <- universe_constraints.
    + now apply sort_well_formed.
    + now rewrite <- universe_constraints.
    + now apply sort_well_formed.
    + exact binder.
    + exact domain_witness.
    + apply (comparisonIH _ _ _ _ domains). lia.
    + apply (comparisonIH _ _ _ _ codomains). lia.
  - assert (domain_witness : typing_witness Γ A (PCUICAst.tSort s)).
    { destruct binder as [binder_unit [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. apply (typingIH _ _ _ sortedA). cbn. lia. }
    assert (value_witness : typing_witness Γ value A).
    { destruct binder as [typed_value [q [sortedA [[recorded relevance]]]]].
      apply (typingIH _ _ _ typed_value). cbn. lia. }
    eapply translation_let_comparison with (Σ := Σ).
    + exact names.
    + now rewrite <- universe_constraints.
    + now apply sort_well_formed.
    + exact binder.
    + exact value_witness.
    + exact domain_witness.
    + apply (comparisonIH _ _ _ _ values). lia.
    + apply (comparisonIH _ _ _ _ domains). lia.
    + apply (comparisonIH _ _ _ _ codomains). lia.
    + apply (comparisonIH _ _ _ _ bodies). lia.
    + intros valueE codomainE value_at codomain_at.
      exact (trans_subst_one value valueE B codomainE value_at codomain_at).
  - pose (source_case := PCUICCumulativitySpec.conv_Case PCUICTyping.typing Σ Γ
      ci p p' ps ps' c c' brs brs' typs indices indices' mib idecl declared sorts
      return_typed sides branches result_typed return_typed' sides' branches'
      predicates scrutinees branch_comparison right_typed).
    exact (compare_case _ _ _ _ source_case I typingIH comparisonIH).
  - exfalso. eapply source_constructor_absent; [exact source_formed.1|exact (proj1 declared)].
  - exact (False_rect _ accepted).
  - exact (False_rect _ accepted).
  - destruct (target_context_from_bounded Γ _ typingIH local ltac:(lia)) as [ΓE [context_at target_local]].
    destruct (empty_positivity_constant_typing_data Σ ΣE source_formed target_formed
      environment_at prim_ty constant declared)
      as [constantE [declaredE [same_universes [constant_at type_at]]]].
    assert (comparison_payload :
      PCUICCumulativitySpec.conv_prims (fun Δ => comparison_witness Δ)
        (compare_universe (PCUICAst.PCUICLookup.global_ext_constraints Σ) Conv)
        Γ primitive primitive').
    { eapply PCUICCumulativitySpec.conv_prims_impl.
      - eapply (conv_prims_conj Σ typing_witness comparison_witness _
          typingIH comparisonIH compared_payload). lia.
      - intros Δ t u A [_ witness]. exact witness. }
    eapply translation_primitive_comparison with (Σ := Σ) (ΓE := ΓE) (declE := constantE).
    + exact sort_well_formed.
    + exact context_at.
    + exact target_local.
    + eapply translation_primitive_registration; eassumption.
    + exact declaredE.
    + eapply translation_primitive_invariants; eassumption.
    + intros u u'. now rewrite <- universe_constraints.
    + eapply (prim_hyps_conj_impl Σ typing_witness
        (prim_hyps_conj Σ typing_witness comparison_witness _ typingIH comparisonIH payload ltac:(lia)));
        eauto.
    + eapply (prim_hyps_conj_impl Σ typing_witness
        (prim_hyps_conj Σ typing_witness comparison_witness _ typingIH comparisonIH payload' ltac:(lia)));
        eauto.
    + exact comparison_payload.
  - (* Beta *)
    eapply translation_beta_step; [exact trans_subst_one|exact binder| | | | |].
    + destruct binder as [binder_value [q [sortedA [[recorded binder_relevance]]]]].
      cbn in recorded. subst q. apply (typingIH _ _ _ sortedA). cbn. lia.
    + exact (typingIH _ _ _ sorted ltac:(lia)).
    + exact (typingIH _ _ _ typed ltac:(lia)).
    + exact (typingIH _ _ _ argument_typed ltac:(lia)).
    + exact (typingIH _ _ _ lambda_typed ltac:(lia)).
  - (* Zeta *)
    eapply translation_zeta_step; [exact trans_subst_one|exact binder| | | |].
    + destruct binder as [binder_value [q [sortedA [[recorded binder_relevance]]]]].
      cbn in recorded. subst q. apply (typingIH _ _ _ sortedA). cbn. lia.
    + destruct binder as [typed_value binder_sorting].
      apply (typingIH _ _ _ typed_value). cbn. lia.
    + exact (typingIH _ _ _ typed ltac:(lia)).
    + exact (typingIH _ _ _ sorted ltac:(lia)).
  - (* Local unfolding *)
    destruct (target_context_from_bounded Γ _ typingIH local ltac:(lia))
      as [ΓE [context_at formed]].
    eapply translation_rel_conversion; try eassumption.
    intros value valueE translated.
    now rw (translate_reject_term_lift ΣE target_formed.1) translated.
  - (* Relevant iota *)
    exfalso. eapply source_constructor_absent; [exact source_formed.1|].
    split; eassumption.
  - (* Irrelevant iota *)
    exfalso. eapply source_constructor_absent; [exact source_formed.1|].
    split; eassumption.
  - (* Fix unfolding *)
    exfalso. eapply translation_fix_application_rejected.
    exact (typingIH _ _ _ typed ltac:(lia)).
  - (* Cofix under a projection *)
    exfalso. eapply translation_cofix_projection_rejected.
    exact (typingIH _ _ _ typed ltac:(lia)).
  - (* Global unfolding *)
    destruct (empty_positivity_constant_typing_data Σ ΣE source_formed target_formed
      environment_at kn constant declared)
      as [constantE [declaredE [_ [constant_at _]]]].
    eapply translation_delta_step; try eassumption.
    + intro value. exact (translate_reject_term_universes ΣE value u).
    + exact (typingIH _ _ _ typed ltac:(lia)).
  - (* Projection computation *)
    exfalso. eapply source_constructor_absent; [exact source_formed.1|exact (proj1 declared)].
  - (* Quotient lift *)
    destruct (empty_positivity_constant_typing_data Σ ΣE source_formed target_formed
      environment_at lift constant declared)
      as [constantE [declaredE [_ [constant_at _]]]].
    destruct (empty_positivity_constant_typing_data Σ ΣE source_formed target_formed
      environment_at mk constructor declared')
      as [constructorE [declaredE' [_ [constructor_at _]]]].
    destruct relevant as [q [payload_sorted relevance]].
    cbn [is_relevant_size] in typingIH.
    eapply translation_quot_lift_comparison with (sq := q); try eassumption.
    + now rewrite (translated_constant_quotient_tag _ _ _ _ _ _ constant_at).
    + now rewrite (translated_constant_quotient_tag _ _ _ _ _ _ constructor_at).
    + exact (typingIH _ _ _ quotient_typed ltac:(lia)).
    + apply (typingIH _ _ _ payload_sorted). unfold is_relevant_size. cbn. lia.
    + exact (typingIH _ _ _ typed ltac:(lia)).
    + exact (typingIH _ _ _ typed_result ltac:(lia)).
  - (* Quotient induction *)
    destruct (empty_positivity_constant_typing_data Σ ΣE source_formed target_formed
      environment_at ind constant declared)
      as [constantE [declaredE [_ [constant_at _]]]].
    destruct (empty_positivity_constant_typing_data Σ ΣE source_formed target_formed
      environment_at mk constructor declared')
      as [constructorE [declaredE' [_ [constructor_at _]]]].
    destruct relevant as [q [payload_sorted relevance]].
    cbn [is_relevant_size] in typingIH.
    eapply translation_quot_ind_comparison with (sq := q); try eassumption.
    + now rewrite (translated_constant_quotient_tag _ _ _ _ _ _ constant_at).
    + now rewrite (translated_constant_quotient_tag _ _ _ _ _ _ constructor_at).
    + exact (typingIH _ _ _ quotient_typed ltac:(lia)).
    + apply (typingIH _ _ _ payload_sorted). unfold is_relevant_size. cbn. lia.
    + exact (typingIH _ _ _ typed ltac:(lia)).
    + exact (typingIH _ _ _ typed_result ltac:(lia)).
  - destruct irrelevant as [s [sorted relevance]].
    eapply translation_proof_irrelevance.
    + apply (typingIH _ _ _ typed). lia.
    + apply (typingIH _ _ _ typed'). lia.
    + apply (typingIH _ _ _ sorted). unfold is_irrelevant_size. cbn. lia.
    + exact (unbox relevance).
  - assert (domain_witness : typing_witness Γ A (PCUICAst.tSort sA)).
    { destruct binder as [binder_unit [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. apply (typingIH _ _ _ sortedA). cbn. lia. }
    eapply translation_function_eta with (Σ := Σ).
    + exact binder.
    + exact domain_witness.
    + apply (typingIH _ _ _ sorted). lia.
    + apply (typingIH _ _ _ typed). lia.
    + apply (typingIH _ _ _ typed'). lia.
    + apply (comparisonIH _ _ _ _ compared). lia.
    + intros v vE k. exact (trans_lift 1 k v vE).
  - exfalso. eapply source_constructor_absent; [exact source_formed.1|exact declared].
  - eapply translation_comparison_raise with (Σ := Σ).
    + exact universe_constraints.
    + exact sort_well_formed.
    + exact (comparisonIH _ _ _ _ compared ltac:(lia)).
    + exact (typingIH _ _ _ sorted ltac:(lia)).
    + exact valid.
    + exact ordered.
  - eapply translation_comparison_lower with (Σ := Σ).
    + exact universe_constraints.
    + exact sort_well_formed.
    + exact (comparisonIH _ _ _ _ compared ltac:(lia)).
    + exact (typingIH _ _ _ sorted ltac:(lia)).
    + exact valid.
    + exact ordered.
  - eapply translation_comparison_up with (Σ := Σ); try eassumption.
    exact (comparisonIH _ _ _ _ compared ltac:(lia)).
  - eapply translation_comparison_up_refl with (Σ := Σ); try eassumption.
    exact (typingIH _ _ _ sorted ltac:(lia)).
  - eapply translation_comparison_up_up with (Σ := Σ); try eassumption.
    exact (typingIH _ _ _ sorted ltac:(lia)).
  - eapply translation_comparison_up_prod with (Σ := Σ); try eassumption.
    + destruct binder as [binder_value [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. exact (typingIH _ _ _ sortedA ltac:(cbn; lia)).
    + exact (typingIH _ _ _ sorted ltac:(lia)).
  - eapply translation_comparison_up_dom with (Σ := Σ); try eassumption.
    + destruct binder as [binder_value [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. exact (typingIH _ _ _ sortedA ltac:(cbn; lia)).
    + exact (typingIH _ _ _ sorted ltac:(lia)).
    + exact (typingIH _ _ _ sorted' ltac:(lia)).
  - pose (source_case := PCUICCumulativitySpec.conv_case_up PCUICTyping.typing Σ Γ
      ci p scrutinee branches s' T valid ordered raised original).
    exact (compare_case _ _ _ _ source_case I typingIH comparisonIH).
  - destruct (typingIH _ _ _ typed ltac:(lia))
      as [ΓE [encoded [AE [context_at [encoded_at _]]]]].
    discriminate encoded_at.
  - destruct (typingIH _ _ _ typed ltac:(lia))
      as [ΓE [encoded [AE [context_at [encoded_at _]]]]].
    discriminate encoded_at.
  - eapply translation_comparison_arity_lift; try eassumption.
    + exact (typingIH _ _ _ typed ltac:(lia)).
    + exact (typingIH _ _ _ typed' ltac:(lia)).
    + exact (comparisonIH _ _ _ _ arities ltac:(lia)).
    + exact (comparisonIH _ _ _ _ compared ltac:(lia)).
  - eapply translation_comparison_arity_beta with (Σ := Σ); try eassumption.
    + destruct binder as [binder_value [q [sortedA [[recorded relevance]]]]].
      cbn in recorded. subst q. exact (typingIH _ _ _ sortedA ltac:(cbn; lia)).
    + exact (typingIH _ _ _ sorted ltac:(lia)).
    + exact (typingIH _ _ _ argument ltac:(lia)).
    + exact (typingIH _ _ _ lifted ltac:(lia)).
    + exact (typingIH _ _ _ contracted ltac:(lia)).
  - destruct (target_context_from_bounded Γ _ typingIH local ltac:(lia))
      as [ΓE [context_at localE]].
    destruct declared as [declared selected].
    pose proof (PCUICTyping.declared_minductive_to_gen (wfΣ := source_formed.1) declared) as found.
    destruct (empty_positivity_inductive_lookup _ _ _ _ _ environment_at
      (target_declaration_names_unique ΣE target_formed) target_formed.1 found selected)
      as [mibE [ideclE [foundE [params_at [indices_at [same_univs [same_sort [same_finite _]]]]]]]].
    destruct (PElimLookup.lookup_inductive_declared_gen foundE) as [declaredE selectedE].
    assert (blockE : PElimLookup.declared_minductive ΣE.1 ind.(inductive_mind) mibE)
      by (now apply lookup_global_Some_if_In).
    assert (raw_found : lookup_env ΣE.1 ind.(inductive_mind) = Some (InductiveDecl mibE)).
    { unfold PElimLookup.lookup_inductive, PElimLookup.lookup_inductive_gen,
        PElimLookup.lookup_minductive_gen in foundE.
      destruct (lookup_env ΣE.1 ind.(inductive_mind)) as [[|block]|] eqn:target; try discriminate.
      destruct (nth_error block.(ind_bodies) ind.(inductive_ind)); congruence. }
    assert (varianceE : mibE.(ind_variance) = Some variance).
    { destruct (empty_positivity_declaration_lookup _ _ _ _ environment_at
        (target_declaration_names_unique ΣE target_formed) found) as [stored [stored_at store]].
      rw raw_found in stored_at. injection stored_at as <-.
      cbn [translate_global_decl] in store.
      destruct (admit_inductive mib); [|discriminate].
      unfold DeclarationTranslation.translate_mutual_inductive_body in store.
      destruct (DeclarationTranslation.translate_context (fun _ => trans) 0 mib.(Source.ind_params));
        [|discriminate].
      cbn [bind option_monad] in store.
      destruct (map_option_out (map _ _)) in store; [|discriminate].
      injection store as <-. exact variance_at. }
    pose proof (admitted_source_component_empty _ _ _
      (declared_source_block_admitted _ _ _ source_formed.1 found) selected) as empty.
    pose proof (target_declared_block_empty _ target_formed.1 _ _ blockE) as all_empty.
    apply forallb_forall with (x := ideclE) in all_empty; [|exact (nth_error_In _ _ selectedE)].
    unfold empty_component in all_empty.
    destruct ideclE.(ind_ctors) eqn:emptyE; try discriminate.
    destruct ideclE.(ind_projs) eqn:projectionsE; try discriminate.
    assert (indices_related := (DeclarationLemmas.translate_context_declarations _ _ _ _).1 indices_at).
    assert (params_related := (DeclarationLemmas.translate_context_declarations _ _ _ _).1 params_at).
    assert (raw_telescope :
      DeclarationTranslation.translate_context (fun _ => trans) 0
        (idecl.(Source.ind_indices) ++ mib.(Source.ind_params)) =
      Some (ideclE.(ind_indices) ++ mibE.(ind_params))).
    { apply (DeclarationLemmas.translate_context_declarations _ _ _ _).2.
      now apply All2_app. }
    assert (telescope_at : forall instance,
      trans_context (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl instance)) =
      Some (List.rev (ind_telescope mibE ideclE instance))).
    { intros instance. unfold translate_context, PCUICCumulativitySpec.ind_telescope, ind_telescope.
      apply translate_context_rev. apply translate_context_universes;
        [intro term; apply translate_reject_term_universes|exact raw_telescope]. }
    assert (typed_arguments : forall instance inputs
        (d : PCUICAst.PCUICEnvTyping.ctx_inst (PCUICTyping.typing Σ) Γ inputs
          (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl instance))),
      PCUICTyping.ctx_inst_size _ (@typing_size' cf _) d <
        S (Nat.max (PCUICAst.PCUICEnvTyping.All_local_env_size (@typing_size' cf _ Σ) _ local)
          (Nat.max (PCUICTyping.ctx_inst_size _ (@typing_size' cf _) instantiated)
                   (PCUICTyping.ctx_inst_size _ (@typing_size' cf _) instantiated'))) ->
      ∑ outputs, map_option_out (map trans inputs) = Some outputs ×
      PElimEnvTyping.ctx_inst (PElimTyping.typing empty_positivity_induction_hypotheses ΣE)
        ΓE outputs (List.rev (ind_telescope mibE ideclE instance))).
    { intros instance inputs derivation smaller.
      pose proof (ctx_inst_conj Σ typing_witness comparison_witness _ typingIH comparisonIH derivation smaller)
        as arguments_with_translation.
      eapply translate_ctx_inst; [|exact translate_telescope_subst_one|exact arguments_with_translation|
        exact (telescope_at instance)].
      intros arg ty witness. eapply translated_typing_at_context; [exact context_at|exact witness.2]. }
    destruct (typed_arguments u args instantiated ltac:(lia)) as [argsE [args_at instantiatedE]].
    destruct (typed_arguments u' args' instantiated' ltac:(lia)) as [argsE' [args_at' instantiatedE']].
    eapply translation_comparison_up_ind; try eassumption.
    + exact (conj blockE selectedE).
    + now apply translate_context_rev.
    + exact (All2_length indices_related).
    + now symmetry.
    + rewrite same_univs. eapply translation_consistent_instance; eassumption.
    + rewrite same_univs. eapply translation_consistent_instance; eassumption.
  - exfalso. eapply source_constructor_absent; [exact source_formed.1|exact declared].
  - exfalso. clear -literal source_formed.
    remember (PCUICAst.tNat ind value) as node eqn:shape.
    induction literal; try discriminate; try solve [eauto].
    match goal with
    | view : PCUICNatLiteralShape.literal_nat_rule_view ?key ?md,
      found : Source.lookup_env _ ?key = Some (Source.InductiveDecl ?md) |- _ =>
      destruct view as [idecl zero next at_component header constructors zero_empty next_view];
      pose proof (declared_source_block_admitted _ _ _ source_formed.1 found) as admitted;
      pose proof (admitted_source_component_empty _ _ _ admitted at_component) as empty;
      rw empty in constructors; discriminate
    end.
Qed.
(** The instance supplies one typing case and one comparison case for matches. *)
Theorem empty_positivity_typing_comparison :
  empty_positivity_case_typing Σ ΣE ->
  empty_case_comparison ->
  (forall Γ t A, PCUICTyping.typing Σ Γ t A -> typing_witness Γ t A) ×
  (forall Γ t u A,
    PCUICCumulativitySpec.convSpec0 PCUICTyping.typing Σ Γ t u A ->
    comparison_witness Γ t u A).
Proof.
  intros case_typing case_comparison.
  eapply translation_typing_comparison.
  - intros. eapply empty_positivity_typing_step; eassumption.
  - intros. eapply empty_positivity_comparison_step; eassumption.
Qed.
(** A source lift of the case motive translates to the canonical PElim
    motive-lift comparison, using the translated typings at a common type. *)
Lemma empty_positivity_case_motive_lift Γ ci p scrutinee branches raised T :
  PCUICAst.PCUICLookup.wf_sort Σ raised ->
  leq_sort (PCUICAst.PCUICLookup.global_ext_constraints Σ) p.(PCUICAst.psort) raised ->
  typing_witness Γ (PCUICAst.tCase ci p scrutinee branches) T ->
  typing_witness Γ
    (PCUICAst.tCase ci (PCUICCumulativitySpec.lift_predicate p raised) scrutinee branches) T ->
  comparison_witness Γ
    (PCUICAst.tCase ci (PCUICCumulativitySpec.lift_predicate p raised) scrutinee branches)
    (PCUICAst.tCase ci p scrutinee branches) T.
Proof.
  intros valid ordered low_witness high_witness.
  destruct low_witness as [ΓE [low [TE [context_at [low_at [type_at low_typed]]]]]].
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at high_witness)
    as [high [TE' [high_at [type_at' high_typed]]]].
  rw type_at in type_at'. injection type_at' as <-.
  exists ΓE, high, low, TE. repeat split; try assumption.
  cbn [translate_term bind option_monad PCUICCumulativitySpec.lift_predicate
    PCUICAst.pparams PCUICAst.pindices PCUICAst.preturn PCUICAst.pcontext
    PCUICAst.puinst PCUICAst.psort] in low_at, high_at.
  destruct (map_option_out (map trans p.(PCUICAst.pparams))) as [paramsE|]; [|discriminate].
  destruct (map_option_out (map trans p.(PCUICAst.pindices))) as [indicesE|]; [|discriminate].
  destruct (trans p.(PCUICAst.preturn)) as [bodyE|]; [|discriminate].
  destruct (trans scrutinee) as [scrutineeE|]; [|discriminate].
  destruct branches as [|branch branches].
  2: { cbn [map map_option_out] in low_at.
    destruct (trans branch.(PCUICAst.bbody)); [|discriminate].
    destruct (map_option_out _) in low_at; discriminate. }
  cbn [translate_case predicate_names case_instance case_sort case_parameters case_indices
    case_return] in low_at, high_at.
  eapply (translate_empty_case_motive_up ΣE target_formed.1 ΓE ci.(ci_ind)
    p.(PCUICAst.puinst) p.(PCUICAst.psort) raised
    (map decl_name p.(PCUICAst.pcontext)) paramsE indicesE bodyE scrutineeE low high TE);
    try eassumption.
  - eapply translation_wf_sort; [exact environment_at|exact valid].
  - now rw -(translation_universe_constraints _ _ _ environment_at).
Qed.
End OrdinaryComparison.



(** The generator ignores the universe environment and instantiates every
    term and sort of the same declaration signature. *)
Lemma empty_eliminator_type_universes {cf : checker_flags} Σ Σ' mib ind idecl u s v T :
  PElimTyping.wf pelim_empty_positivity_criterion empty_positivity_induction_hypotheses Σ.1 ->
  declared_inductive Σ.1 ind mib idecl ->
  generate_eliminator_type empty_positivity_induction_hypotheses Σ mib ind u s = Some T ->
  generate_eliminator_type empty_positivity_induction_hypotheses Σ' mib ind (subst_instance v u)
    (subst_instance_sort v s) = Some (subst_instance v T).
Proof.
  intros formed declared generated.
  destruct (native_empty_eliminator_type_inv Σ.1 formed Σ mib ind idecl u s T
    declared generated) as [finite ->].
  destruct declared as [declared selected].
  pose proof (empty_positivity_declared_components_empty Σ.1 formed _ _ declared) as empty.
  rewrite (native_empty_eliminator_type Σ' mib ind idecl _ _ selected finite empty).
  unfold PElimEmptySignature.eliminator_type.
  now rw subst_instance_it_mkProd_or_LetIn eliminator_context_universes result_type_universes.
Qed.

(** Instantiate a target declaration's abstract universe parameters before
    using its arity in the empty-case translation. *)
Lemma empty_positivity_target_typing_universe_instance {cf : checker_flags} Σ extension u Γ t T :
  PElimTyping.wf_ext pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses (Σ.1, extension) ->
  PElimLookup.consistent_instance_ext Σ extension u ->
  PElimTyping.typing empty_positivity_induction_hypotheses
    (Σ.1, extension) Γ t T ->
  PElimTyping.typing empty_positivity_induction_hypotheses
    Σ (subst_instance u Γ) (subst_instance u t) (subst_instance u T).
Proof.
  destruct Σ as [globals univs].
  intros [[universes declarations] ext] valid typed.
  eapply PElimUniverseTransport.typing_universe_instance with (Σ := (globals, extension)); try eassumption.
  - exact (unbox universes).
  - exact (unbox ext).
  - intros. eapply empty_eliminator_type_universes; [exact (universes, declarations)|..]; eassumption.
  - intros c mib idecl decl selected.
    exact (target_declared_constructor_absent globals (universes, declarations) c mib idecl decl selected).
Qed.

Section TargetArity.
Context {cf : checker_flags}.
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses).
Local Abbreviation formed := (PElimTyping.wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses).

Local Lemma target_declaration_universes_formed Σ kn decl :
  formed Σ ->
  In (kn, decl) Σ.(declarations) ->
  PElimGlobalMaps.on_udecl Σ.(universes) (universes_decl_of_decl decl).
Proof.
  destruct Σ as [univs decls retro].
  intros [_ checked]. cbn in checked |- *.
  induction checked as [|prefix name d prefix_formed ih head]; cbn.
  - contradiction.
  - intros [here|earlier].
    + injection here as <- <-. exact (PElimGlobalMaps.on_udecl_udecl _ _ _ _ _ _ head).
    + exact (ih earlier).
Qed.

(** A well-formed target declaration supplies its arity in the full target
    environment at each consistent instance. *)
Lemma empty_positivity_instantiated_inductive_arity Σ ind mib idecl u :
  formed Σ.1 ->
  declared_inductive Σ.1 ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  ∑ s, typed Σ [] (it_mkProd_or_LetIn (subst_instance u (mib.(ind_params) ,,, idecl.(ind_indices)))
      (Sort.super (subst_instance_sort u idecl.(ind_sort)))
      (tSort (subst_instance_sort u idecl.(ind_sort)))) (tSort s).
Proof.
  intros environment_wf declared valid.
  assert (declared_udecl : PElimGlobalMaps.on_udecl Σ.1.(universes) mib.(ind_universes)).
  { exact (target_declaration_universes_formed _ _ (InductiveDecl mib) environment_wf (proj1 declared)). }
  destruct (PElimWeakeningEnv.declared_inductive_arity_typing pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses Σ.1
    (empty_eliminator_type_extends Σ.1 environment_wf)
    (empty_eliminator_reduct_extends Σ.1 environment_wf)
    ind mib idecl environment_wf declared) as [s arity].
  assert (found : lookup_env Σ.1 ind.(inductive_mind) = Some (InductiveDecl mib)).
  { apply lookup_global_Some_iff_In_NoDup; [eapply PElimGlobalMaps.NoDup_on_global_decls;
      exact environment_wf.2|exact (proj1 declared)]. }
  destruct (PElimGlobalMaps.lookup_on_global_env environment_wf found)
    as [prefix [_ [_ block_formed]]].
  pose proof (Alli_nth_error _ _ _ _ _ _ (PElimGlobalMaps.onInductives block_formed) (proj2 declared))
    as component.
  pose proof (PElimGlobalMaps.ind_arity_eq component) as shape.
  pose proof (empty_positivity_target_typing_universe_instance Σ mib.(ind_universes) u [] _ _
    (environment_wf, box declared_udecl) valid arity) as instantiated.
  exists (subst_instance_sort u s).
  rw shape -it_mkProd_or_LetIn_app subst_instance_it_mkProd_or_LetIn
    PCUICUnivSubstitutionConv.subst_instance_univ_super in instantiated.
  exact instantiated.
Qed.

Local Lemma typing_under_product_telescope Σ Γ Δ T U s :
  typed Σ Γ (it_mkProd_or_LetIn Δ s T) U ->
  ∑ V, typed Σ (Γ ,,, Δ) T V.
Proof.
  induction Δ as [|[na [value|] A sd] Δ ih] in T, U, s |- *.
  - cbn. now exists U.
  - intro term_typed. cbn [it_mkProd_or_LetIn fold_left] in term_typed.
    destruct (ih _ _ _ term_typed) as [V let_typed].
    destruct (PElimAnnotatedSpine.annotated_let_body _ _ _ _ _ _ _ _ _ let_typed) as [_ body_typed].
    now exists (tSort s).
  - intro term_typed. cbn [it_mkProd_or_LetIn fold_left] in term_typed.
    destruct (ih _ _ _ term_typed) as [V product_typed].
    exists (tSort s). eapply PElimAnnotatedSpine.annotated_prod_codomain. exact product_typed.
Qed.

(** Instantiate the declaration’s parameter and index telescope, with all
    assumptions and local definitions retained in their original order. *)
Lemma empty_positivity_instantiated_inductive_context Σ ind mib idecl u :
  formed Σ.1 ->
  declared_inductive Σ.1 ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  PElimEnvTyping.All_local_env (PElimEnvTyping.lift_typing1 (typed Σ))
    (subst_instance u (mib.(ind_params) ,,, idecl.(ind_indices))).
Proof.
  intros environment_wf declared valid.
  destruct (empty_positivity_instantiated_inductive_arity _ _ _ _ _ environment_wf declared valid)
    as [s arity].
  destruct (typing_under_product_telescope _ _ _ _ _ _ arity) as [V final_typed].
  pose proof (PElimTypingProperties.typing_wf_local _ _ _ _ _ final_typed) as local.
  unfold app_context in local. now rw app_nil_r in local.
Qed.

End TargetArity.

Section DeclarationUniverseSorts.
Context {cf : checker_flags}.
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses).
Local Abbreviation formed := (PElimTyping.wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses).

(** A declared constant whose type is a literal sort carries universe
    well-formedness in its own recorded universe context. *)
Local Lemma declared_constant_literal_sort Σ kn decl s :
  formed Σ ->
  declared_constant Σ kn decl ->
  decl.(cst_type) = tSort s ->
  wf_sort (Σ, decl.(cst_universes)) s.
Proof.
  destruct Σ as [univs decls retro].
  intros [_ declarations_formed] declared literal.
  change (In (kn, ConstantDecl decl) decls) in declared.
  cbn in declarations_formed |- *.
  induction declarations_formed as [|prefix name d prefix_formed ih head].
  - contradiction.
  - destruct declared as [here|older].
    + inversion here; subst name d.
      pose proof (PElimGlobalMaps.on_global_decl_d _ _ _ _ _ _ head) as checked.
      destruct checked as [[value [q [sorted flags]]] quotient].
      cbn in sorted. rw literal in sorted.
      change (wf_sort (mk_global_env univs prefix retro, decl.(cst_universes)) s).
      now eapply PElimUniverseCongruence.typing_sort_wf.
    + apply ih. exact older.
Qed.

(** A declaration's own universe context checks the sort before the requested
    instance replaces its bound levels. *)
Lemma empty_positivity_constant_instance_sort (Σ : global_env_ext) kn decl u s :
  formed Σ.1 ->
  declared_constant Σ kn decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  decl.(cst_type)@[u] = tSort s ->
  wf_sort Σ s.
Proof.
  intros environment declared valid.
  destruct (decl.(cst_type)) eqn:literal;
    cbn [subst_instance PElimAst.subst_instance_constr]; try discriminate.
  intros [= <-].
  pose proof (declared_constant_literal_sort _ _ _ _ environment declared literal) as formed_sort.
  destruct Σ as [globals target].
  exact (PElimUniverseTransport.wf_sort_universe_instance (globals, decl.(cst_universes)) target u
    (unbox environment.1) valid _ formed_sort).
Qed.

(** The final sort inside the instantiated arity is a typed literal. *)
Lemma empty_positivity_inductive_instance_sort (Σ : global_env_ext) ind mib idecl u :
  formed Σ.1 ->
  declared_inductive Σ ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  wf_sort Σ (subst_instance_sort u idecl.(ind_sort)).
Proof.
  intros environment declared valid.
  destruct (empty_positivity_instantiated_inductive_arity _ _ _ _ _ environment declared valid)
    as [s arity].
  destruct (typing_under_product_telescope _ _ _ _ _ _ arity) as [T sorted].
  eapply PElimUniverseCongruence.typing_sort_wf. exact sorted.
Qed.
End DeclarationUniverseSorts.


From MetaRocq.PElim Require Import PElimAnnotatedSpine PElimSubstitution PElimLiftSubst PElimContextConversion.
From MetaRocq.PElim.Syntax Require Import PElimTelescopeSubstitution.

Import PElimTyping PElimTypingProperties PElimEnvTyping PElimLookup.
Import PElimWeakening PElimClosedTyping.

Section EmptyCaseArguments.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : global_env_ext).
Context (formed : PElimTyping.wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses ΣE.1).
Local Abbreviation trans := (translate_term translate_case reject_recursive_block
  reject_recursive_block ΣE).
Local Abbreviation trans_context := (translate_context translate_case reject_recursive_block
  reject_recursive_block ΣE).
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses ΣE).
Local Abbreviation typing_witness := (translated_typing empty_positivity_induction_hypotheses translate_case reject_recursive_block reject_recursive_block ΣE).

(** Transport the source case rule's declared argument walk and recover the
    separate translation equations for parameters and indices. *)
Lemma empty_positivity_translate_case_arguments Γ ΓE mib idecl mibE ideclE u params indices :
  trans_context Γ = Some ΓE ->
  trans_context (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl u)) =
    Some (List.rev (ind_telescope mibE ideclE u)) ->
  PCUICAst.PCUICEnvTyping.ctx_inst
    (fun Δ t A => PCUICTyping.typing Σ Δ t A × typing_witness Δ t A)
    Γ (params ++ indices) (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl u)) ->
  ∑ paramsE indicesE,
    All2 (fun t tE => trans t = Some tE) params paramsE ×
    All2 (fun t tE => trans t = Some tE) indices indicesE ×
    ctx_inst typed ΓE (paramsE ++ indicesE) (List.rev (ind_telescope mibE ideclE u)).
Proof.
  intros context_at telescope_at arguments.
  assert (argument_translation : forall t ty,
    (PCUICTyping.typing Σ Γ t ty × typing_witness Γ t ty) ->
    ∑ tE tyE, trans t = Some tE × trans ty = Some tyE × typed ΓE tE tyE).
  { intros t ty [_ translated]. eapply translated_typing_at_context; eassumption. }
  assert (telescope_substitution : forall value valueE Δ ΔE,
    trans value = Some valueE -> trans_context Δ = Some ΔE ->
    trans_context (PCUICAst.PCUICEnvironment.subst_telescope [value] 0 Δ) =
      Some (subst_telescope [valueE] 0 ΔE)).
  { intros value valueE Δ ΔE value_at translated. unfold translate_context.
    apply translate_subst_telescope; [|exact translated].
    intros t cutoff. apply translate_reject_term_subst; [exact formed|].
    constructor; [exact value_at|constructor]. }
  destruct (translate_ctx_inst translate_case reject_recursive_block reject_recursive_block
    ΣE _ _ Γ ΓE argument_translation telescope_substitution _ _ _ arguments telescope_at)
    as [argsE [args_at walked]].
  apply map_option_out_map_Some in args_at.
  destruct (All2_app_inv_l _ _ _ _ _ _ args_at)
    as [paramsE [indicesE [-> [params_at indices_at]]]].
  now exists paramsE, indicesE.
Qed.
End EmptyCaseArguments.

Section MotiveArgumentsFormation.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed :=
  (PElimTyping.typing empty_positivity_induction_hypotheses Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation sorted_context := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).

Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred empty_positivity_induction_hypotheses Σ Γ t T).

Local Lemma sorted_context_subst σ cutoff Δ :
  sorted_context Δ -> sorted_context (subst_context σ cutoff Δ).
Proof.
  induction 1 as [|decl Δ sort_ok _ ih]; [constructor|].
  rw subst_context_snoc /snoc. now constructor.
Qed.

(** A checked parameter application specializes the component's indices and
    scrutinee context, substituting parameter definitions at each let. *)
Lemma empty_positivity_motive_arguments_formed Γ ind mib idecl u params :
  let parameter_context := subst_instance u mib.(ind_params) in
  let raw := PElimEmptySignature.argument_context ind mib idecl u in
  ctx_inst typed Γ params (List.rev parameter_context) ->
  local (raw ++ parameter_context ++ Γ) ->
  sorted_context raw ->
  local (motive_arguments ind mib idecl u params ++ Γ) ×
  sorted_context (motive_arguments ind mib idecl u params).
Proof.
  intros parameter_context raw parameter_walk formed sorts.
  pose proof (wf_local_subst_spine _ _ substitute Γ params
    (List.rev parameter_context) raw parameter_walk) as instantiate.
  rw List.rev_involutive in instantiate.
  destruct (instantiate formed) as [values [computed formed']].
  pose proof (parameter_walk_expand_lets parameter_context params values raw computed) as context_at.
  change (subst_context values 0 raw = motive_arguments ind mib idecl u params) in context_at.
  rewrite <- context_at.
  split; [exact formed'|now apply sorted_context_subst].
Qed.

End MotiveArgumentsFormation.


Section FocusedMotive.
Context {cf : checker_flags} (ΣE : global_env_ext).
Local Abbreviation trans :=
  (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation trans_context :=
  (translate_context translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation context_at depth := (DeclarationTranslation.translate_context (fun _ => trans) depth).
Local Abbreviation typed :=
  (PElimTyping.typing empty_positivity_induction_hypotheses ΣE).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation typing_witness := (translated_typing empty_positivity_induction_hypotheses translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation sorted_context := (All (fun d : context_decl => wf_sort ΣE d.(decl_sort))).

(** The instantiated declaration gives the raw motive domain and the name
    cache in the match gives the binders used by the translated return. *)
Lemma empty_positivity_focused_motive_data Γ ΓE ind mib mibE idecl ideclE p paramsE s :
  PElimTyping.wf pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses ΣE.1 ->
  trans_context Γ = Some ΓE ->
  context_at 0 mib.(PCUICAst.PCUICEnvironment.ind_params) = Some mibE.(ind_params) ->
  context_at #|mib.(PCUICAst.PCUICEnvironment.ind_params)| idecl.(PCUICAst.PCUICEnvironment.ind_indices) =
    Some ideclE.(ind_indices) ->
  idecl.(PCUICAst.PCUICEnvironment.ind_sort) = ideclE.(ind_sort) ->
  idecl.(PCUICAst.PCUICEnvironment.ind_relevance) = ideclE.(ind_relevance) ->
  subst_instance_instance p.(PCUICAst.puinst) (abstract_instance mib.(PCUICAst.PCUICEnvironment.ind_universes)) =
    p.(PCUICAst.puinst) ->
  PCUICCases.wf_predicate mib idecl p ->
  All2 (fun t tE => trans t = Some tE) p.(PCUICAst.pparams) paramsE ->
  typing_witness (PCUICCases.case_predicate_context ind mib idecl p ++ Γ)
    p.(PCUICAst.preturn) (PCUICAst.tSort s) ->
  let raw := motive_arguments ind mibE ideclE p.(PCUICAst.puinst) paramsE in
  let named := map2 set_binder_name (forget_types p.(PCUICAst.pcontext)) raw in
  All2 same_decl_up_to_name raw named ×
  ∑ body, trans p.(PCUICAst.preturn) = Some body × typed (named ++ ΓE) body (tSort s).
Proof.
  intros formed context_at' params_at indices_at sort_at relevance_at instance wf_pred params return_typed raw named.
  split.
  - exact (motive_arguments_names_related ΣE ind mib mibE idecl ideclE p paramsE wf_pred indices_at relevance_at).
  - pose proof (translate_reject_case_predicate_context ΣE formed ind mib mibE idecl ideclE p
      paramsE params_at indices_at sort_at relevance_at instance params) as predctx_at.
    assert (extended_at : trans_context (PCUICCases.case_predicate_context ind mib idecl p ++ Γ)
      = Some (named ++ ΓE)).
    { unfold translate_context. apply (DeclarationLemmas.translate_context_declarations _ _ _ _).2.
      apply All2_app; eapply (DeclarationLemmas.translate_context_declarations _ _ _ _).1; eassumption. }
    destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ extended_at return_typed)
      as [body [sortE [body_at [sorted_at body_typed]]]].
    cbn in sorted_at. injection sorted_at as <-. now exists body.
Qed.

(** The focused raw motive product is sorted directly by its telescope. *)
Lemma empty_motive_product_sorted Γ Δ s :
  local (Δ ++ Γ) -> sorted_context Δ -> wf_sort ΣE s ->
  typed Γ (it_mkProd_or_LetIn Δ (Sort.super s) (tSort s))
    (tSort (it_sort_of_prod Δ (Sort.super s))).
Proof.
  intros formed sorts s_valid.
  apply type_annotated_prod; [exact sorts|now apply wf_sort_super|].
  now apply type_Sort.
Qed.
End FocusedMotive.


Section FocusedArguments.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed :=
  (PElimTyping.typing empty_positivity_induction_hypotheses Σ).

(** Complete the checked parameter and index walk with its structural
    argument and remove the parameter prefix from the resulting walk. *)
Lemma focused_motive_arguments_typed Γ ind mib idecl u params indices scrutinee :
  let parameter_context := subst_instance u mib.(ind_params) in
  #|params| = context_assumptions parameter_context ->
  #|indices| = context_assumptions (subst_instance u idecl.(ind_indices)) ->
  ctx_inst typed Γ (params ++ indices) (List.rev (ind_telescope mib idecl u)) ->
  typed Γ scrutinee (tInd ind u (params ++ indices)) ->
  ∑ values, spine_substitution (List.rev parameter_context) params [] = Some values ×
    ctx_inst typed Γ params (List.rev parameter_context) ×
    ctx_inst typed Γ (indices ++ [scrutinee])
      (List.rev (motive_arguments ind mib idecl u params)).
Proof.
  intros parameter_context npars nindices full scrutinee_typed.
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
  assert (structural_walk : ctx_inst typed Γ [scrutinee]
    (subst_telescope values 0 [scrutinee_decl])).
  { rw subst_telescope_cons. apply ctx_inst_ass; [|constructor].
    unfold scrutinee_decl. cbn [vass decl_type subst_decl map_decl subst].
    now rw supplied. }
  pose proof (ctx_inst_concat typed Γ tel [scrutinee_decl] (params ++ indices)
    [scrutinee] [] values) as extend.
  rw !subst_telescope_empty in extend.
  pose proof (extend full full_at structural_walk) as combined.
  assert (telescope_eq : tel ++ [scrutinee_decl] = List.rev parameter_context ++ List.rev raw).
  { unfold tel, scrutinee_decl, raw, PElimEmptySignature.argument_context, app_context.
    rw List.rev_involutive ind_telescope_eq !List.rev_app_distr. now rw app_assoc. }
  rw telescope_eq -app_assoc in combined.
  destruct (spine_substitution_succeeds (List.rev parameter_context) params [] ltac:(now rw context_assumptions_rev))
    as [param_values param_at].
  pose proof (ctx_inst_split_at typed Γ (List.rev parameter_context) (List.rev raw)
    params (indices ++ [scrutinee]) [] param_values param_at) as split_walk.
  rw !subst_telescope_empty in split_walk.
  destruct (split_walk combined) as [parameter_walk index_walk].
  exists param_values. split; [exact param_at|]. split; [exact parameter_walk|].
  assert (focused_at : subst_context param_values 0 raw = motive_arguments ind mib idecl u params)
    by exact (parameter_walk_expand_lets _ _ _ _ param_at).
  pose proof (f_equal (@List.rev context_decl) focused_at) as focused_rev.
  pose proof (rev_subst_telescope param_values 0 (List.rev raw)) as reverse_substitution.
  rw List.rev_involutive in reverse_substitution.
  rw -reverse_substitution List.rev_involutive in focused_rev.
  now rw focused_rev in index_walk.
Qed.
End FocusedArguments.

Section EmptySignatureTyping.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed := (typing empty_positivity_induction_hypotheses Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation sorts := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).
Context (formed : wf pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses Σ.1).

Local Lemma empty_signature_weakening :
  (forall Γ t T, typed Γ t T ->
    typing_insert_pred empty_positivity_induction_hypotheses (Σ := Σ) Γ t T) ×
  (forall Γ t u T,
    PElimCumulativitySpec.convSpec0 empty_positivity_induction_hypotheses
      (PElimTyping.typing empty_positivity_induction_hypotheses) Σ Γ t u T ->
    comparison_insert_pred empty_positivity_induction_hypotheses (Σ := Σ) Γ t u T).
Proof.
  assert (constant_types : forall c decl, declared_constant Σ c decl -> closedn 0 decl.(cst_type)).
  { intros c decl declared. exact (declared_constant_closed _ _ _ formed _ _ declared).1. }
  assert (constant_bodies : forall c decl body, declared_constant Σ c decl ->
    decl.(cst_body) = Some body -> closedn 0 body).
  { intros c decl body declared at_body.
    exact ((declared_constant_closed _ _ _ formed _ _ declared).2 _ at_body). }
  exact (typing_comparison_insert empty_positivity_induction_hypotheses (Σ := Σ)
    (target_declared_constructor_absent Σ.1 formed)
    constant_types constant_bodies (declared_inductive_telescope_closed _ _ _ formed)
    (target_eliminator_type_closed Σ formed)).
Qed.

Local Lemma empty_signature_substitution :
  (forall Γ t T, typed Γ t T -> typing_subst_pred empty_positivity_induction_hypotheses Σ Γ t T) ×
  (forall Γ t t' T, convSpec0 empty_positivity_induction_hypotheses
    (PElimTyping.typing empty_positivity_induction_hypotheses) Σ Γ t t' T -> comparison_subst_pred empty_positivity_induction_hypotheses Σ Γ t t' T).
Proof.
  assert (constant_types : forall c decl, declared_constant Σ c decl -> closedn 0 decl.(cst_type)).
  { intros c decl declared. exact (declared_constant_closed _ _ _ formed _ _ declared).1. }
  assert (constant_bodies : forall c decl b, declared_constant Σ c decl ->
    decl.(cst_body) = Some b -> closedn 0 b).
  { intros c decl b declared at_body.
    exact ((declared_constant_closed _ _ _ formed _ _ declared).2 _ at_body). }
  exact (typing_comparison_subst empty_positivity_induction_hypotheses Σ empty_signature_weakening.1
    (target_declared_constructor_absent Σ.1 formed)
    constant_types constant_bodies (declared_inductive_telescope_closed _ _ _ formed)
    (target_eliminator_type_closed Σ formed)).
Qed.

Local Lemma empty_signature_self_inst Γ Δ :
  local (Δ ++ Γ) -> sorts Δ ->
  ctx_inst typed (Δ ++ Γ) (to_extended_list Δ) (List.rev (lift_context #|Δ| 0 Δ)).
Proof.
  intros local_ctx valid_sorts.
  exact (ctx_inst_self _ Σ empty_signature_weakening.1 empty_signature_weakening.2
    empty_signature_substitution.1 (target_declared_constructor_absent Σ.1 formed) Γ Δ valid_sorts local_ctx).
Qed.

Local Lemma target_inductive_relevance ind mib idecl :
  declared_inductive Σ.1 ind mib idecl ->
  isSortRel idecl.(ind_sort) idecl.(ind_relevance).
Proof.
  intros [declared selected].
  assert (found : lookup_env Σ.1 ind.(inductive_mind) = Some (InductiveDecl mib)).
  { apply lookup_global_Some_iff_In_NoDup; [eapply PElimGlobalMaps.NoDup_on_global_decls;
      exact formed.2|exact declared]. }
  destruct (PElimGlobalMaps.lookup_on_global_env formed found)
    as [prefix [_ [_ block_formed]]].
  exact (PElimGlobalMaps.ind_relevance_compat
    (Alli_nth_error _ _ _ _ _ _ (PElimGlobalMaps.onInductives block_formed) selected)).
Qed.

(** The scrutinee declaration extends the instantiated arity by applying the
    inductive to the assumption variables, including across local definitions. *)
Lemma empty_argument_context_formed Γ ind mib idecl u :
  local Γ -> declared_inductive Σ.1 ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  sorts (subst_instance u mib.(ind_params)) ->
  sorts (PElimEmptySignature.argument_context ind mib idecl u) ->
  local (Γ ,,, subst_instance u mib.(ind_params) ,,,
    PElimEmptySignature.argument_context ind mib idecl u).
Proof.
  intros outer declared valid param_sorts argument_sorts.
  set (arity := subst_instance u (mib.(ind_params) ,,, idecl.(ind_indices))).
  pose proof (empty_positivity_instantiated_inductive_context Σ ind mib idecl u
    formed declared valid) as local_arity.
  assert (arity_closed : closedn_ctx 0 arity).
  { exact (declared_inductive_telescope_closed _ _ _ formed ind mib idecl u declared). }
  pose proof (wf_local_insert_context _ _ empty_signature_weakening.1 [] arity Γ) as moved.
  rw !app_nil_r in moved.
  specialize (moved local_arity outer).
  rw (lift_context_closed _ _ _ arity_closed) in moved.
  assert (arity_sorts : sorts arity).
  { unfold arity. rw PElimClosed.subst_instance_app_ctx. apply All_app_inv.
    - unfold PElimEmptySignature.argument_context in argument_sorts.
      now inversion argument_sorts.
    - exact param_sorts. }
  pose proof (empty_signature_self_inst Γ arity moved arity_sorts) as arguments.
  rw (lift_context_closed _ _ _ arity_closed) in arguments.
  assert (domain : typed (arity ++ Γ) (tInd ind u (to_extended_list arity))
    (tSort (subst_instance_sort u idecl.(ind_sort)))).
  { eapply type_Ind; eassumption. }
  unfold PElimEmptySignature.argument_context.
  unfold arity in *. rw PElimClosed.subst_instance_app_ctx in domain, moved |- *.
  unfold app_context in domain, moved |- *. rw -app_assoc in domain, moved.
  change (local (vass (mkBindAnn (nNamed "x") idecl.(ind_relevance))
    (subst_instance_sort u idecl.(ind_sort))
    (tInd ind u (to_extended_list (subst_instance u idecl.(ind_indices) ++ subst_instance u mib.(ind_params)))) ::
    (subst_instance u idecl.(ind_indices) ++ subst_instance u mib.(ind_params) ++ Γ))).
  apply localenv_cons_abs; [exact moved|].
  split; [exact tt|].
  exists (subst_instance_sort u idecl.(ind_sort)). split; [exact domain|].
  constructor. split; [reflexivity|].
  exact (relevance_subst _ _ _ (target_inductive_relevance ind mib idecl declared)).
Qed.

Local Lemma all_lift_decl_sort n k Δ :
  sorts Δ -> sorts (lift_context n k Δ).
Proof.
  induction 1 as [|d Δ sort_ok tail ih]; [constructor|].
  rw lift_context_cons. constructor; [exact sort_ok|exact ih].
Qed.

Local Lemma to_extended_list_lift_context n k Δ :
  to_extended_list (lift_context n k Δ) = to_extended_list Δ.
Proof.
  unfold to_extended_list.
  generalize 0 as depth.
  induction Δ as [|[na [b|] A sd] Δ ih]; intro depth; [reflexivity|..].
  all: rw lift_context_cons !to_extended_list_k_cons; cbn [decl_body lift_decl map_decl]; now rw ih.
Qed.

Local Lemma motive_context_length ind mib u s :
  #|PElimEmptySignature.motive_context ind mib u s| = #|mib.(ind_bodies)|.
Proof. unfold PElimEmptySignature.motive_context. now rw List.length_rev mapi_length. Qed.

Local Lemma motive_context_nth ind mib idecl u s :
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  let arguments := lift_context ind.(inductive_ind) 0
    (PElimEmptySignature.argument_context ind mib idecl u) in
  nth_error (PElimEmptySignature.motive_context ind mib u s)
    (#|mib.(ind_bodies)| - S ind.(inductive_ind)) =
  Some (vass (mkBindAnn (nNamed "P") Relevant)
    (it_sort_of_prod arguments (Sort.super s))
    (it_mkProd_or_LetIn arguments (Sort.super s) (tSort s))).
Proof.
  intros selected arguments.
  pose proof (nth_error_Some_length selected) as bound.
  assert (reversed : #|mib.(ind_bodies)| - S ind.(inductive_ind) <
    #|PElimEmptySignature.motive_context ind mib u s|).
  { rw motive_context_length. lia. }
  rw (nth_error_rev _ _ reversed).
  unfold PElimEmptySignature.motive_context.
  rw rev_involutive List.length_rev mapi_length.
  replace (#|mib.(ind_bodies)| - S (#|mib.(ind_bodies)| - S ind.(inductive_ind)))
    with ind.(inductive_ind) by lia.
  destruct ind. now rw nth_error_mapi selected.
Qed.

Local Lemma motive_product_relevant Δ s :
  isSortRel (it_sort_of_prod Δ (Sort.super s)) Relevant.
Proof.
  assert (product_is_type : forall Ξ u, exists v,
    it_sort_of_prod Ξ (sType u) = sType v).
  { induction Ξ as [|[na [b|] A sd] Ξ ih]; intros u; cbn.
    - now exists u.
    - exact (ih u).
    - destruct sd; apply ih. }
  destruct (Sort.super s) as [| |u] eqn:eq; [destruct s; discriminate eq|destruct s; discriminate eq|].
  destruct (product_is_type Δ u) as [v ->]. reflexivity.
Qed.

Local Lemma empty_motive_telescope_formed Γ ind mib u s :
  let params := subst_instance u mib.(ind_params) in
  local (Γ ,,, params) -> wf_sort Σ s ->
  (forall i component, nth_error mib.(ind_bodies) i = Some component ->
    let args := PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mib component u in
    local (Γ ,,, params ,,, args) × sorts args) ->
  local (Γ ,,, params ,,, PElimEmptySignature.motive_context ind mib u s) ×
  sorts (PElimEmptySignature.motive_context ind mib u s).
Proof.
  intros params base s_ok components.
  unfold PElimEmptySignature.motive_context, mapi.
  unfold app_context in *.
  set (decl_for := fun i (component : one_inductive_body) =>
    let args := lift_context i 0
      (PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mib component u) in
    vass (mkBindAnn (nNamed "P") Relevant) (it_sort_of_prod args (Sort.super s))
      (it_mkProd_or_LetIn args (Sort.super s) (tSort s))).
  change (local (List.rev (mapi_rec decl_for mib.(ind_bodies) 0) ++ params ++ Γ) ×
    sorts (List.rev (mapi_rec decl_for mib.(ind_bodies) 0))).
  assert (super_ok := wf_sort_super (Σ := Σ) s s_ok).
  enough (walk : forall remaining depth previous,
    #|previous| = depth ->
    local (previous ++ params ++ Γ) -> sorts previous ->
    (forall i component, nth_error remaining i = Some component ->
      nth_error mib.(ind_bodies) (depth + i) = Some component) ->
    local (List.rev (mapi_rec decl_for remaining depth) ++ previous ++ params ++ Γ) ×
    sorts (List.rev (mapi_rec decl_for remaining depth) ++ previous)).
  { specialize (walk mib.(ind_bodies) 0 [] eq_refl base (All_nil) (fun _ _ h => h)).
    cbn [app] in walk; now rw app_nil_r in walk. }
  induction remaining as [|component remaining ih].
  - intros. cbn. now split.
  - intros depth previous previous_len previous_local previous_sorts aligned.
    destruct (components depth component) as [raw_local raw_sorts].
    { replace depth with (depth + 0) by lia. exact (aligned 0 component eq_refl). }
    set (raw := PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) depth) mib component u) in *.
    pose proof (wf_local_insert_context _ _ empty_signature_weakening.1 (params ++ Γ)
      raw previous raw_local previous_local) as arg_local.
    rw previous_len in arg_local.
    set (arguments := lift_context depth 0 raw) in *.
    assert (arg_sorts : sorts arguments) by (apply all_lift_decl_sort; exact raw_sorts).
    assert (body_sorted : typed (arguments ++ previous ++ params ++ Γ)
      (tSort s) (tSort (Sort.super s))) by (now apply type_Sort).
    assert (product : typed (previous ++ params ++ Γ)
      (it_mkProd_or_LetIn arguments (Sort.super s) (tSort s))
      (tSort (it_sort_of_prod arguments (Sort.super s)))).
    { eapply type_annotated_prod; eassumption. }
    assert (declaration_ok : local (decl_for depth component :: previous ++ params ++ Γ)).
    { apply localenv_cons_abs; [exact previous_local|].
      split; [exact tt|]. eexists. split; [exact product|].
      constructor. split; [reflexivity|].
      unfold decl_for; cbn [vass decl_name binder_relevance].
      apply motive_product_relevant. }
    assert (declaration_sort : sorts (decl_for depth component :: previous)).
    { constructor; [|exact previous_sorts].
      apply wf_sort_annotated_prod; assumption. }
    cbn [mapi_rec List.rev].
    rw -!app_assoc.
    apply (ih (S depth) (decl_for depth component :: previous));
      [cbn; lia|exact declaration_ok|exact declaration_sort|].
    intros i selected found. replace (S depth + i) with (depth + S i) by lia.
    exact (aligned (S i) selected found).
Qed.

Local Lemma sorting_of_local_declaration Γ position declaration :
  local Γ -> nth_error Γ position = Some declaration ->
  typed Γ (lift0 (S position) declaration.(decl_type)) (tSort declaration.(decl_sort)).
Proof.
  intros local_Γ found.
  pose proof (All_local_env_nth_error local_Γ found) as checked.
  destruct checked as [body [sd [sorted [[same relevance]]]]].
  change (declaration.(decl_sort) = sd) in same. subst sd.
  pose proof (firstn_skipn (S position) Γ) as split_Γ.
  pose proof (nth_error_Some_length found) as bound.
  assert (prefix_length : #|firstn (S position) Γ| = S position).
  { rw length_firstn. lia. }
  pose proof (typing_lift_prefix _ _ empty_signature_weakening.1 (skipn (S position) Γ)
    (firstn (S position) Γ) declaration.(decl_type) (tSort declaration.(decl_sort))) as moved.
  rw split_Γ prefix_length in moved. exact (moved local_Γ sorted).
Qed.

Local Lemma empty_result_type_sorted Γ ind mib idecl u s :
  let Δ := PElimEmptySignature.argument_context ind mib idecl u in
  let motives := PElimEmptySignature.motive_context ind mib u s in
  let params := subst_instance u mib.(ind_params) in
  let arguments := lift_context #|motives| 0 Δ in
  let scope := arguments ++ motives ++ params ++ Γ in
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  local scope -> sorts Δ -> wf_sort Σ s ->
  typed scope (PElimEmptySignature.result_type ind mib idecl u s) (tSort s).
Proof.
  intros Δ motives params arguments scope selected local_scope arg_sorts output_sort.
  assert (argument_sorts : sorts arguments) by (now apply all_lift_decl_sort).
  pose proof (empty_signature_self_inst (motives ++ params ++ Γ) arguments local_scope argument_sorts) as walk.
  unfold arguments in walk.
  rw lift_context_length lift_context_same_cut motive_context_length
    to_extended_list_lift_context in walk.
  set (offset := #|Δ| + (#|mib.(ind_bodies)| - S ind.(inductive_ind))).
  set (motive_args := lift_context ind.(inductive_ind) 0 Δ).
  set (declaration := vass (mkBindAnn (nNamed "P") Relevant)
    (it_sort_of_prod motive_args (Sort.super s))
    (it_mkProd_or_LetIn motive_args (Sort.super s) (tSort s))).
  assert (found : nth_error scope offset = Some declaration).
  { assert (after_arguments : #|arguments| <= offset).
    { unfold arguments, offset. rw lift_context_length. lia. }
    unfold scope. rw (nth_error_app2 _ _ after_arguments).
    unfold arguments, offset. rw lift_context_length.
    replace (#|Δ| + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) - #|Δ|)
      with (#|mib.(ind_bodies)| - S ind.(inductive_ind)) by lia.
    apply nth_error_app_left. exact (motive_context_nth _ _ _ _ _ selected). }
  pose proof (type_Rel _ _ _ _ _ local_scope found) as head.
  pose proof (sorting_of_local_declaration _ _ _ local_scope found) as head_sorted.
  set (full_args := lift_context (#|Δ| + #|mib.(ind_bodies)|) 0 Δ).
  assert (motive_type : lift0 (S offset) declaration.(decl_type) =
    it_mkProd_or_LetIn full_args (Sort.super s) (tSort s)).
  { unfold declaration, motive_args, full_args. cbn [decl_type vass].
    rw lift_it_mkProd_or_LetIn lift_context_same_cut.
    pose proof (nth_error_Some_length selected) as bound.
    replace (S offset + ind.(inductive_ind)) with (#|Δ| + #|mib.(ind_bodies)|)
      by (unfold offset; lia).
    reflexivity. }
  assert (motive_sort : declaration.(decl_sort) = it_sort_of_prod full_args (Sort.super s)).
  { unfold declaration, motive_args, full_args. cbn [decl_sort vass].
    now rw !lift_it_sort_of_prod. }
  rw motive_type in head, head_sorted. rw motive_sort in head_sorted.
  assert (instantiation : ∑ τ,
    spine_substitution (List.rev full_args) (to_extended_list Δ) [] = Some τ ×
    typed scope (mkApps (tRel offset)
      (app_spine full_args (Sort.super s) (tSort s) (to_extended_list Δ)))
      (subst0 τ (tSort s)) ×
    typed scope (subst0 τ (tSort s)) (tSort (Sort.super s))).
  { eapply type_app_spine; [| | | | |exact head|exact head_sorted].
    - intros Γ0 na sd b A T q sorted.
      change (typed Γ0 (subst0 [b] T) (subst0 [b] (tSort q))).
      eapply PElimSubstitution.typing_subst0_definition; [exact empty_signature_substitution.1|exact sorted].
    - intros Γ0 na sd A B q a sorted checked.
      change (typed Γ0 (subst0 [a] B) (subst0 [a] (tSort q))).
      eapply PElimSubstitution.typing_subst0_assumption; [exact empty_signature_substitution.1|exact sorted|exact checked].
    - now apply all_lift_decl_sort.
    - now apply wf_sort_super.
    - unfold scope, arguments, motives. rw motive_context_length. exact walk. }
  destruct instantiation as [τ [_ [typed_result _]]].
  exact typed_result.
Qed.

(** The declared arity, one motive per mutual component, and the selected
    motive application supply the generated eliminator type. *)
Lemma empty_eliminator_signature_sorted Γ ind mib idecl u s :
  local Γ -> declared_inductive Σ.1 ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u -> wf_sort Σ s ->
  sorts (subst_instance u mib.(ind_params)) ->
  (forall i component, nth_error mib.(ind_bodies) i = Some component ->
    sorts (PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mib component u)) ->
  sorts (PElimEmptySignature.eliminator_context ind mib idecl u s) ×
  typed Γ (PElimEmptySignature.eliminator_type ind mib idecl u s)
    (tSort (it_sort_of_prod (PElimEmptySignature.eliminator_context ind mib idecl u s) s)).
Proof.
  intros local_Γ declared valid output_sort param_sorts argument_sorts.
  set (params := subst_instance u mib.(ind_params)).
  set (motives := PElimEmptySignature.motive_context ind mib u s).
  set (Δ := PElimEmptySignature.argument_context ind mib idecl u).
  assert (components : forall i component, nth_error mib.(ind_bodies) i = Some component ->
    let args := PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mib component u in
    local (Γ ,,, params ,,, args) × sorts args).
  { intros i component selected. split; [|exact (argument_sorts _ _ selected)].
    eapply empty_argument_context_formed; [exact local_Γ| |exact valid|exact param_sorts|].
    - split; [exact (proj1 declared)|exact selected].
    - exact (argument_sorts _ _ selected). }
  assert (focus_sorts : sorts Δ).
  { destruct ind. exact (argument_sorts _ _ (proj2 declared)). }
  assert (focus_local : local (Γ ,,, params ,,, Δ)).
  { exact (empty_argument_context_formed Γ ind mib idecl u local_Γ declared valid param_sorts focus_sorts). }
  pose proof ((All_local_env_app_inv focus_local).1) as param_local.
  destruct (empty_motive_telescope_formed Γ ind mib u s param_local output_sort components)
    as [motive_local motive_sorts].
  pose proof (wf_local_insert_context _ _ empty_signature_weakening.1 (params ++ Γ)
    Δ motives focus_local motive_local) as local_scope.
  pose proof (empty_result_type_sorted Γ ind mib idecl u s (proj2 declared)
    local_scope focus_sorts output_sort) as result_sorted.
  assert (signature_sorts : sorts (PElimEmptySignature.eliminator_context ind mib idecl u s)).
  { unfold PElimEmptySignature.eliminator_context. fold motives params Δ.
    repeat apply All_app_inv. all: try assumption.
    now apply all_lift_decl_sort. }
  split; [exact signature_sorts|].
  unfold PElimEmptySignature.eliminator_type.
  apply type_annotated_prod; [exact signature_sorts|exact output_sort|].
  unfold PElimEmptySignature.eliminator_context, app_context. rw -!app_assoc. exact result_sorted.
Qed.
End EmptySignatureTyping.

Section SourceSorts.
Context {cf : checker_flags}.
Local Existing Instance empty_positivity_criterion.
Local Existing Instance AlwaysRejectGuard.always_reject_guard.
Local Existing Instance AlwaysRejectGuard.always_reject_guard_correct.
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : PElimEnvironment.global_env_ext).
Context (source_formed : PCUICTyping.wf_ext Σ).
Context (environment_at : translate_environment translate_case reject_recursive_block reject_recursive_block
  admit_inductive (fun mib => mib) Σ = Some ΣE).
Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).

(** The sorts stored in the declaration's annotated products are valid at its actual instance. *)
Lemma source_instantiated_arity_sorts ind mib idecl u :
  PCUICAst.PCUICLookup.declared_inductive Σ.1 ind mib idecl ->
  PCUICAst.PCUICLookup.consistent_instance_ext Σ mib.(PCUICAst.PCUICEnvironment.ind_universes) u ->
  All (fun d : PCUICAst.PCUICEnvironment.context_decl => PCUICAst.PCUICLookup.wf_sort Σ d.(decl_sort))
      (subst_instance u mib.(PCUICAst.PCUICEnvironment.ind_params)) ×
  All (fun d : PCUICAst.PCUICEnvironment.context_decl => PCUICAst.PCUICLookup.wf_sort Σ d.(decl_sort))
      (subst_instance u idecl.(PCUICAst.PCUICEnvironment.ind_indices)) ×
  PCUICAst.PCUICLookup.wf_sort Σ (subst_instance_sort u idecl.(PCUICAst.PCUICEnvironment.ind_sort)).
Proof.
  intros declared instance_valid.
  pose proof (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := source_formed.1) declared).2 as component.
  destruct (PCUICAst.PCUICGlobalMaps.onArity component) as [_ [arity_sort [arity _]]].
  pose proof (PCUICTyping.declared_minductive_to_gen (wfΣ := source_formed.1) (proj1 declared)) as found.
  pose proof (PCUICUnivSubstitutionTyp.typing_subst_instance_decl Σ [] _ _ _ _ u
    source_formed.1 found arity instance_valid) as instantiated.
  rw (PCUICAst.PCUICGlobalMaps.ind_arity_eq component) in instantiated.
  rw !PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn in instantiated.
  pose proof (PCUICWfUniverses.typing_wf_universes source_formed.1 instantiated) as checked.
  apply andb_true_iff in checked as [universes checked_sort].
  move: (PCUICWfUniverses.wf_universes_it_mkProd_or_LetIn_inv universes) => /andP[params nested].
  move: (PCUICWfUniverses.wf_universes_it_mkProd_or_LetIn_inv nested) => /andP[indices final].
  assert (sorted_context : forall Δ, PCUICWfUniverses.wf_ctx_universes Σ Δ ->
    All (fun d : PCUICAst.PCUICEnvironment.context_decl => PCUICAst.PCUICLookup.wf_sort Σ d.(decl_sort)) Δ).
  { intros Δ. induction Δ as [|d Δ ih]; [now constructor|].
    unfold PCUICWfUniverses.wf_ctx_universes in *. cbn [forallb].
    move=> /andP[head tail]. constructor; [|now apply ih].
    unfold PCUICWfUniverses.wf_decl_universes, PCUICWfUniverses.on_decl_universes in head.
    move/and3P: head => [_ _ sorted].
    exact (ssrbool.elimT (PCUICWfUniverses.wf_sort_reflect Σ) sorted). }
  split; [now apply sorted_context|]. split; [now apply sorted_context|].
  exact (ssrbool.elimT (PCUICWfUniverses.wf_sort_reflect Σ) final).
Qed.
(** Declaration translation copies the sort stored on every binder. *)
Lemma translated_context_sorts depth Δ ΔE :
  DeclarationTranslation.translate_context (fun _ => trans) depth Δ = Some ΔE ->
  All (fun d : PCUICAst.PCUICEnvironment.context_decl =>
    PCUICAst.PCUICLookup.wf_sort Σ d.(decl_sort)) Δ ->
  All (fun d : context_decl => wf_sort ΣE d.(decl_sort)) ΔE.
Proof.
  intros translated sorts.
  apply (DeclarationLemmas.translate_context_declarations _ _ _ _).1 in translated.
  induction translated as [|d dE Δ ΔE related rest ih]; [constructor|].
  destruct d as [na [body|] A s]; inversion sorts as [|? ? sorted tail]; subst.
  all: unfold DeclarationLemmas.Translation.translate_decl in related; cbn [decl_type decl_body decl_sort decl_name] in related.
  all: destruct (trans A); [|discriminate].
  - cbn [bind] in related. destruct (trans body); [|discriminate].
    injection related as <-. constructor; [|now apply ih].
    eapply translation_wf_sort; eassumption.
  - injection related as <-. constructor; [|now apply ih].
    eapply translation_wf_sort; eassumption.
Qed.
End SourceSorts.

Section TargetSorts.
Context {cf : checker_flags}.
Local Existing Instance empty_positivity_criterion.
Local Existing Instance AlwaysRejectGuard.always_reject_guard.
Context (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ΣE : PElimEnvironment.global_env_ext).
Context (source_formed : PCUICTyping.wf_ext Σ).
Context (environment_at : translate_environment translate_case reject_recursive_block reject_recursive_block
  admit_inductive (fun mib => mib) Σ = Some ΣE).
Context (target_fresh : NoDup (map fst ΣE.1.(declarations))).

Local Lemma translated_inductive_component_count f mib mibE :
  DeclarationTranslation.translate_mutual_inductive_body f mib = Some mibE ->
  #|mib.(PCUICAst.PCUICEnvironment.ind_bodies)| = #|mibE.(ind_bodies)|.
Proof.
  unfold DeclarationTranslation.translate_mutual_inductive_body.
  destruct (DeclarationTranslation.translate_context f 0 mib.(PCUICAst.PCUICEnvironment.ind_params));
    [|discriminate]. cbn [bind].
  destruct (map_option_out (map _ mib.(PCUICAst.PCUICEnvironment.ind_bodies)))
    as [components|] eqn:translated; [|discriminate].
  intros [= <-]. cbn [ind_bodies].
  now pose proof (map_option_out_length _ _ translated) as length_at; rw length_map in length_at.
Qed.

(** The target block has one component for each source component, including after widening. *)
Lemma reverse_inductive_component_count kn mib mibE :
  PCUICAst.PCUICLookup.declared_minductive Σ.1 kn mib ->
  PElimLookup.declared_minductive ΣE.1 kn mibE ->
  #|mib.(PCUICAst.PCUICEnvironment.ind_bodies)| = #|mibE.(ind_bodies)|.
Proof.
  intros source target.
  pose proof (PCUICTyping.declared_minductive_to_gen (wfΣ := source_formed.1) source) as found.
  destruct (empty_positivity_declaration_lookup _ _ _ _ environment_at target_fresh found)
    as [declE [lookup_at translated]].
  pose proof (proj1 (lookup_global_Some_iff_In_NoDup _ _ _ target_fresh) target) as selected.
  change (lookup_env ΣE.1 kn = Some (InductiveDecl mibE)) in selected.
  rw selected in lookup_at. injection lookup_at as <-.
  cbn [translate_global_decl] in translated.
  destruct (admit_inductive mib); [|discriminate].
  destruct (DeclarationTranslation.translate_mutual_inductive_body _ mib) as [raw|] eqn:raw_at;
    [|discriminate].
  injection translated as <-.
  exact (translated_inductive_component_count _ _ _ raw_at).
Qed.
(** Transfer a particular component's checked arity to its exact target binders. *)
Lemma reverse_inductive_argument_sorts
    (target_formed : PElimTyping.wf pelim_empty_positivity_criterion
      empty_positivity_induction_hypotheses ΣE.1) kn mib mibE i ideclE u :
  PCUICAst.PCUICLookup.declared_minductive Σ.1 kn mib ->
  PElimLookup.declared_minductive ΣE.1 kn mibE ->
  nth_error mibE.(ind_bodies) i = Some ideclE ->
  PCUICAst.PCUICLookup.consistent_instance_ext Σ mib.(PCUICAst.PCUICEnvironment.ind_universes) u ->
  All (fun d : context_decl => wf_sort ΣE d.(decl_sort)) (subst_instance u mibE.(ind_params)) ×
  All (fun d : context_decl => wf_sort ΣE d.(decl_sort))
    (PElimEmptySignature.argument_context (mkInd kn i) mibE ideclE u).
Proof.
  intros source target selected instance_valid.
  pose proof (reverse_inductive_component_count _ _ _ source target) as count.
  assert (source_lt : i < #|mib.(PCUICAst.PCUICEnvironment.ind_bodies)|).
  { rewrite count. apply nth_error_Some. congruence. }
  destruct (nth_error mib.(PCUICAst.PCUICEnvironment.ind_bodies) i) as [idecl|] eqn:source_at.
  2: { apply nth_error_None in source_at. lia. }
  pose proof (PCUICTyping.declared_minductive_to_gen (wfΣ := source_formed.1) source) as found.
  destruct (empty_positivity_inductive_lookup Σ ΣE (mkInd kn i) mib idecl environment_at target_fresh target_formed found source_at)
    as [mibE' [ideclE' [lookup_at [params_at [indices_at [_ [sort_at _]]]]]]].
  pose proof (proj1 (lookup_global_Some_iff_In_NoDup _ _ _ target_fresh) target) as target_at.
  change (lookup_env ΣE.1 kn = Some (InductiveDecl mibE)) in target_at.
  assert (lookup_known : lookup_inductive ΣE.1 (mkInd kn i) = Some (mibE, ideclE)).
  { unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen. cbn. now rw target_at selected. }
  rw lookup_known in lookup_at. injection lookup_at as <- <-.
  destruct (source_instantiated_arity_sorts Σ source_formed (mkInd kn i) mib idecl u
    (conj source source_at) instance_valid) as [params [indices scrutinee_sort]].
  assert (move_sorts : forall depth Δ ΔE,
    DeclarationTranslation.translate_context
      (fun _ => translate_term translate_case reject_recursive_block reject_recursive_block ΣE)
      depth Δ = Some ΔE ->
    All (fun d : PCUICAst.PCUICEnvironment.context_decl =>
      PCUICAst.PCUICLookup.wf_sort Σ d.(decl_sort)) (subst_instance u Δ) ->
    All (fun d : context_decl => wf_sort ΣE d.(decl_sort)) (subst_instance u ΔE)).
  { intros depth Δ ΔE translated sorted.
    eapply (translated_context_sorts Σ ΣE environment_at depth); [|exact sorted].
    apply translate_context_universes; [intro t; apply translate_reject_term_universes|exact translated]. }
  split; [eapply move_sorts; eassumption|].
  unfold PElimEmptySignature.argument_context. constructor.
  - cbn. rw sort_at. eapply translation_wf_sort; eassumption.
  - eapply move_sorts; eassumption.
Qed.
End TargetSorts.


Section EmptyCaseEndpoint.
Context {cf : checker_flags}.
Local Existing Instance empty_positivity_criterion.
Local Existing Instance AlwaysRejectGuard.always_reject_guard.
Local Existing Instance AlwaysRejectGuard.always_reject_guard_correct.
Context (Σ : Source.global_env_ext) (ΣE : global_env_ext).
Context (source_formed : PCUICTyping.wf_ext Σ).
Context (target_formed : PElimTyping.wf_ext pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses ΣE).
Context (environment_at : environment_translation Σ = Some ΣE).

Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation trans_context := (translate_context translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses ΣE).
Local Abbreviation typing_witness := (translated_typing empty_positivity_induction_hypotheses translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation paired_typing :=
  (fun (_ : Source.global_env_ext) Γ t A => PCUICTyping.typing Σ Γ t A × typing_witness Γ t A).
Local Abbreviation paired_local :=
  (fun (_ : Source.global_env_ext) Γ => PCUICAst.PCUICEnvTyping.All_local_env
    (PCUICAst.PCUICEnvTyping.lift_typing1 (paired_typing Σ)) Γ).

(** The translated data for one empty case, including the type of the generated
    application as the named motive applied to the indices and scrutinee. *)
Record empty_case_endpoint Γ ci (p : PCUICAst.predicate PCUICAst.term) scrutinee mib idecl := {
  endpoint_context : context;
  endpoint_block : mutual_inductive_body;
  endpoint_component : one_inductive_body;
  endpoint_parameters : list term;
  endpoint_indices : list term;
  endpoint_return : term;
  endpoint_scrutinee : term;
  endpoint_output : term;
  endpoint_raw := motive_arguments ci.(ci_ind) endpoint_block endpoint_component
      p.(PCUICAst.puinst) endpoint_parameters : context;
  endpoint_named := map2 set_binder_name (forget_types p.(PCUICAst.pcontext)) endpoint_raw : context;
  endpoint_motive := it_mkLambda_or_LetIn endpoint_named
    (tSort p.(PCUICAst.psort)) (Sort.super p.(PCUICAst.psort)) endpoint_return : term;
  endpoint_result := mkApps endpoint_motive
    (app_spine endpoint_named (Sort.super p.(PCUICAst.psort)) (tSort p.(PCUICAst.psort))
      (endpoint_indices ++ [endpoint_scrutinee])) : term;
  endpoint_motives := [endpoint_motive] : list term;
  endpoint_context_at : trans_context Γ = Some endpoint_context;
  endpoint_declaration_at : PElimLookup.lookup_inductive ΣE.1 ci.(ci_ind) =
    Some (endpoint_block, endpoint_component);
  endpoint_declared : PElimLookup.declared_inductive ΣE.1 ci.(ci_ind) endpoint_block endpoint_component;
  endpoint_source_instance : PCUICAst.PCUICLookup.consistent_instance_ext
    Σ mib.(Source.ind_universes) p.(PCUICAst.puinst);
  endpoint_target_instance : PElimLookup.consistent_instance_ext
    ΣE endpoint_block.(ind_universes) p.(PCUICAst.puinst);
  endpoint_target_sort : PElimLookup.wf_sort ΣE p.(PCUICAst.psort);
  endpoint_target_allows :
    forallb (fun component => is_allowed_ind_elimination component.(ind_kelim) p.(PCUICAst.psort))
      endpoint_block.(ind_bodies) = true;
  endpoint_target_finite :
    (match endpoint_block.(ind_finite) with CoFinite => false | _ => true end) = true;
  endpoint_target_empty : endpoint_component.(ind_ctors) = [];
  endpoint_telescope_at :
    trans_context (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl p.(PCUICAst.puinst))) =
    Some (List.rev (ind_telescope endpoint_block endpoint_component p.(PCUICAst.puinst)));
  endpoint_parameters_at : All2 (fun t tE => trans t = Some tE) p.(PCUICAst.pparams) endpoint_parameters;
  endpoint_indices_at : All2 (fun t tE => trans t = Some tE) p.(PCUICAst.pindices) endpoint_indices;
  endpoint_scrutinee_at : trans scrutinee = Some endpoint_scrutinee;
  endpoint_return_at : trans p.(PCUICAst.preturn) = Some endpoint_return;
  endpoint_parameter_count : #|endpoint_parameters| = context_assumptions endpoint_block.(ind_params);
  endpoint_index_count : #|endpoint_indices| = context_assumptions endpoint_component.(ind_indices);
  endpoint_arguments_typed : ctx_inst typed endpoint_context (endpoint_parameters ++ endpoint_indices)
    (List.rev (ind_telescope endpoint_block endpoint_component p.(PCUICAst.puinst)));
  endpoint_names_related : All2 same_decl_up_to_name endpoint_raw endpoint_named;
  endpoint_predicate_context_at :
    trans_context (PCUICCases.case_predicate_context ci.(ci_ind) mib idecl p) = Some endpoint_named;
  endpoint_return_typed : typed (endpoint_named ++ endpoint_context) endpoint_return (tSort p.(PCUICAst.psort));
  endpoint_result_at : trans (PCUICCumulativitySpec.case_type
    (PCUICCases.case_predicate_context ci.(ci_ind) mib idecl p) p p.(PCUICAst.pindices) scrutinee) =
    Some endpoint_result;
  endpoint_result_typed : typed endpoint_context endpoint_result (tSort p.(PCUICAst.psort));
  endpoint_output_at : trans (PCUICAst.tCase ci p scrutinee []) = Some endpoint_output;
  endpoint_output_shape : endpoint_output = mkApps (tElim ci.(ci_ind) p.(PCUICAst.puinst) p.(PCUICAst.psort))
    (app_spine (PElimEmptySignature.eliminator_context ci.(ci_ind) endpoint_block endpoint_component
        p.(PCUICAst.puinst) p.(PCUICAst.psort)) p.(PCUICAst.psort)
      (PElimEmptySignature.result_type ci.(ci_ind) endpoint_block endpoint_component
        p.(PCUICAst.puinst) p.(PCUICAst.psort))
      (endpoint_parameters ++ endpoint_motives ++ endpoint_indices ++ [endpoint_scrutinee]));
}.



Lemma empty_positivity_case_endpoint Γ ci p scrutinee mib idecl indices ps scrutineeE :
  let predctx := PCUICCases.case_predicate_context ci.(ci_ind) mib idecl p in
  PCUICAst.PCUICLookup.declared_inductive Σ.1 ci.(ci_ind) mib idecl ->
  typing_witness (app_context Γ predctx) p.(PCUICAst.preturn) (PCUICAst.tSort ps) ->
  PCUICCumulativitySpec.case_side_conditions paired_local paired_typing
    Σ Γ ci p ps mib idecl indices predctx ->
  paired_typing Σ Γ (PCUICCumulativitySpec.case_type predctx p indices scrutinee) (PCUICAst.tSort ps) ->
  trans scrutinee = Some scrutineeE ->
  empty_case_endpoint Γ ci p scrutinee mib idecl.
Proof.
  intros predctx declared return_witness sides [source_sorted result_witness] scrutinee_at.
  destruct result_witness as [ΓE [TE [sortE [context_at [result_at [sort_at sorted_result]]]]]].
  cbn in sort_at. injection sort_at as <-.
  pose proof (PCUICTyping.declared_minductive_to_gen (wfΣ := source_formed.1) (proj1 declared)) as found.
  assert (fresh : NoDup (map fst ΣE.1.(declarations))).
  { eapply PElimGlobalMaps.NoDup_on_global_decls. exact target_formed.1.2. }
  destruct (empty_positivity_inductive_lookup _ _ _ _ _ environment_at fresh target_formed.1 found (proj2 declared))
    as [mibE [ideclE [target_at [params_at [indices_at
      [same_univs [same_sort [same_finite [same_npars [elimination same_relevance]]]]]]]]]].
  destruct (PElimLookup.lookup_inductive_declared_gen target_at) as [foundE selectedE].
  assert (declaredE : PElimLookup.declared_inductive ΣE.1 ci.(ci_ind) mibE ideclE).
  { split; [|exact selectedE]. eapply lookup_global_Some_if_In. exact foundE. }
  assert (npars : Source.context_assumptions mib.(Source.ind_params) = mib.(Source.ind_npars)).
  { symmetry. exact (PCUICGlobalEnv.declared_minductive_ind_npars (wfΣ := source_formed.1) (proj1 declared)). }
  assert (source_sides : PCUICCumulativitySpec.case_side_conditions
    (fun Σ Γ => PCUICAst.PCUICEnvTyping.All_local_env
      (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing Σ)) Γ)
    PCUICTyping.typing Σ Γ ci p ps mib idecl indices predctx).
  { eapply PCUICCumulSize.csc_conj_impl; [exact sides|auto| |auto].
    intros Δ local. eapply PCUICAst.PCUICEnvTyping.All_local_env_impl; [exact local|].
    intros Δ' j check. eapply PCUICAst.PCUICEnvTyping.lift_typing_impl; [exact check|].
    intros t T pair. exact pair.1. }
  destruct (source_case_counts _ _ _ _ _ _ _ _ npars source_sides)
    as [param_count [index_count name_count]].
  destruct sides as [eq_npars wf_pred valid pred_local cache allowed relevance argument_typing
    finite_record no_eta indices_eq sort_eq].
  subst indices ps.
  pose (ind := ci.(ci_ind)).
  pose (u := p.(PCUICAst.puinst)).
  pose (s := p.(PCUICAst.psort)).
  assert (u_valid : PElimLookup.consistent_instance_ext ΣE mibE.(ind_universes) u).
  { rw same_univs. eapply translation_consistent_instance; eassumption. }
  assert (s_valid : PElimLookup.wf_sort ΣE s).
  { eapply translation_wf_sort; [exact environment_at|].
    eapply PCUICWfUniverses.typing_wf_sort; [exact source_formed.1|exact source_sorted]. }
  assert (abstract_instance_at : subst_instance_instance u (abstract_instance mib.(Source.ind_universes)) = u).
  { exact (PCUICUnivSubstitutionConv.subst_instance_id_mdecl Σ u mib valid). }
  assert (telescope_at : trans_context (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl u)) =
    Some (List.rev (ind_telescope mibE ideclE u))).
  { unfold translate_context, PCUICCumulativitySpec.ind_telescope, ind_telescope.
    apply translate_context_rev. apply translate_context_universes; [intro term; apply translate_reject_term_universes|].
    apply (DeclarationLemmas.translate_context_declarations _ _ _ _).2. apply All2_app.
    - eapply (DeclarationLemmas.translate_context_declarations _ _ _ _).1. exact indices_at.
    - eapply (DeclarationLemmas.translate_context_declarations _ _ _ _).1. exact params_at. }
  destruct (empty_positivity_translate_case_arguments Σ ΣE target_formed.1 Γ ΓE
    mib idecl mibE ideclE u _ _ context_at telescope_at argument_typing)
    as [paramsE [indicesE [params_related [indices_related arguments_typed]]]].
  assert (params_count : #|paramsE| = context_assumptions mibE.(ind_params)).
  { destruct (translated_context_counts _ _ _ 0 params_at) as [_ count].
    now rw -(All2_length params_related) param_count count. }
  assert (indices_count : #|indicesE| = context_assumptions ideclE.(ind_indices)).
  { destruct (translated_context_counts _ _ _ _ indices_at) as [_ count].
    now rw -(All2_length indices_related) index_count count. }
  destruct (empty_positivity_focused_motive_data ΣE Γ ΓE ind mib mibE idecl ideclE p paramsE s
    target_formed.1 context_at params_at indices_at (eq_sym same_sort) (eq_sym same_relevance)
    abstract_instance_at wf_pred params_related return_witness)
    as [names_related [bodyE [body_at body_typed]]].
  destruct (empty_case_from_source_success ΣE target_formed.1 Σ Γ ci p s mib idecl
    p.(PCUICAst.pindices) mibE ideclE paramsE indicesE bodyE scrutineeE target_at params_at
    indices_at same_finite elimination npars source_sides params_related indices_related)
    as [output output_at].
  destruct (translate_reject_case_result ΣE target_formed.1 ind mib mibE idecl ideclE p
    paramsE indicesE bodyE scrutinee scrutineeE output
    params_at indices_at (eq_sym same_sort) (eq_sym same_relevance) abstract_instance_at target_at
    params_related indices_related body_at scrutinee_at output_at)
    as [expected_result output_shape].
  pose proof (translate_reject_case_predicate_context ΣE target_formed.1 ind mib mibE idecl ideclE p
    paramsE params_at indices_at (eq_sym same_sort) (eq_sym same_relevance)
    abstract_instance_at params_related) as predicate_at.
  pose proof (eq_trans (eq_sym result_at) expected_result) as exact_result.
  injection exact_result as exact_result. subst TE.
  assert (allowedE : forallb (fun component =>
    is_allowed_ind_elimination component.(ind_kelim) s) mibE.(ind_bodies) = true)
    by now apply elimination.
  assert (finiteE : (match mibE.(ind_finite) with CoFinite => false | _ => true end) = true).
  { rw same_finite. destruct mib.(Source.ind_finite); [reflexivity|discriminate|reflexivity]. }
  assert (emptyE : ideclE.(ind_ctors) = []).
  { pose proof (target_declared_block_empty _ target_formed.1 _ _ (proj1 declaredE)) as empty.
    apply forallb_forall with (x := ideclE) in empty; [|exact (nth_error_In _ _ selectedE)].
    unfold empty_component in empty. now destruct ideclE.(ind_ctors). }
  refine {| endpoint_context := ΓE; endpoint_block := mibE; endpoint_component := ideclE;
    endpoint_parameters := paramsE; endpoint_indices := indicesE; endpoint_return := bodyE;
    endpoint_scrutinee := scrutineeE; endpoint_output := output;
    endpoint_context_at := context_at; endpoint_declaration_at := target_at; endpoint_declared := declaredE;
    endpoint_source_instance := valid; endpoint_target_instance := u_valid; endpoint_target_sort := s_valid;
    endpoint_target_allows := allowedE; endpoint_target_finite := finiteE; endpoint_target_empty := emptyE;
    endpoint_telescope_at := telescope_at; endpoint_parameters_at := params_related; endpoint_indices_at := indices_related;
    endpoint_scrutinee_at := scrutinee_at; endpoint_return_at := body_at;
    endpoint_parameter_count := params_count; endpoint_index_count := indices_count;
    endpoint_arguments_typed := arguments_typed; endpoint_names_related := names_related;
    endpoint_predicate_context_at := predicate_at; endpoint_return_typed := body_typed;
    endpoint_result_at := expected_result; endpoint_result_typed := sorted_result;
    endpoint_output_shape := output_shape |}.
  cbn [translate_term].
  rw (All2_map_option_out _ _ _ params_related) (All2_map_option_out _ _ _ indices_related)
    body_at scrutinee_at.
  exact output_at.
Qed.
End EmptyCaseEndpoint.

Arguments endpoint_context {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_block {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_component {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_parameters {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_indices {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_return {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_scrutinee {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_output {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_raw {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_named {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_motive {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_result {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_motives {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_context_at {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_declaration_at {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_declared {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_source_instance {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_target_instance {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_target_sort {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_target_allows {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_target_finite {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_target_empty {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_telescope_at {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_parameters_at {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_indices_at {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_scrutinee_at {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_return_at {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_parameter_count {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_index_count {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_arguments_typed {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_names_related {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_predicate_context_at {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_return_typed {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_result_at {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_result_typed {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_output_at {_ _ _ _ _ _ _ _ _} _.
Arguments endpoint_output_shape {_ _ _ _ _ _ _ _ _} _.


Section EmptyCaseTyping.
Context {cf : checker_flags}.
Local Existing Instance empty_positivity_criterion.
Local Existing Instance AlwaysRejectGuard.always_reject_guard.
Local Existing Instance AlwaysRejectGuard.always_reject_guard_correct.
Context (Σ : Source.global_env_ext) (ΣE : global_env_ext).
Context (source_formed : PCUICTyping.wf_ext Σ).
Context (target_formed : PElimTyping.wf_ext pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses ΣE).
Context (environment_at : environment_translation Σ = Some ΣE).

Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation trans_context := (translate_context translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses ΣE).
Local Abbreviation typing_witness := (translated_typing empty_positivity_induction_hypotheses translate_case reject_recursive_block reject_recursive_block ΣE).

Lemma empty_positivity_empty_case_typing : empty_positivity_case_typing Σ ΣE.
Proof.
  intros Γ ci p scrutinee branches indices ps mib idecl predctx motive
    declared return_witness scrutinee_witness sides branch_checks [source_sorted result_witness].
  destruct result_witness as [ΓE [TE [sortE [context_at [result_at [sort_at sorted_result]]]]]].
  cbn in sort_at. injection sort_at as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ _ _ _ context_at scrutinee_witness)
    as [scrutineeE [family [scrutinee_at [family_at scrutinee_typed]]]].
  pose proof (PCUICTyping.declared_minductive_to_gen (wfΣ := source_formed.1) (proj1 declared)) as found.
  assert (fresh : NoDup (map fst ΣE.1.(declarations))).
  { eapply PElimGlobalMaps.NoDup_on_global_decls. exact target_formed.1.2. }
  destruct (empty_positivity_inductive_lookup _ _ _ _ _ environment_at fresh target_formed.1 found (proj2 declared))
    as [mibE [ideclE [target_at [params_at [indices_at
      [same_univs [same_sort [same_finite [same_npars [elimination same_relevance]]]]]]]]]].
  destruct (PElimLookup.lookup_inductive_declared_gen target_at) as [foundE selectedE].
  assert (declaredE : PElimLookup.declared_inductive ΣE.1 ci.(ci_ind) mibE ideclE).
  { split; [|exact selectedE]. eapply lookup_global_Some_if_In. exact foundE. }
  assert (npars : Source.context_assumptions mib.(Source.ind_params) = mib.(Source.ind_npars)).
  { symmetry. exact (PCUICGlobalEnv.declared_minductive_ind_npars (wfΣ := source_formed.1) (proj1 declared)). }
  assert (source_sides : PCUICCumulativitySpec.case_side_conditions
    (fun Σ Γ => PCUICAst.PCUICEnvTyping.All_local_env
      (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing Σ)) Γ)
    PCUICTyping.typing Σ Γ ci p ps mib idecl indices predctx).
  { eapply PCUICCumulSize.csc_conj_impl; [exact sides|auto| |auto].
    intros Δ local. eapply PCUICAst.PCUICEnvTyping.All_local_env_impl; [exact local|].
    intros Δ' j check. eapply PCUICAst.PCUICEnvTyping.lift_typing_impl; [exact check|].
    intros t T pair. exact pair.1. }
  destruct (source_case_counts _ _ _ _ _ _ _ _ npars source_sides)
    as [param_count [index_count name_count]].
  destruct sides as [eq_npars wf_pred valid pred_local cache allowed relevance argument_typing
    finite_record no_eta indices_eq sort_eq].
  subst indices ps.
  pose (ind := ci.(ci_ind)).
  pose (u := p.(PCUICAst.puinst)).
  pose (s := p.(PCUICAst.psort)).
  assert (u_valid : PElimLookup.consistent_instance_ext ΣE mibE.(ind_universes) u).
  { rw same_univs. eapply translation_consistent_instance; eassumption. }
  assert (s_valid : PElimLookup.wf_sort ΣE s).
  { eapply translation_wf_sort; [exact environment_at|].
    eapply PCUICWfUniverses.typing_wf_sort; [exact source_formed.1|exact source_sorted]. }
  assert (abstract_instance_at : subst_instance_instance u (abstract_instance mib.(Source.ind_universes)) = u).
  { exact (PCUICUnivSubstitutionConv.subst_instance_id_mdecl Σ u mib valid). }
  assert (telescope_at : trans_context (List.rev (PCUICCumulativitySpec.ind_telescope mib idecl u)) =
    Some (List.rev (ind_telescope mibE ideclE u))).
  { unfold translate_context, PCUICCumulativitySpec.ind_telescope, ind_telescope.
    apply translate_context_rev. apply translate_context_universes; [intro term; apply translate_reject_term_universes|].
    apply (DeclarationLemmas.translate_context_declarations _ _ _ _).2. apply All2_app.
    - eapply (DeclarationLemmas.translate_context_declarations _ _ _ _).1. exact indices_at.
    - eapply (DeclarationLemmas.translate_context_declarations _ _ _ _).1. exact params_at. }
  destruct (empty_positivity_translate_case_arguments Σ ΣE target_formed.1 Γ ΓE
    mib idecl mibE ideclE u _ _ context_at telescope_at argument_typing)
    as [paramsE [indicesE [params_related [indices_related arguments_typed]]]].
  assert (params_count : #|paramsE| = context_assumptions mibE.(ind_params)).
  { destruct (translated_context_counts _ _ _ 0 params_at) as [_ count].
    now rw -(All2_length params_related) param_count count. }
  assert (indices_count : #|indicesE| = context_assumptions ideclE.(ind_indices)).
  { destruct (translated_context_counts _ _ _ _ indices_at) as [_ count].
    now rw -(All2_length indices_related) index_count count. }
  assert (family_eq : family = tInd ind u (paramsE ++ indicesE)).
  { cbn [translate_term] in family_at.
    pose proof (All2_app _ _ _ _ _ _ _ params_related indices_related) as args_related.
    rw (All2_map_option_out trans _ _ args_related) in family_at.
    now injection family_at. }
  subst family.
  destruct (empty_positivity_focused_motive_data ΣE Γ ΓE ind mib mibE idecl ideclE p paramsE s
    target_formed.1 context_at params_at indices_at (eq_sym same_sort) (eq_sym same_relevance)
    abstract_instance_at wf_pred params_related return_witness)
    as [names_related [bodyE [body_at body_typed]]].
  destruct (empty_case_from_source_success ΣE target_formed.1 Σ Γ ci p s mib idecl
    p.(PCUICAst.pindices) mibE ideclE paramsE indicesE bodyE scrutineeE target_at params_at
    indices_at same_finite elimination npars source_sides params_related indices_related)
    as [output output_at].
  destruct (translate_reject_case_result ΣE target_formed.1 ind mib mibE idecl ideclE p
    paramsE indicesE bodyE scrutinee scrutineeE output
    params_at indices_at (eq_sym same_sort) (eq_sym same_relevance) abstract_instance_at target_at
    params_related indices_related body_at scrutinee_at output_at)
    as [expected_result output_shape].
  pose proof (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := source_formed.1) declared).2
    as formed_component.
  pose proof (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := source_formed.1) declared).1
    as formed_block.
  pose proof (admitted_source_component_empty _ _ _
    (formed_source_block_admitted _ _ _ _ formed_block) (proj2 declared)) as empty_ctors.
  assert (empty_branches : branches = []).
  { destruct branch_checks as [_ branches_typed]. rewrite empty_ctors in branches_typed.
    now inversion branches_typed. }
  subst branches.
  exists ΓE, output, TE. split; [exact context_at|]. split.
  { cbn [translate_term].
    rw (All2_map_option_out _ _ _ params_related) (All2_map_option_out _ _ _ indices_related)
      body_at scrutinee_at.
    exact output_at. }
  split; [exact result_at|].
  pose (raw := motive_arguments ind mibE ideclE u paramsE).
  pose (named := map2 set_binder_name (forget_types p.(PCUICAst.pcontext)) raw).
  pose (focused := it_mkLambda_or_LetIn named (tSort s) (Sort.super s) bodyE).
  pose (args := indicesE ++ [scrutineeE]).
  pose (result := mkApps focused (app_spine named (Sort.super s) (tSort s) args)).
  pose (motives := [focused]).
  change (trans (PCUICCumulativitySpec.case_type predctx p p.(PCUICAst.pindices) scrutinee)
    = Some result) in expected_result.
  rw result_at in expected_result. injection expected_result as result_eq. subst TE.
  change (output = mkApps (tElim ind u s) (app_spine
    (PElimEmptySignature.eliminator_context ind mibE ideclE u s) s
    (PElimEmptySignature.result_type ind mibE ideclE u s) (paramsE ++ motives ++ args))) in output_shape.
  rw output_shape.
  pose proof (PElimTypingProperties.typing_wf_local _ _ _ _ _ sorted_result) as local.
  destruct (focused_motive_arguments_typed ΣE ΓE ind mibE ideclE u paramsE indicesE scrutineeE)
    as [values [values_at [params_typed args_typed]]].
  - now rw context_assumptions_subst_instance.
  - now rw context_assumptions_subst_instance.
  - exact arguments_typed.
  - exact scrutinee_typed.
  - assert (component_sorts : forall i component, nth_error mibE.(ind_bodies) i = Some component ->
      All (fun d : context_decl => wf_sort ΣE d.(decl_sort))
        (PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mibE component u)).
    { intros i component selected. exact (reverse_inductive_argument_sorts Σ ΣE source_formed
        environment_at fresh target_formed.1 ind.(inductive_mind) mib mibE i component u (proj1 declared) (proj1 declaredE)
        selected valid).2. }
    assert (parameter_sorts : All (fun d : context_decl => wf_sort ΣE d.(decl_sort))
      (subst_instance u mibE.(ind_params))).
    { exact (reverse_inductive_argument_sorts Σ ΣE source_formed environment_at fresh target_formed.1
        ind.(inductive_mind) mib mibE ind.(inductive_ind) ideclE u (proj1 declared) (proj1 declaredE)
        selectedE valid).1. }
    assert (component_contexts : forall i component, nth_error mibE.(ind_bodies) i = Some component ->
      let Δ := motive_arguments (mkInd ind.(inductive_mind) i) mibE component u paramsE in
      All_local_env (lift_typing1 typed) (ΓE ,,, Δ) × All (fun d : context_decl => wf_sort ΣE d.(decl_sort)) Δ).
    { intros i component selected.
      eapply empty_positivity_motive_arguments_formed; [apply (empty_signature_substitution ΣE target_formed.1).1|exact params_typed| |].
      - eapply empty_argument_context_formed; [exact target_formed.1|exact local| |exact u_valid
          |exact parameter_sorts|].
        + now split; [exact (proj1 declaredE)|].
        + exact (component_sorts _ _ selected).
      - exact (component_sorts _ _ selected). }
    assert (focused_formed : All_local_env (lift_typing1 typed) (ΓE ,,, raw) ×
      All (fun d : context_decl => wf_sort ΣE d.(decl_sort)) raw).
    { specialize (component_contexts ind.(inductive_ind) ideclE selectedE).
      replace (mkInd ind.(inductive_mind) ind.(inductive_ind)) with ind in component_contexts
        by (now destruct ind).
      exact component_contexts. }
    assert (subst_let_sorted : forall Γ' na sd value A T q,
      typed (Γ' ,, vdef na sd value A) T (tSort q) ->
      typed Γ' (subst [value] 0 T) (tSort q)).
    { intros Γ' na sd value A T q sorted.
      exact (typing_subst0_definition _ _ (empty_signature_substitution ΣE target_formed.1).1
        Γ' na sd A value T (tSort q) sorted). }
    pose proof (focused_motive_at_declared_product ΣE ΓE subst_let_sorted raw named bodyE s
      names_related focused_formed.1 focused_formed.2 s_valid body_typed) as focused_typed.
    assert (permitted : is_allowed_ind_elimination ideclE.(ind_kelim) s).
    { pose proof (elimination s allowed) as permits.
      exact (proj1 (forallb_forall _ _) permits ideclE (nth_error_In _ _ selectedE)). }
    assert (completed : ideclE.(ind_kelim) <> None).
    { intro absent. now rw absent in permitted. }
    pose proof (empty_positivity_declared_singleton _ target_formed.1 _ _ _ declaredE completed)
      as singleton.
    assert (focus_zero : ind.(inductive_ind) = 0).
    { rewrite singleton in selectedE.
      assert (small : ind.(inductive_ind) < #|[ideclE]|).
      { apply nth_error_Some. now rewrite selectedE. }
      cbn in small. lia. }
    assert (supplied_motives : All2i (fun i component supplied =>
      typed ΓE supplied (it_mkProd_or_LetIn
        (motive_arguments (mkInd ind.(inductive_mind) i) mibE component u paramsE)
        (Sort.super s) (tSort s))) 0 mibE.(ind_bodies) motives).
    { unfold motives. rewrite singleton. constructor; [|constructor].
      replace (mkInd ind.(inductive_mind) 0) with ind by (destruct ind; cbn in *; congruence).
      exact focused_typed. }
    assert (selected_motive : nth_error motives ind.(inductive_ind) = Some focused)
      by now rewrite focus_zero.
    destruct (empty_eliminator_signature_sorted ΣE target_formed.1 ΓE ind mibE ideclE u s
      local declaredE u_valid s_valid parameter_sorts component_sorts) as [signature_sorts signature_typed].
    assert (head_typed : typed ΓE (tElim ind u s) (PElimEmptySignature.eliminator_type ind mibE ideclE u s)).
    { eapply empty_eliminator_head_typed; try eassumption.
      - now apply elimination.
      - rw same_finite. destruct mib.(Source.ind_finite); [reflexivity|discriminate|reflexivity].
      - exact (empty_positivity_declared_components_empty ΣE.1 target_formed.1 _ _ (proj1 declaredE)). }
    eapply empty_eliminator_application_typed with (σ := values) (motive := focused);
      try eassumption.
    + intros Γ' na sd A B q a B_sorted a_typed.
      exact (typing_subst0_assumption _ _ (empty_signature_substitution ΣE target_formed.1).1
        Γ' na sd A a B (tSort q) B_sorted a_typed).
    + exact focused_formed.2.
    + now apply empty_motive_product_sorted.
Qed.
End EmptyCaseTyping.

From MetaRocq.PElim Require Import PElimSpineComparison PElimContextConversion PElimSubstitution.

Section EmptySignatureComparison.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed := (typing empty_positivity_induction_hypotheses Σ).
Local Abbreviation compared := (convSpec0 empty_positivity_induction_hypotheses (typing empty_positivity_induction_hypotheses) Σ).
Local Abbreviation conv Γ := (compared Γ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation related := (telescope_comparison empty_positivity_induction_hypotheses Σ).
Local Abbreviation sorts := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).

Context (insert : forall Γ t T, typed Γ t T -> typing_insert_pred empty_positivity_induction_hypotheses (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred empty_positivity_induction_hypotheses (Σ := Σ) Γ t u T).

Local Lemma related_telescope_forms_left Γ Δ Δ' :
  local Γ -> related Γ Δ Δ' -> local (Γ ,,, Δ).
Proof.
  intros base telescopes. induction telescopes; [exact base|now constructor|now constructor].
Qed.

Local Lemma related_telescope_left_sorts Γ Δ Δ' :
  related Γ Δ Δ' -> sorts Δ.
Proof. induction 1; constructor; assumption. Qed.

Local Lemma related_telescope_append Γ Δ Δ' Ξ Ξ' :
  related Γ Δ Δ' ->
  related (Γ ,,, Δ) Ξ Ξ' -> related Γ (Ξ ++ Δ) (Ξ' ++ Δ').
Proof.
  intros preceding following. induction following; [exact preceding| |].
  all: cbn [app]; constructor; try assumption.
  all: unfold app_context in *; now rw -app_assoc.
Qed.

Local Lemma empty_motive_context_comparison Γ ind mib u u' s s' :
  let params := subst_instance u mib.(ind_params) in
  local (Γ ,,, params) -> wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  (forall i component, nth_error mib.(ind_bodies) i = Some component ->
    let which := mkInd ind.(inductive_mind) i in
    related (Γ ,,, params) (PElimEmptySignature.argument_context which mib component u)
      (PElimEmptySignature.argument_context which mib component u')) ->
  related (Γ ,,, params) (PElimEmptySignature.motive_context ind mib u s)
    (PElimEmptySignature.motive_context ind mib u' s').
Proof.
  intros params base s_ok s'_ok s_eq components.
  set (Γp := Γ ,,, params) in *.
  pose (decl_for width output i (component : one_inductive_body) :=
    let args := lift_context i 0
      (PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mib component width) in
    vass (mkBindAnn (nNamed "P") Relevant) (it_sort_of_prod args (Sort.super output))
      (it_mkProd_or_LetIn args (Sort.super output) (tSort output))).
  change (related Γp
    (List.rev (mapi_rec (decl_for u s) mib.(ind_bodies) 0))
    (List.rev (mapi_rec (decl_for u' s') mib.(ind_bodies) 0))).
  assert (super_ok := wf_sort_super (Σ := Σ) s s_ok).
  assert (super'_ok := wf_sort_super (Σ := Σ) s' s'_ok).
  assert (super_eq := compare_sort_super Σ s s' s_eq).
  enough (walk : forall remaining depth previous previous',
    #|previous| = depth -> related Γp previous previous' ->
    (forall i component, nth_error remaining i = Some component ->
      nth_error mib.(ind_bodies) (depth + i) = Some component) ->
    related Γp (List.rev (mapi_rec (decl_for u s) remaining depth) ++ previous)
      (List.rev (mapi_rec (decl_for u' s') remaining depth) ++ previous')).
  { pose proof (walk mib.(ind_bodies) 0 [] [] eq_refl
      (telescope_comparison_nil _ _ Γp) (fun _ _ h => h)) as result.
    now rw !app_nil_r in result. }
  induction remaining as [|component remaining ih].
  - intros. cbn. assumption.
  - intros depth previous previous' previous_len prefix aligned.
    assert (member : nth_error mib.(ind_bodies) depth = Some component).
    { replace depth with (depth + 0) by lia. exact (aligned 0 component eq_refl). }
    pose proof (components _ _ member) as raw.
    cbn in raw.
    pose proof (related_telescope_forms_left _ _ _ base prefix) as previous_local.
    pose proof (telescope_comparison_weaken _ _ insert compare_insert Γp _ _ previous
      raw previous_local) as arg_cmp.
    rw previous_len in arg_cmp.
    set (arguments := lift_context depth 0
      (PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) depth) mib component u)) in *.
    set (arguments' := lift_context depth 0
      (PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) depth) mib component u')) in *.
    assert (arg_cmp' : related (Γp ,,, previous) arguments arguments') by exact arg_cmp.
    pose proof (related_telescope_forms_left _ _ _ previous_local arg_cmp') as arg_local.
    destruct (telescope_comparison_product_sorts _ _ _ _ _ _ _ arg_cmp'
      super_ok super'_ok super_eq) as [motive_sort [motive_sort' motives_sort_eq]].
    assert (sort_body : conv (Γp ,,, previous ,,, arguments) (tSort s) (tSort s') (tSort (Sort.super s))).
    { eapply comparison_at_comparable_sort; [exact super'_ok|exact super_ok|now symmetry|].
      now apply conv_Sort. }
    pose proof (cumul_telescope_products _ _ _ _ _ _ _ _ _ arg_cmp'
      super_ok super'_ok super_eq sort_body) as product_comparison.
    pose proof (related_telescope_left_sorts _ _ _ arg_cmp') as arg_sorts.
    assert (product : typed (Γp ,,, previous)
      (it_mkProd_or_LetIn arguments (Sort.super s) (tSort s))
      (tSort (it_sort_of_prod arguments (Sort.super s)))).
    { eapply type_annotated_prod; [exact arg_sorts|exact super_ok|now apply type_Sort]. }
    assert (extended : related Γp (decl_for u s depth component :: previous)
      (decl_for u' s' depth component :: previous')).
    { unfold decl_for. fold arguments arguments'. apply telescope_comparison_ass; try assumption; try reflexivity.
      split; [exact tt|]. eexists. split; [exact product|].
      constructor. split; [reflexivity|]. cbn. apply motive_product_relevant. }
    cbn [mapi_rec List.rev].
    rw -!app_assoc.
    apply (ih (S depth) (decl_for u s depth component :: previous)
      (decl_for u' s' depth component :: previous')); [cbn; lia|exact extended|].
    intros i selected found. replace (S depth + i) with (depth + S i) by lia.
    exact (aligned (S i) selected found).
Qed.

(** The declared parameters, component motive products and focused
    arguments form the generated eliminator telescope on both sides. *)
Lemma empty_signature_context_comparison Γ ind mib idecl u u' s s' :
  local Γ -> nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  related Γ (subst_instance u mib.(ind_params)) (subst_instance u' mib.(ind_params)) ->
  (forall i component, nth_error mib.(ind_bodies) i = Some component ->
    let which := mkInd ind.(inductive_mind) i in
    related (Γ ,,, subst_instance u mib.(ind_params))
      (PElimEmptySignature.argument_context which mib component u)
      (PElimEmptySignature.argument_context which mib component u')) ->
  related Γ (PElimEmptySignature.eliminator_context ind mib idecl u s)
    (PElimEmptySignature.eliminator_context ind mib idecl u' s').
Proof.
  intros outer focus sort_ok sort'_ok sorts_eq params args.
  pose proof (related_telescope_forms_left _ _ _ outer params) as param_local.
  pose proof (empty_motive_context_comparison Γ ind mib u u' s s'
    param_local sort_ok sort'_ok sorts_eq args) as motives.
  pose proof (related_telescope_forms_left _ _ _ param_local motives) as motive_local.
  assert (focused_args : related (Γ ,,, subst_instance u mib.(ind_params))
    (PElimEmptySignature.argument_context ind mib idecl u)
    (PElimEmptySignature.argument_context ind mib idecl u')).
  { destruct ind. now apply args. }
  pose proof (telescope_comparison_weaken _ _ insert compare_insert
    (Γ ,,, subst_instance u mib.(ind_params)) _ _
    (PElimEmptySignature.motive_context ind mib u s) focused_args motive_local) as focused.
  pose proof (telescope_comparison_length _ _ _ _ _ motives) as same_size.
  unfold PElimEmptySignature.eliminator_context.
  apply related_telescope_append.
  - exact (related_telescope_append _ _ _ _ _ params motives).
  - unfold app_context in *. rw -app_assoc. now rw -same_size.
Qed.

Context (substitute : forall Γ t T, typed Γ t T -> typing_subst_pred empty_positivity_induction_hypotheses Σ Γ t T).
Context (compare_substitute : forall Γ t u T, compared Γ t u T ->
  comparison_subst_pred empty_positivity_induction_hypotheses Σ Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

Local Lemma related_telescope_same_vars Γ Δ Δ' :
  related Γ Δ Δ' -> to_extended_list Δ = to_extended_list Δ'.
Proof.
  unfold to_extended_list. intros telescopes. generalize 0 as depth.
  induction telescopes; intro depth; [reflexivity|..].
  all: rw !to_extended_list_k_cons; cbn [decl_body]; now rw IHtelescopes.
Qed.

Local Lemma ctx_inst_reflexive_comparisons Γ args tel :
  ctx_inst typed Γ args tel -> conv_ctx_inst (fun Γ => conv Γ) Γ args args tel.
Proof. induction 1; constructor; now try apply conv_Refl. Qed.

Local Lemma ctx_inst_transport_same_args Γ Γ' args tel :
  (forall t T, typed Γ t T -> typed Γ' t T) ->
  ctx_inst typed Γ args tel -> ctx_inst typed Γ' args tel.
Proof. intros lift_judgment walk; induction walk; constructor; auto. Qed.

(** The result applies the same motive variable to the bound assumption
    variables. Its stored annotations still depend on each signature. *)
Lemma empty_signature_result_comparison Γ ind mib idecl u u' s s' :
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  related (Γ ,,, subst_instance u mib.(ind_params))
    (PElimEmptySignature.argument_context ind mib idecl u)
    (PElimEmptySignature.argument_context ind mib idecl u') ->
  let left := PElimEmptySignature.eliminator_context ind mib idecl u s in
  let right := PElimEmptySignature.eliminator_context ind mib idecl u' s' in
  related Γ left right -> local (Γ ,,, left) -> local (Γ ,,, right) -> sorts right ->
  conv (Γ ,,, left) (PElimEmptySignature.result_type ind mib idecl u s)
    (PElimEmptySignature.result_type ind mib idecl u' s') (tSort s).
Proof.
  intros which s_ok s'_ok s_eq raw_args left right related_signatures formed formed' right_sorts.
  pose (Δ := PElimEmptySignature.argument_context ind mib idecl u).
  pose (Δ' := PElimEmptySignature.argument_context ind mib idecl u').
  pose (params := subst_instance u mib.(ind_params)).
  pose (params' := subst_instance u' mib.(ind_params)).
  pose (motives := PElimEmptySignature.motive_context ind mib u s).
  pose (motives' := PElimEmptySignature.motive_context ind mib u' s').
  pose (actual := lift_context #|motives| 0 Δ).
  pose (actual' := lift_context #|motives'| 0 Δ').
  pose (scope := Γ ,,, left).
  pose (scope' := Γ ,,, right).
  pose (depth := #|Δ| + #|mib.(ind_bodies)|).
  pose (motive_at := #|Δ| + (#|mib.(ind_bodies)| - S ind.(inductive_ind))).
  pose (copy := lift_context depth 0 Δ).
  pose (copy' := lift_context depth 0 Δ').
  assert (actuals : scope = actual ++ motives ++ params ++ Γ).
  { unfold scope, left, PElimEmptySignature.eliminator_context, app_context. now rw -!app_assoc. }
  assert (actuals' : scope' = actual' ++ motives' ++ params' ++ Γ).
  { unfold scope', right, PElimEmptySignature.eliminator_context, app_context. now rw -!app_assoc. }
  assert (lengths : #|Δ| = #|Δ'|).
  { exact (telescope_comparison_length _ _ _ _ _ raw_args). }
  assert (variables : to_extended_list Δ = to_extended_list Δ').
  { exact (related_telescope_same_vars _ _ _ raw_args). }
  assert (motives_len : #|motives| = #|mib.(ind_bodies)|) by apply motive_context_length.
  assert (motives'_len : #|motives'| = #|mib.(ind_bodies)|) by apply motive_context_length.
  assert (local_left : local scope) by exact formed.
  assert (local_right : local scope') by exact formed'.
  pose proof (related_telescope_left_sorts _ _ _ related_signatures) as left_sorts.
  unfold left, right, PElimEmptySignature.eliminator_context in left_sorts, right_sorts.
  change (sorts (actual ++ motives ++ params)) in left_sorts.
  change (sorts (actual' ++ motives' ++ params')) in right_sorts.
  assert (args_sorts := (All_app left_sorts).1).
  assert (args'_sorts := (All_app right_sorts).1).
  assert (copy_arguments : ctx_inst typed scope (to_extended_list Δ) (List.rev copy)).
  { pose proof (ctx_inst_self empty_positivity_induction_hypotheses Σ insert compare_insert substitute no_constructor
      (motives ++ params ++ Γ) actual args_sorts ltac:(now rw -actuals)) as walk.
    rw -actuals in walk.
    unfold actual in walk. rw to_extended_list_lift_context lift_context_length
      lift_context_same_cut motives_len in walk.
    exact walk. }
  assert (copy_arguments' : ctx_inst typed scope' (to_extended_list Δ) (List.rev copy')).
  { pose proof (ctx_inst_self empty_positivity_induction_hypotheses Σ insert compare_insert substitute no_constructor
      (motives' ++ params' ++ Γ) actual' args'_sorts ltac:(now rw -actuals')) as walk.
    rw -actuals' in walk.
    unfold actual' in walk. rw to_extended_list_lift_context -variables lift_context_length
      lift_context_same_cut motives'_len -lengths in walk.
    exact walk. }
  assert (copies : related scope copy copy').
  { assert (inserted : local ((actual ++ motives) ++ (params ++ Γ))).
    { now rw -app_assoc -actuals. }
    pose proof (telescope_comparison_weaken empty_positivity_induction_hypotheses Σ insert compare_insert (params ++ Γ)
      Δ Δ' (actual ++ motives) raw_args inserted) as lifted.
    rw -app_assoc -actuals length_app in lifted.
    unfold actual in lifted. rw lift_context_length motives_len in lifted.
    exact lifted. }
  assert (copy_formed : local (scope ,,, copy)).
  { exact (related_telescope_forms_left _ _ _ local_left copies). }
  assert (copy_formed_right : local (scope' ,,, copy')).
  { pose proof (wf_local_insert_context empty_positivity_induction_hypotheses Σ insert (motives' ++ params' ++ Γ)
      actual' actual' ltac:(now rw -actuals') ltac:(now rw -actuals')) as formed_copy.
    rw -actuals' in formed_copy.
    unfold actual' at 1 2 in formed_copy.
    rw lift_context_length lift_context_same_cut motives'_len -lengths in formed_copy.
    exact formed_copy. }
  pose proof (telescope_comparison_transport_right_to_left empty_positivity_induction_hypotheses Σ insert compare_insert no_constructor
    Γ left right related_signatures formed formed') as transport.
  assert (copy_args_right_at_left : ctx_inst typed scope (to_extended_list Δ) (List.rev copy')).
  { apply (ctx_inst_transport_same_args scope' scope _ _); [|exact copy_arguments'].
    intros t T checked. exact (transport.2.1 [] _ _ checked). }
  assert (right_sorted_at_left : typed (scope ,,, copy') (tSort s') (tSort (Sort.super s'))).
  { exact (transport.2.1 copy' _ _ (type_Sort _ _ _ _ copy_formed_right s'_ok)). }
  assert (head : typed scope (tRel motive_at)
    (it_mkProd_or_LetIn copy (Sort.super s) (tSort s))).
  { pose (decl := vass (mkBindAnn (nNamed "P") Relevant)
      (it_sort_of_prod (lift_context ind.(inductive_ind) 0 Δ) (Sort.super s))
      (it_mkProd_or_LetIn (lift_context ind.(inductive_ind) 0 Δ) (Sort.super s) (tSort s))).
    assert (after_actual : #|actual| <= motive_at).
    { unfold actual, motive_at. rw lift_context_length. lia. }
    assert (found : nth_error scope motive_at = Some decl).
    { rw actuals (nth_error_app2 _ _ after_actual).
      unfold motive_at, actual. rw lift_context_length.
      replace (#|Δ| + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) - #|Δ|)
        with (#|mib.(ind_bodies)| - S ind.(inductive_ind)) by lia.
      apply nth_error_app_left. exact (motive_context_nth _ _ _ _ _ which). }
    pose proof (type_Rel _ _ _ _ _ local_left found) as selected.
    unfold decl in selected. cbn [vass decl_type] in selected.
    rw lift_it_mkProd_or_LetIn lift_context_same_cut in selected.
    replace (S motive_at + ind.(inductive_ind)) with depth in selected.
    - exact selected.
    - pose proof (nth_error_Some_length which). unfold motive_at, depth. lia. }
  assert (ss_ok : wf_sort Σ (Sort.super s)) by now apply wf_sort_super.
  assert (ss'_ok : wf_sort Σ (Sort.super s')) by now apply wf_sort_super.
  assert (ss_eq : compare_sort Σ Conv (Sort.super s) (Sort.super s')) by now apply compare_sort_super.
  assert (result_sorts : conv (scope ,,, copy) (tSort s) (tSort s') (tSort (Sort.super s))).
  { eapply comparison_at_comparable_sort; [exact ss'_ok|exact ss_ok|now symmetry|].
    now apply conv_Sort. }
  pose proof (type_Sort _ _ _ _ copy_formed s_ok) as left_sorted.
  destruct (cumul_app_spine_related empty_positivity_induction_hypotheses Σ insert compare_insert substitute compare_substitute no_constructor
    scope (Sort.super s) (Sort.super s') (tSort s) (tSort s') copy copy'
    (to_extended_list Δ) (to_extended_list Δ) (tRel motive_at) (tRel motive_at)
    ss_ok ss'_ok ss_eq copies left_sorted right_sorted_at_left result_sorts
    copy_arguments copy_args_right_at_left (ctx_inst_reflexive_comparisons _ _ _ copy_arguments)
    (conv_Refl _ _ _ _ _ _ head)) as [entries [_ outputs]].
  unfold PElimEmptySignature.result_type, PElimEmptySignature.apply_motive.
  fold Δ Δ'. rw -lengths -variables. exact outputs.
Qed.

(** The two generated signatures are convertible at the left signature sort. *)
Lemma empty_signature_type_comparison Γ ind mib idecl u u' s s' :
  local Γ -> nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  related Γ (subst_instance u mib.(ind_params)) (subst_instance u' mib.(ind_params)) ->
  (forall i component, nth_error mib.(ind_bodies) i = Some component ->
    let which := mkInd ind.(inductive_mind) i in
    related (Γ ,,, subst_instance u mib.(ind_params))
      (PElimEmptySignature.argument_context which mib component u)
      (PElimEmptySignature.argument_context which mib component u')) ->
  let left := PElimEmptySignature.eliminator_context ind mib idecl u s in
  let right := PElimEmptySignature.eliminator_context ind mib idecl u' s' in
  local (Γ ,,, right) -> sorts right ->
  conv Γ (PElimEmptySignature.eliminator_type ind mib idecl u s)
    (PElimEmptySignature.eliminator_type ind mib idecl u' s')
    (tSort (it_sort_of_prod left s)).
Proof.
  intros base focus sort_ok sort'_ok sorts_eq params args left right right_formed right_sorts.
  pose proof (empty_signature_context_comparison Γ ind mib idecl u u' s s'
    base focus sort_ok sort'_ok sorts_eq params args) as signatures.
  assert (focused_args : related (Γ ,,, subst_instance u mib.(ind_params))
    (PElimEmptySignature.argument_context ind mib idecl u)
    (PElimEmptySignature.argument_context ind mib idecl u')).
  { destruct ind. now apply args. }
  pose proof (related_telescope_forms_left _ _ _ base signatures) as left_formed.
  pose proof (empty_signature_result_comparison Γ ind mib idecl u u' s s' focus
    sort_ok sort'_ok sorts_eq focused_args signatures left_formed right_formed right_sorts) as result.
  unfold PElimEmptySignature.eliminator_type.
  exact (cumul_telescope_products _ _ _ _ _ _ _ _ _ signatures
    sort_ok sort'_ok sorts_eq result).
Qed.
End EmptySignatureComparison.

Section EmptyDeclarationUniverseComparison.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses).
Local Abbreviation compared := (PElimCumulativitySpec.convSpec0 empty_positivity_induction_hypotheses typed).
Local Abbreviation related := (telescope_comparison empty_positivity_induction_hypotheses Σ).
Local Abbreviation local env := (All_local_env (lift_typing1 (typed env))).
Local Abbreviation formed := (PElimTyping.wf pelim_empty_positivity_criterion empty_positivity_induction_hypotheses).
Context (globals_formed : formed Σ.1).
Context (extension : universes_decl) (u u' : Instance.t).
Context (extension_formed : PElimGlobalMaps.on_udecl Σ.1.(universes) extension).
Context (valid : consistent_instance_ext Σ extension u)
  (valid' : consistent_instance_ext Σ extension u').
Context (instances : cmp_universe_instance (compare_universe Σ Conv) u u').
Local Abbreviation original := ((Σ.1, extension) : global_env_ext).

Local Lemma current_environment : (Σ.1, Σ.2) = Σ.
Proof. now destruct Σ. Qed.

Local Lemma empty_declaration_valid_instance v :
  consistent_instance_ext Σ extension v ->
  consistent_instance_ext (Σ.1, Σ.2) extension v.
Proof. now rw current_environment. Qed.

Local Lemma empty_declaration_universe_instance v :
  consistent_instance_ext Σ extension v ->
  (forall Γ t T, typed original Γ t T ->
    typed Σ (subst_instance v Γ) (subst_instance v t) (subst_instance v T)) ×
  (forall Γ t t' T, compared original Γ t t' T ->
    compared Σ (subst_instance v Γ) (subst_instance v t) (subst_instance v t') (subst_instance v T)).
Proof.
  intro valid_v.
  pose proof (PElimUniverseTransport.typing_comparison_universe_instance empty_positivity_induction_hypotheses original
    Σ.2 v (unbox globals_formed.1) extension_formed (empty_declaration_valid_instance _ valid_v)
    (fun block ind component instance s T declared generated =>
      empty_eliminator_type_universes original (Σ.1, Σ.2)
        block ind component instance s v T globals_formed declared generated)
    (target_declared_constructor_absent _ globals_formed)) as transported.
  now rw current_environment in transported.
Qed.

Local Lemma empty_declaration_sorts_compare s :
  compare_sort Σ Conv (subst_instance_sort u s) (subst_instance_sort u' s).
Proof. now apply PCUICUnivSubstitutionConv.compare_sort_instances_agree. Qed.

Local Lemma empty_declaration_sort_instance v :
  consistent_instance_ext Σ extension v ->
  forall s, wf_sort original s -> wf_sort Σ (subst_instance_sort v s).
Proof.
  intro valid_v. rw -{1}current_environment.
  exact (PElimUniverseTransport.wf_sort_universe_instance original Σ.2 v
    (unbox globals_formed.1) (empty_declaration_valid_instance _ valid_v)).
Qed.

Local Lemma empty_declaration_sorted_instances v Γ t s :
  consistent_instance_ext Σ extension v ->
  typed original Γ t (tSort s) -> wf_sort Σ (subst_instance_sort v s).
Proof.
  intros valid_v sorted. apply (empty_declaration_sort_instance _ valid_v).
  eapply (PElimUniverseCongruence.typing_result_sort_wf empty_positivity_induction_hypotheses original).
  - intros. eapply empty_positivity_constant_instance_sort; eassumption.
  - intros. eapply empty_positivity_inductive_instance_sort; eassumption.
  - exact (target_declared_constructor_absent _ globals_formed).
  - exact sorted.
Qed.

Local Lemma empty_declaration_term_comparison Γ t T :
  typed original Γ t T ->
  compared Σ (subst_instance u Γ) (subst_instance u t) (subst_instance u' t) (subst_instance u T).
Proof.
  intro checked.
  pose proof (empty_declaration_universe_instance _ valid) as [left_typed left_compared].
  pose proof (empty_declaration_universe_instance _ valid') as [right_typed _].
  pose proof (empty_signature_weakening Σ globals_formed) as [type_insert compare_insert].
  eapply (PElimUniverseCongruence.typing_universe_instances_compare empty_positivity_induction_hypotheses original
    Σ u u'); try eassumption.
  - reflexivity.
  - exact empty_declaration_sorts_compare.
  - intros ui. eapply PCUICUnivSubstitutionConv.subst_equal_inst_inst;
      [typeclasses eauto|exact instances].
  - intros univs ui h.
    pose proof (PElimUniverseTransport.consistent_universe_instance original Σ.2 u
      (unbox globals_formed.1) extension_formed (empty_declaration_valid_instance _ valid)
      _ _ h) as transplanted.
    now rw current_environment in transplanted.
  - intros univs ui h.
    pose proof (PElimUniverseTransport.consistent_universe_instance original Σ.2 u'
      (unbox globals_formed.1) extension_formed (empty_declaration_valid_instance _ valid')
      _ _ h) as transplanted.
    now rw current_environment in transplanted.
  - intros level declared.
    pose proof (PElimUniverseTransport.wf_universe_instance original Σ.2 u
      (unbox globals_formed.1) (empty_declaration_valid_instance _ valid) _ declared) as valid_level.
    now rw current_environment in valid_level.
  - intros level declared.
    pose proof (PElimUniverseTransport.wf_universe_instance original Σ.2 u'
      (unbox globals_formed.1) (empty_declaration_valid_instance _ valid') _ declared) as valid_level.
    now rw current_environment in valid_level.
  - exact (empty_declaration_sort_instance _ valid).
  - exact (empty_declaration_sort_instance _ valid').
  - intros. eapply empty_declaration_sorted_instances; eassumption.
  - intros. eapply empty_declaration_sorted_instances; eassumption.
  - exact (target_declared_constructor_absent _ globals_formed).
  - exact (target_declared_constructor_absent _ globals_formed).
Qed.

(** Compare declarations at two instances of the same abstract universe context. *)
Lemma empty_declaration_context_comparison Γ Δ :
  All_local_rel (lift_typing1 (typed original)) Γ Δ ->
  related (subst_instance u Γ) (subst_instance u Δ) (subst_instance u' Δ).
Proof.
  intro checked.
  eapply (PElimUniverseCongruence.universe_instance_contexts_related empty_positivity_induction_hypotheses original Σ u u').
  - exact (empty_declaration_universe_instance _ valid).1.
  - exact empty_declaration_sorts_compare.
  - intros. eapply empty_declaration_sorted_instances; eassumption.
  - intros. eapply empty_declaration_sorted_instances; eassumption.
  - eapply All_local_env_impl; [exact checked|].
    intros Δ' j sorted. eapply lift_typing_impl; [exact sorted|].
    intros t T evidence. split; [exact evidence|now apply empty_declaration_term_comparison].
Qed.
End EmptyDeclarationUniverseComparison.

Section EmptyArityComparison.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses Σ).
Local Abbreviation related := (telescope_comparison empty_positivity_induction_hypotheses Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Context (formed : wf pelim_empty_positivity_criterion empty_positivity_induction_hypotheses Σ.1).
Context (mib : mutual_inductive_body) (u u' : Instance.t).
Context (valid : consistent_instance_ext Σ mib.(ind_universes) u)
  (valid' : consistent_instance_ext Σ mib.(ind_universes) u').
Context (instances : cmp_universe_instance (compare_universe Σ Conv) u u').

(** The abstract arity is checked in the declaration's own universe context.
    Its instantiated copy is closed relative to any additional context. *)
Local Lemma empty_arity_comparison Γ ind idecl :
  local Γ -> declared_inductive Σ.1 ind mib idecl ->
  related Γ (subst_instance u (mib.(ind_params) ,,, idecl.(ind_indices)))
    (subst_instance u' (mib.(ind_params) ,,, idecl.(ind_indices))).
Proof.
  intros context_formed declared.
  pose proof (target_declaration_universes_formed Σ.1 ind.(inductive_mind)
    (InductiveDecl mib) formed (proj1 declared)) as declared_udecl.
  destruct (PElimWeakeningEnv.declared_inductive_arity_typing
    pelim_empty_positivity_criterion empty_positivity_induction_hypotheses Σ.1
    (empty_eliminator_type_extends Σ.1 formed)
    (empty_eliminator_reduct_extends Σ.1 formed)
    ind mib idecl formed declared) as [s arity].
  assert (found : lookup_env Σ.1 ind.(inductive_mind) = Some (InductiveDecl mib)).
  { apply lookup_global_Some_iff_In_NoDup; [eapply PElimGlobalMaps.NoDup_on_global_decls;
      exact formed.2|exact (proj1 declared)]. }
  destruct (PElimGlobalMaps.lookup_on_global_env formed found)
    as [prefix [_ [_ block_formed]]].
  pose proof (Alli_nth_error _ _ _ _ _ _ (PElimGlobalMaps.onInductives block_formed) (proj2 declared))
    as component.
  pose proof (PElimGlobalMaps.ind_arity_eq component) as shape.
  rw shape -it_mkProd_or_LetIn_app in arity.
  destruct (typing_under_product_telescope _ _ _ _ _ _ arity) as [V sorted].
  pose proof (PElimTypingProperties.typing_wf_local _ _ _ _ _ sorted) as raw_formed.
  pose proof (All_local_env_app_inv raw_formed).2 as checked.
  pose proof (empty_declaration_context_comparison Σ formed mib.(ind_universes) u u'
    declared_udecl valid valid' instances _ _ checked) as closed_comparison.
  change (related [] (subst_instance u (mib.(ind_params) ,,, idecl.(ind_indices)))
    (subst_instance u' (mib.(ind_params) ,,, idecl.(ind_indices)))) in closed_comparison.
  pose proof (empty_signature_weakening Σ formed) as [insert compare_insert].
  assert (outer : local (Γ ++ [])) by now rw app_nil_r.
  pose proof (telescope_comparison_weaken _ _ insert compare_insert [] _ _ Γ
    closed_comparison outer) as moved.
  rw app_nil_r in moved.
  rw (lift_context_closed _ _ _
    (declared_inductive_telescope_closed _ _ _ formed ind mib idecl u declared)) in moved.
  rw (lift_context_closed _ _ _
    (declared_inductive_telescope_closed _ _ _ formed ind mib idecl u' declared)) in moved.
  exact moved.
Qed.
Local Lemma empty_arity_comparison_suffix Γ Δ Δ' n :
  related Γ Δ Δ' -> related Γ (skipn n Δ) (skipn n Δ').
Proof.
  intros telescopes. induction telescopes in n |- *.
  - now destruct n; constructor.
  - destruct n; [now constructor|now apply IHtelescopes].
  - destruct n; [now constructor|now apply IHtelescopes].
Qed.

Lemma empty_parameters_comparison Γ ind idecl :
  local Γ -> declared_inductive Σ.1 ind mib idecl ->
  related Γ (subst_instance u mib.(ind_params)) (subst_instance u' mib.(ind_params)).
Proof.
  intros context_formed declared.
  pose proof (empty_arity_comparison Γ ind idecl context_formed declared) as arities.
  unfold app_context in arities. rw !PElimClosed.subst_instance_app_ctx in arities.
  pose proof (empty_arity_comparison_suffix _ _ _ #|idecl.(ind_indices)| arities) as params.
  rewrite -{1}(subst_instance_length u idecl.(ind_indices)) skipn_all_app in params.
  rewrite -(subst_instance_length u' idecl.(ind_indices)) skipn_all_app in params.
  exact params.
Qed.

Lemma empty_arguments_comparison Γ ind idecl :
  local Γ -> declared_inductive Σ.1 ind mib idecl ->
  related (Γ ,,, subst_instance u mib.(ind_params))
    (PElimEmptySignature.argument_context ind mib idecl u)
    (PElimEmptySignature.argument_context ind mib idecl u').
Proof.
  intros context_formed declared.
  pose proof (empty_arity_comparison Γ ind idecl context_formed declared) as arities.
  set (left := subst_instance u (mib.(ind_params) ,,, idecl.(ind_indices))) in *.
  set (right := subst_instance u' (mib.(ind_params) ,,, idecl.(ind_indices))) in *.
  pose proof (related_telescope_forms_left _ _ _ _ context_formed arities) as left_formed.
  pose proof (related_telescope_left_sorts _ _ _ _ arities) as left_sorts.
  assert (formed_left : local (left ++ Γ)) by exact left_formed.
  pose proof (empty_signature_self_inst Σ formed Γ left formed_left left_sorts) as args.
  assert (closed_left : closedn_ctx 0 left).
  { exact (declared_inductive_telescope_closed _ _ _ formed ind mib idecl u declared). }
  rw (lift_context_closed _ _ _ closed_left) in args.
  assert (declared_left : declared_inductive Σ ind mib idecl) by exact declared.
  pose proof (ctx_inst_reflexive_comparisons _ _ _ _ args) as compared_args.
  assert (arg_names : to_extended_list left = to_extended_list right).
  { eapply related_telescope_same_vars. exact arities. }
  assert (left_sup : wf_sort Σ (subst_instance_sort u idecl.(ind_sort)))
    by exact (empty_positivity_inductive_instance_sort Σ ind mib idecl u formed declared valid).
  assert (right_sup : wf_sort Σ (subst_instance_sort u' idecl.(ind_sort)))
    by exact (empty_positivity_inductive_instance_sort Σ ind mib idecl u' formed declared valid').
  assert (compared_sorts : compare_sort Σ Conv (subst_instance_sort u idecl.(ind_sort))
    (subst_instance_sort u' idecl.(ind_sort)))
    by now apply PCUICUnivSubstitutionConv.compare_sort_instances_agree.
  assert (domain : typed (Γ ,,, left) (tInd ind u (to_extended_list left))
    (tSort (subst_instance_sort u idecl.(ind_sort)))).
  { eapply type_Ind; eassumption. }
  assert (domains : convSpec0 empty_positivity_induction_hypotheses (PElimTyping.typing empty_positivity_induction_hypotheses) Σ (Γ ,,, left)
    (tInd ind u (to_extended_list left)) (tInd ind u' (to_extended_list right))
    (tSort (subst_instance_sort u idecl.(ind_sort)))).
  { rw -arg_names. eapply conv_Ind; eassumption. }
  assert (indices : related (Γ ,,, subst_instance u mib.(ind_params))
    (subst_instance u idecl.(ind_indices)) (subst_instance u' idecl.(ind_indices))).
  { clear -arities. subst left right. rw !PElimClosed.subst_instance_app_ctx in arities.
    unfold app_context in arities |- *.
    remember (subst_instance u idecl.(ind_indices)) as Δ eqn:left_at.
    remember (subst_instance u' idecl.(ind_indices)) as Δ' eqn:right_at.
    assert (same_length : #|Δ| = #|Δ'|) by (subst; now rw !subst_instance_length).
    clear left_at right_at.
    induction Δ as [|d Δ ih] in Δ', same_length, arities |- *;
      destruct Δ' as [|d' Δ']; cbn in same_length; try discriminate.
    - constructor.
    - cbn in arities. depelim arities.
      + eapply telescope_comparison_ass; try eassumption.
        * eapply ih; [eassumption|now inversion same_length].
        * unfold app_context in *. now rw app_assoc.
        * unfold app_context in *. now rw app_assoc.
      + eapply telescope_comparison_def; try eassumption.
        * eapply ih; [eassumption|now inversion same_length].
        * unfold app_context in *. now rw app_assoc.
        * unfold app_context in *. now rw app_assoc.
        * unfold app_context in *. now rw app_assoc. }
  unfold PElimEmptySignature.argument_context.
  eapply telescope_comparison_ass; try eassumption.
  - reflexivity.
  - cbn. split; [exact tt|].
    exists (subst_instance_sort u idecl.(ind_sort)). split.
    + unfold left in domain. rw PElimClosed.subst_instance_app_ctx in domain.
      unfold app_context in domain |- *. now rw app_assoc.
    + constructor. split; [reflexivity|].
      exact (relevance_subst _ _ _ (target_inductive_relevance Σ formed ind mib idecl declared)).
  - unfold left, right in domains. rw !PElimClosed.subst_instance_app_ctx in domains.
    unfold app_context in domains |- *. now rw app_assoc.
Qed.
End EmptyArityComparison.


From MetaRocq.PElim Require Import PElimLambdaComparison.

Section ComparedEmptyEliminatorHeads.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses Σ).
Local Abbreviation compared := (convSpec0 empty_positivity_induction_hypotheses (PElimTyping.typing empty_positivity_induction_hypotheses) Σ).
Local Abbreviation related := (telescope_comparison empty_positivity_induction_hypotheses Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation sorts := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).
Context (formed : wf pelim_empty_positivity_criterion empty_positivity_induction_hypotheses Σ.1).

(** The local signature contains parameters, motives, and the selected arguments.
    Its terminal type is an application of the selected motive. *)
Local Lemma empty_signature_data Γ ind mib idecl u s :
  local Γ -> declared_inductive Σ.1 ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u -> wf_sort Σ s ->
  sorts (subst_instance u mib.(ind_params)) ->
  (forall i component, nth_error mib.(ind_bodies) i = Some component ->
    sorts (PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mib component u)) ->
  let Δ := PElimEmptySignature.eliminator_context ind mib idecl u s in
  let T := PElimEmptySignature.result_type ind mib idecl u s in
  local (Γ ,,, Δ) × sorts Δ × typed (Γ ,,, Δ) T (tSort s) ×
    typed Γ (PElimEmptySignature.eliminator_type ind mib idecl u s)
      (tSort (it_sort_of_prod Δ s)).
Proof.
  intros base declared valid wf_s params args Δ T.
  destruct (empty_eliminator_signature_sorted Σ formed Γ ind mib idecl u s
    base declared valid wf_s params args) as [sorted checked].
  fold Δ in sorted, checked.
  change (typed Γ (it_mkProd_or_LetIn Δ s T) (tSort (it_sort_of_prod Δ s))) in checked.
  destruct (typing_under_product_telescope _ _ _ _ _ _ checked) as [V terminal].
  pose proof (PElimTypingProperties.typing_wf_local _ _ _ _ _ terminal) as local_Δ.
  split; [exact local_Δ|]. split; [exact sorted|]. split; [|exact checked].
  unfold Δ, T, PElimEmptySignature.eliminator_context, app_context in local_Δ |- *.
  rw -!app_assoc in local_Δ |- *.
  eapply empty_result_type_sorted; try eassumption.
  - exact (proj2 declared).
  - destruct ind. exact (args _ _ (proj2 declared)).
Qed.
End ComparedEmptyEliminatorHeads.

Section SpecializedMotiveContexts.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed := (typing empty_positivity_induction_hypotheses Σ).
Local Abbreviation compared := (convSpec0 empty_positivity_induction_hypotheses (typing empty_positivity_induction_hypotheses) Σ).
Local Abbreviation related := (telescope_comparison empty_positivity_induction_hypotheses Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation sorts := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).
Context (insert : forall Γ t T, typed Γ t T -> typing_insert_pred empty_positivity_induction_hypotheses (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred empty_positivity_induction_hypotheses (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T -> typing_subst_pred empty_positivity_induction_hypotheses Σ Γ t T).
Context (compare_substitute : forall Γ t u T, compared Γ t u T ->
  comparison_subst_pred empty_positivity_induction_hypotheses Σ Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).
Context (formed : wf pelim_empty_positivity_criterion empty_positivity_induction_hypotheses Σ.1).

Local Lemma related_motive_telescope_sorts Γ Δ Δ' :
  related Γ Δ Δ' -> sorts Δ × sorts Δ'.
Proof.
  induction 1; [split; constructor|..];
    destruct IHX as [left right]; split; now constructor.
Qed.

(** Form and compare both specialized motive telescopes of one component.
    The declaration comparisons precede instantiation by the two sets of
    actual parameters, and may be reused for another match on the block. *)
Lemma empty_specialized_motive_contexts Γ ind mib idecl u u' params params' σ σ' :
  let parameter_context := subst_instance u mib.(ind_params) in
  let parameter_context' := subst_instance u' mib.(ind_params) in
  let raw := PElimEmptySignature.argument_context ind mib idecl u in
  let raw' := PElimEmptySignature.argument_context ind mib idecl u' in
  let specialized := motive_arguments ind mib idecl u params in
  let specialized' := motive_arguments ind mib idecl u' params' in
  local Γ ->
  declared_inductive Σ.1 ind mib idecl ->
  consistent_instance_ext Σ mib.(ind_universes) u ->
  consistent_instance_ext Σ mib.(ind_universes) u' ->
  related Γ parameter_context parameter_context' ->
  related (Γ ,,, parameter_context) raw raw' ->
  ctx_inst typed Γ params (List.rev parameter_context) ->
  ctx_inst typed Γ params' (List.rev parameter_context') ->
  conv_ctx_inst (fun Δ => compared Δ) Γ params params' (List.rev parameter_context) ->
  spine_substitution (List.rev parameter_context) params [] = Some σ ->
  spine_substitution (List.rev parameter_context') params' [] = Some σ' ->
  related Γ specialized specialized' × local (Γ ,,, specialized) × local (Γ ,,, specialized').
Proof.
  intros parameter_context parameter_context' raw raw' specialized specialized'
    outer declared valid valid' parameter_contexts raw_contexts
    parameter_walk parameter_walk' parameter_comparison parameter_at parameter_at'.
  destruct (related_motive_telescope_sorts _ _ _ parameter_contexts)
    as [parameter_sorts parameter_sorts'].
  destruct (related_motive_telescope_sorts _ _ _ raw_contexts) as [raw_sorts raw_sorts'].
  pose proof (empty_argument_context_formed Σ formed Γ ind mib idecl u outer declared valid
    parameter_sorts raw_sorts) as raw_local.
  pose proof (empty_argument_context_formed Σ formed Γ ind mib idecl u' outer declared valid'
    parameter_sorts' raw_sorts') as raw_local'.
  unfold app_context in raw_local, raw_local'.
  split; [|split].
  - exact (motive_arguments_compare Σ insert compare_insert substitute
      compare_substitute no_constructor Γ ind mib idecl u u' params params' σ σ'
      (related_telescope_append Σ _ _ _ _ _ parameter_contexts raw_contexts)
      raw_local raw_local' parameter_walk parameter_walk' parameter_comparison parameter_at parameter_at').
  - exact (empty_positivity_motive_arguments_formed Σ substitute Γ ind mib idecl u params
      parameter_walk raw_local raw_sorts).1.
  - exact (empty_positivity_motive_arguments_formed Σ substitute Γ ind mib idecl u' params'
      parameter_walk' raw_local' raw_sorts').1.
Qed.
End SpecializedMotiveContexts.

Section ComparedEmptyEliminatorApplications.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses Σ).
Local Abbreviation compared := (convSpec0 empty_positivity_induction_hypotheses (PElimTyping.typing empty_positivity_induction_hypotheses) Σ).
Local Abbreviation conv Γ := (compared Γ).
Local Abbreviation related := (telescope_comparison empty_positivity_induction_hypotheses Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation sorts := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).
Context (formed : wf pelim_empty_positivity_criterion empty_positivity_induction_hypotheses Σ.1).

(** Compare the two applications using the exact signature annotations. The
    focused motive is applied to the left arguments in the resulting type. *)
Local Lemma compare_empty_eliminator_applications
    Γ ind mib idecl u u' s s' params params' motives motives' args args' σ σ' motive named :
  let param_ctx := subst_instance u mib.(ind_params) in
  let param_ctx' := subst_instance u' mib.(ind_params) in
  let Δ := PElimEmptySignature.eliminator_context ind mib idecl u s in
  let Δ' := PElimEmptySignature.eliminator_context ind mib idecl u' s' in
  let T := PElimEmptySignature.result_type ind mib idecl u s in
  let T' := PElimEmptySignature.result_type ind mib idecl u' s' in
  let raw := motive_arguments ind mib idecl u params in
  let raw' := motive_arguments ind mib idecl u' params' in
  local Γ ->
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  related Γ param_ctx param_ctx' ->
  (forall i component, nth_error mib.(ind_bodies) i = Some component ->
    let which := mkInd ind.(inductive_mind) i in
    related (Γ ,,, param_ctx) (PElimEmptySignature.argument_context which mib component u)
      (PElimEmptySignature.argument_context which mib component u')) ->
  local (Γ ,,, Δ) -> local (Γ ,,, Δ') -> sorts Δ' ->
  typed (Γ ,,, Δ) T (tSort s) -> typed (Γ ,,, Δ') T' (tSort s') ->
  typed Γ (it_mkProd_or_LetIn Δ s T) (tSort (it_sort_of_prod Δ s)) ->
  typed Γ (tElim ind u s) (it_mkProd_or_LetIn Δ s T) ->
  typed Γ (tElim ind u' s') (it_mkProd_or_LetIn Δ' s' T') ->
  ctx_inst typed Γ params (List.rev param_ctx) ->
  ctx_inst typed Γ params' (List.rev param_ctx') ->
  spine_substitution (List.rev param_ctx) params [] = Some σ ->
  spine_substitution (List.rev param_ctx') params' [] = Some σ' ->
  conv_ctx_inst (fun scope => conv scope) Γ params params' (List.rev param_ctx) ->
  All2i (fun i component value =>
    typed Γ value (it_mkProd_or_LetIn
      (motive_arguments (mkInd ind.(inductive_mind) i) mib component u params)
      (Sort.super s) (tSort s))) 0 mib.(ind_bodies) motives ->
  All2i (fun i component value =>
    typed Γ value (it_mkProd_or_LetIn
      (motive_arguments (mkInd ind.(inductive_mind) i) mib component u' params')
      (Sort.super s') (tSort s'))) 0 mib.(ind_bodies) motives' ->
  All2i (fun i value value' => forall component,
    nth_error mib.(ind_bodies) i = Some component ->
    conv Γ value value' (it_mkProd_or_LetIn
      (motive_arguments (mkInd ind.(inductive_mind) i) mib component u params)
      (Sort.super s) (tSort s))) 0 motives motives' ->
  ctx_inst typed Γ args (List.rev raw) ->
  ctx_inst typed Γ args' (List.rev raw') ->
  conv_ctx_inst (fun scope => conv scope) Γ args args' (List.rev raw) ->
  nth_error motives ind.(inductive_ind) = Some motive ->
  All2 same_decl_up_to_name raw named ->
  sorts raw ->
  typed Γ motive (it_mkProd_or_LetIn raw (Sort.super s) (tSort s)) ->
  typed Γ (it_mkProd_or_LetIn raw (Sort.super s) (tSort s))
    (tSort (it_sort_of_prod raw (Sort.super s))) ->
  typed Γ (mkApps motive (app_spine named (Sort.super s) (tSort s) args)) (tSort s) ->
  compared Γ
    (mkApps (tElim ind u s) (app_spine Δ s T (params ++ motives ++ args)))
    (mkApps (tElim ind u' s') (app_spine Δ' s' T' (params' ++ motives' ++ args')))
    (mkApps motive (app_spine named (Sort.super s) (tSort s) args)).
Proof.
  intros param_ctx param_ctx' Δ Δ' T T' raw raw' base focus sf sf' sc universes
    params_related raw_contexts local_Δ local_Δ' sorts_Δ' sorted sorted' signature head head'
    params_typed params_typed' param_at param_at' compared_params motives_typed motives_typed'
    compared_motives args_typed args_typed' compared_args motive_at names raw_sorts motive_typed
    motive_sorted result_sorted.
  pose proof (empty_signature_weakening Σ formed) as [insert compare_insert].
  pose proof (empty_signature_substitution Σ formed) as [substitute compare_substitute].
  pose proof (target_declared_constructor_absent Σ.1 formed) as no_constructor.
  pose proof (empty_signature_context_comparison Σ insert compare_insert Γ ind mib idecl u u' s s'
    base focus sf sf' sc params_related raw_contexts) as signatures.
  assert (focus_context : related (Γ ,,, param_ctx)
    (PElimEmptySignature.argument_context ind mib idecl u)
    (PElimEmptySignature.argument_context ind mib idecl u')).
  { destruct ind. now apply raw_contexts. }
  pose proof (empty_signature_result_comparison Σ insert compare_insert substitute compare_substitute
    no_constructor Γ ind mib idecl u u' s s' focus sf sf' sc focus_context signatures
    local_Δ local_Δ' sorts_Δ') as terminal.
  pose proof (cumul_telescope_products empty_positivity_induction_hypotheses Σ Γ Δ Δ' T T' s s'
    signatures sf sf' sc terminal) as sig_comparison.
  pose proof (PElimUniverseCongruence.cumul_eliminator_heads empty_positivity_induction_hypotheses Σ Γ ind u u' s s'
    _ _ _ head head' signature sig_comparison universes sc) as heads.
  assert (motive_count : #|motives| = #|mib.(ind_bodies)|)
    by (symmetry; exact (All2i_length _ _ _ _ motives_typed)).
  pose proof (empty_eliminator_arguments_typed typed Γ ind mib idecl u s params motives args σ
    param_at params_typed motives_typed args_typed) as walk.
  pose proof (empty_eliminator_arguments_typed typed Γ ind mib idecl u' s' params' motives' args' σ'
    param_at' params_typed' motives_typed' args_typed') as walk'.
  pose proof (empty_eliminator_paired_arguments (fun scope => conv scope) Γ ind mib idecl u s params params'
    motives motives' args args' σ motive_count param_at compared_params compared_motives compared_args) as paired.
  destruct (cumul_app_spine_related empty_positivity_induction_hypotheses Σ insert compare_insert substitute compare_substitute
    no_constructor Γ s s' T T' Δ Δ' _ _ _ _ sf sf' sc signatures sorted sorted'
    terminal walk walk' paired heads) as [τ [τ_at applications]].
  rw (empty_eliminator_result_instantiated ind mib idecl u s params motives args σ τ motive
    motive_count param_at τ_at motive_at) in applications.
  assert (sort_assumption_subst : forall scope na sd A B q a,
    typed (scope ,, vass na sd A) B (tSort q) -> typed scope a A ->
    typed scope (subst0 [a] B) (tSort q)).
  { intros scope na sd A B q a B_typed a_typed.
    exact (typing_subst0_assumption empty_positivity_induction_hypotheses Σ substitute scope na sd A a B (tSort q) B_typed a_typed). }
  assert (sort_let_subst : forall scope na sd A B q b,
    typed (scope ,, vdef na sd b A) B (tSort q) ->
    typed scope (subst0 [b] B) (tSort q)).
  { intros scope na sd A B q b B_typed.
    exact (typing_subst0_definition empty_positivity_induction_hypotheses Σ substitute scope na sd A b B (tSort q) B_typed). }
  destruct (cumul_annotated_spine_names empty_positivity_induction_hypotheses Σ sort_assumption_subst sort_let_subst
    Γ raw named (Sort.super s) (tSort s) args motive names raw_sorts
    (wf_sort_super s sf) args_typed motive_typed motive_sorted) as [values [_ result_names]].
  eapply conv_Conv; [exact applications|exact result_sorted|exact result_names].
Qed.
End ComparedEmptyEliminatorApplications.

Section EmptyCaseArgumentWalks.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses Σ).

Local Lemma same_binder_names_assumptions Δ Δ' :
  All2 same_decl_up_to_name Δ Δ' -> context_assumptions Δ = context_assumptions Δ'.
Proof.
  induction 1 as [|d d' Δ Δ' same rest ih]; [reflexivity|].
  destruct same as [body_at _].
  cbn [context_assumptions]. now rw body_at ih.
Qed.

Local Lemma empty_case_argument_walks Γ ind mib idecl u s params indices scrutinee named motive :
  let parameter_ctx := subst_instance u mib.(ind_params) in
  let index_ctx := subst_instance u idecl.(ind_indices) in
  let raw := motive_arguments ind mib idecl u params in
  #|params| = context_assumptions mib.(ind_params) ->
  #|indices| = context_assumptions idecl.(ind_indices) ->
  ctx_inst typed Γ (params ++ indices) (List.rev (ind_telescope mib idecl u)) ->
  All2 same_decl_up_to_name raw named ->
  typed Γ (mkApps motive (app_spine named (Sort.super s) (tSort s) (indices ++ [scrutinee])))
    (tSort s) ->
  ∑ σ, spine_substitution (List.rev parameter_ctx) params [] = Some σ ×
    ctx_inst typed Γ params (List.rev parameter_ctx) ×
    ctx_inst typed Γ (indices ++ [scrutinee]) (List.rev raw).
Proof.
  intros parameter_ctx index_ctx raw npars nindices full names result.
  assert (parameter_count : #|params| = context_assumptions (List.rev parameter_ctx)).
  { unfold parameter_ctx. now rw context_assumptions_rev context_assumptions_subst_instance. }
  destruct (spine_substitution_succeeds _ _ [] parameter_count) as [σ param_at].
  assert (inductive_telescope : ind_telescope mib idecl u = index_ctx ++ parameter_ctx).
  { unfold ind_telescope, parameter_ctx, index_ctx.
    exact (PElimClosed.subst_instance_app_ctx u mib.(ind_params) idecl.(ind_indices)). }
  rw inductive_telescope List.rev_app_distr in full.
  pose proof (ctx_inst_split_at typed Γ (List.rev parameter_ctx) (List.rev index_ctx)
    params indices [] σ param_at) as split_walk.
  rw !subst_telescope_empty in split_walk.
  destruct (split_walk full) as [param_walk _].
  assert (argument_count : #|indices ++ [scrutinee]| = context_assumptions (List.rev named)).
  { rw context_assumptions_rev -(same_binder_names_assumptions _ _ names).
    unfold raw, motive_arguments, expand_lets_ctx, expand_lets_k_ctx, PElimEmptySignature.argument_context.
    rw !context_assumptions_subst_context context_assumptions_lift_context.
    cbn [context_assumptions vass decl_body]. rw context_assumptions_subst_instance length_app.
    cbn. lia. }
  destruct (spine_substitution_succeeds _ _ [] argument_count) as [variables arguments_at].
  pose proof (annotated_app_spine_arguments empty_positivity_induction_hypotheses Σ Γ named (Sort.super s) (tSort s)
    (indices ++ [scrutinee]) variables motive (tSort s) arguments_at result) as named_walk.
  exists σ. split; [exact param_at|]. split; [exact param_walk|].
  eapply ctx_inst_rename_telescope; [exact named_walk|].
  apply All2_rev. eapply All2_symmetry; [|exact names].
  intros d d' [body [domain [sd relevance]]].
  unfold same_decl_up_to_name, eq_binder_annot in *. repeat split; symmetry; assumption.
Qed.
End EmptyCaseArgumentWalks.

Section CompareEmptyCaseEndpoints.
Context {cf : checker_flags}.
Local Existing Instance empty_positivity_criterion.
Local Existing Instance AlwaysRejectGuard.always_reject_guard.
Context (Σ : Source.global_env_ext) (ΣE : global_env_ext).
Context (source_formed : PCUICTyping.wf_ext Σ).
Context (target_formed : PElimTyping.wf_ext pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses ΣE).
Context (environment_at : environment_translation Σ = Some ΣE).
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses ΣE).
Local Abbreviation compared := (convSpec0 empty_positivity_induction_hypotheses (PElimTyping.typing empty_positivity_induction_hypotheses) ΣE).
Local Abbreviation conv Γ := (compared Γ).
Local Abbreviation related := (telescope_comparison empty_positivity_induction_hypotheses ΣE).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation sorts := (All (fun d : context_decl => wf_sort ΣE d.(decl_sort))).

Local Lemma reconstruct_inductive (ind : inductive) :
  mkInd ind.(inductive_mind) ind.(inductive_ind) = ind.
Proof. now destruct ind. Qed.

(** Compare both emitted applications, using the compared predicate data
    and one declared inductive block to build their typed signatures. *)
Lemma compare_empty_case_endpoint_terms Γ ci p p' c c' mib idecl
    (left : empty_case_endpoint Σ ΣE Γ ci p c mib idecl)
    (right : empty_case_endpoint Σ ΣE Γ ci p' c' mib idecl) :
  right.(endpoint_context) = left.(endpoint_context) ->
  right.(endpoint_block) = left.(endpoint_block) ->
  right.(endpoint_component) = left.(endpoint_component) ->
  compare_sort ΣE Conv p.(PCUICAst.psort) p'.(PCUICAst.psort) ->
  cmp_universe_instance (compare_universe ΣE Conv) p.(PCUICAst.puinst) p'.(PCUICAst.puinst) ->
  conv_ctx_inst (fun scope => conv scope) left.(endpoint_context)
    (left.(endpoint_parameters) ++ left.(endpoint_indices))
    (right.(endpoint_parameters) ++ right.(endpoint_indices))
    (List.rev (ind_telescope left.(endpoint_block) left.(endpoint_component) p.(PCUICAst.puinst))) ->
  conv (left.(endpoint_named) ++ left.(endpoint_context))
    left.(endpoint_return) right.(endpoint_return) (tSort p.(PCUICAst.psort)) ->
  conv left.(endpoint_context) left.(endpoint_scrutinee) right.(endpoint_scrutinee)
    (tInd ci.(ci_ind) p.(PCUICAst.puinst) (left.(endpoint_parameters) ++ left.(endpoint_indices))) ->
  compared left.(endpoint_context) left.(endpoint_output) right.(endpoint_output) left.(endpoint_result).
Proof.
  destruct left as [ΓE mibE ideclE params indices body cE output name_raw name_named name_motive name_result name_motives
    context_at decl_at decl source_u valid wf_s allowed finite empty tel_at params_at indices_at
    scrutinee_at body_at param_count index_count typed_arguments names predctx_at return_typed
    result_at result_sorted output_at output_shape].
  destruct right as [ΓE' mibE' ideclE' params' indices' body' cE' output' name_raw' name_named' name_motive' name_result' name_motives'
    context_at' decl_at' decl' source_u' valid' wf_s' allowed' finite' empty' tel_at' params_at' indices_at'
    scrutinee_at' body_at' param_count' index_count' typed_arguments' names' predctx_at' return_typed'
    result_at' result_sorted' output_at' output_shape'].
  subst name_motives name_result name_motive name_named name_raw
    name_motives' name_result' name_motive' name_named' name_raw'.
  cbn [endpoint_context endpoint_block endpoint_component endpoint_parameters endpoint_indices endpoint_return
    endpoint_scrutinee endpoint_output endpoint_raw endpoint_named endpoint_motive endpoint_result] in *.
  intros scope_eq mib_eq idecl_eq sorts_compare instance_compare compared_arguments bodies scrutinees.
  subst ΓE' mibE' ideclE'.
  pose (ind := ci.(ci_ind)).
  pose (u := p.(PCUICAst.puinst)).
  pose (u' := p'.(PCUICAst.puinst)).
  pose (s := p.(PCUICAst.psort)).
  pose (s' := p'.(PCUICAst.psort)).
  pose (raw := motive_arguments ind mibE ideclE u params).
  pose (raw' := motive_arguments ind mibE ideclE u' params').
  pose (named := map2 set_binder_name (forget_types p.(PCUICAst.pcontext)) raw).
  pose (named' := map2 set_binder_name (forget_types p'.(PCUICAst.pcontext)) raw').
  pose (motive := it_mkLambda_or_LetIn named (tSort s) (Sort.super s) body).
  pose (motive' := it_mkLambda_or_LetIn named' (tSort s') (Sort.super s') body').
  pose (args := indices ++ [cE]).
  pose (args' := indices' ++ [cE']).
  pose (result := mkApps motive (app_spine named (Sort.super s) (tSort s) args)).
  pose (result' := mkApps motive' (app_spine named' (Sort.super s') (tSort s') args')).
  fold ind u u' s s' raw raw' named named' motive motive' args args' result result'
    in names, names', return_typed, return_typed', result_sorted, result_sorted', bodies, scrutinees, compared_arguments.
  pose proof (PElimTypingProperties.typing_wf_local _ _ _ _ _ result_sorted) as outer.
  pose proof (PElimTypingProperties.typing_wf_local _ _ _ _ _ return_typed) as local_named.
  pose proof (PElimTypingProperties.typing_wf_local _ _ _ _ _ return_typed') as local_named'.
  destruct (empty_case_argument_walks ΣE ΓE ind mibE ideclE u s params indices cE named motive
    param_count index_count typed_arguments names result_sorted) as [σ [param_ok [param_walk arg_walk]]].
  destruct (empty_case_argument_walks ΣE ΓE ind mibE ideclE u' s' params' indices' cE' named' motive'
    param_count' index_count' typed_arguments' names' result_sorted') as [σ' [param_ok' [param_walk' arg_walk']]].
  assert (same_parameters : #|params| = #|params'|) by congruence.
  destruct (focused_motive_arguments_comparison ΣE ΓE ind mibE ideclE u
    params params' indices indices' cE cE' ltac:(now rw context_assumptions_subst_instance)
    same_parameters ltac:(now rw context_assumptions_subst_instance)
    compared_arguments scrutinees) as [paired_params paired_args].
  pose proof (empty_signature_weakening ΣE target_formed.1) as [insert compare_insert].
  pose proof (empty_signature_substitution ΣE target_formed.1) as [substitute compare_substitute].
  pose proof (target_declared_constructor_absent ΣE.1 target_formed.1) as no_constructor.
  pose proof (empty_parameters_comparison ΣE target_formed.1 mibE u u' valid valid' instance_compare
    ΓE ind ideclE outer decl) as parameters_related.
  assert (components_related : forall i component, nth_error mibE.(ind_bodies) i = Some component ->
    let component_ind := mkInd ind.(inductive_mind) i in
    related (ΓE ,,, subst_instance u mibE.(ind_params))
      (PElimEmptySignature.argument_context component_ind mibE component u)
      (PElimEmptySignature.argument_context component_ind mibE component u')).
  { intros i component position component_ind.
    exact (empty_arguments_comparison ΣE target_formed.1 mibE u u' valid valid' instance_compare
      ΓE component_ind component outer (conj (proj1 decl) position)). }
  assert (component_motives : forall i component, nth_error mibE.(ind_bodies) i = Some component ->
    let component_ind := mkInd ind.(inductive_mind) i in
    let tel := motive_arguments component_ind mibE component u params in
    let tel' := motive_arguments component_ind mibE component u' params' in
    related ΓE tel tel' × local (ΓE ,,, tel) × local (ΓE ,,, tel')).
  { intros i component position component_ind tel tel'.
    eapply (empty_specialized_motive_contexts ΣE insert compare_insert substitute compare_substitute
      no_constructor target_formed.1 ΓE component_ind mibE component u u' params params' σ σ');
      try eassumption.
    - exact (conj (proj1 decl) position).
    - exact (components_related _ _ position). }
  pose proof (proj2 decl) as focus.
  assert (focused_contexts : related ΓE raw raw' × local (ΓE ,,, raw) × local (ΓE ,,, raw')).
  { pose proof (component_motives _ _ focus) as contexts.
    now rw reconstruct_inductive in contexts. }
  destruct focused_contexts as [focused_related [local_raw local_raw']].
  destruct (cumul_focused_motives empty_positivity_induction_hypotheses ΣE insert compare_insert substitute compare_substitute
    no_constructor ΓE raw raw' named named' body body' s s' focused_related names names'
    local_raw local_raw' local_named' wf_s wf_s' sorts_compare bodies) as [named_related [compared_named compared_raw]].
  pose proof (cumul_focused_motive_results empty_positivity_induction_hypotheses ΣE insert compare_insert substitute compare_substitute
    no_constructor ΓE raw raw' named named' body body' s s' args args' named_related
    names names' local_named local_named' wf_s wf_s' sorts_compare arg_walk arg_walk'
    paired_args compared_named) as results_compare.
  fold motive motive' result result' in compared_named, compared_raw, results_compare.
  assert (subst_let_sorted : forall scope na sd value A T q,
    typed (scope ,, vdef na sd value A) T (tSort q) ->
    typed scope (subst0 [value] T) (tSort q)).
  { intros. exact (typing_subst0_definition empty_positivity_induction_hypotheses ΣE substitute _ _ _ _ _ _ _ X). }
  assert (permitted : is_allowed_ind_elimination ideclE.(ind_kelim) s).
  { exact (proj1 (forallb_forall _ _) allowed ideclE (nth_error_In _ _ focus)). }
  assert (completed : ideclE.(ind_kelim) <> None).
  { intro absent. now rw absent in permitted. }
  pose proof (empty_positivity_declared_singleton _ target_formed.1 _ _ _ decl completed)
    as singleton.
  assert (focus_zero : ind.(inductive_ind) = 0).
  { assert (small : ind.(inductive_ind) < #|mibE.(ind_bodies)|).
    { apply nth_error_Some. now rewrite focus. }
    rewrite singleton in small. cbn in small. lia. }
  assert (selected_ind : mkInd ind.(inductive_mind) 0 = ind).
  { transitivity (mkInd ind.(inductive_mind) ind.(inductive_ind)).
    - now f_equal.
    - assert (eta : forall which : inductive, mkInd which.(inductive_mind) which.(inductive_ind) = which)
        by (intros []; reflexivity).
      apply eta. }
  pose (motives := [motive]).
  pose (motives' := [motive']).
  destruct (related_motive_telescope_sorts ΣE _ _ _ focused_related) as [raw_sorts raw_sorts'].
  pose proof (focused_motive_at_declared_product ΣE ΓE subst_let_sorted raw named body s
    names local_raw raw_sorts wf_s return_typed) as motive_typed.
  pose proof (focused_motive_at_declared_product ΣE ΓE subst_let_sorted raw' named' body' s'
    names' local_raw' raw_sorts' wf_s' return_typed') as motive_typed'.
  assert (motives_typed : All2i (fun i component value =>
    typed ΓE value (it_mkProd_or_LetIn
      (motive_arguments (mkInd ind.(inductive_mind) i) mibE component u params)
      (Sort.super s) (tSort s))) 0 mibE.(ind_bodies) motives).
  { rewrite singleton. constructor; [now rewrite selected_ind|constructor]. }
  assert (motives_typed' : All2i (fun i component value =>
    typed ΓE value (it_mkProd_or_LetIn
      (motive_arguments (mkInd ind.(inductive_mind) i) mibE component u' params')
      (Sort.super s') (tSort s'))) 0 mibE.(ind_bodies) motives').
  { rewrite singleton. constructor; [now rewrite selected_ind|constructor]. }
  assert (motives_compared : All2i (fun i value value' => forall component,
    nth_error mibE.(ind_bodies) i = Some component ->
    compared ΓE value value' (it_mkProd_or_LetIn
      (motive_arguments (mkInd ind.(inductive_mind) i) mibE component u params)
      (Sort.super s) (tSort s))) 0 motives motives').
  { constructor; [|constructor].
    intros component selected.
    rewrite singleton in selected. cbn in selected. inversion selected; subst component.
    now rewrite selected_ind. }
  assert (motive_at : nth_error motives ind.(inductive_ind) = Some motive).
  { rw focus_zero. reflexivity. }
  destruct (related_motive_telescope_sorts ΣE _ _ _ parameters_related) as [param_sorts param_sorts'].
  assert (component_sorts : forall i component, nth_error mibE.(ind_bodies) i = Some component ->
    sorts (PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mibE component u)).
  { intros i component selected.
    exact (related_motive_telescope_sorts ΣE _ _ _ (components_related _ _ selected)).1. }
  assert (component_sorts' : forall i component, nth_error mibE.(ind_bodies) i = Some component ->
    sorts (PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) i) mibE component u')).
  { intros i component selected.
    exact (related_motive_telescope_sorts ΣE _ _ _ (components_related _ _ selected)).2. }
  destruct (empty_signature_data ΣE target_formed.1 ΓE ind mibE ideclE u s
    outer decl valid wf_s param_sorts component_sorts) as [local_Δ [sorts_Δ [sorted signature]]].
  destruct (empty_signature_data ΣE target_formed.1 ΓE ind mibE ideclE u' s'
    outer decl valid' wf_s' param_sorts' component_sorts') as [local_Δ' [sorts_Δ' [sorted' signature']]].
  pose proof (empty_positivity_declared_components_empty ΣE.1 target_formed.1 _ _ (proj1 decl))
    as empty_block.
  pose proof (empty_eliminator_head_typed ΣE ΓE ind u s mibE ideclE _ outer decl
    valid wf_s allowed finite empty_block signature) as head.
  pose proof (empty_eliminator_head_typed ΣE ΓE ind u' s' mibE ideclE _ outer decl
    valid' wf_s' allowed' finite' empty_block signature') as head'.
  pose proof (empty_motive_product_sorted ΣE ΓE raw s local_raw raw_sorts wf_s) as motive_sorted.
  cbn [endpoint_motives endpoint_context endpoint_block endpoint_component endpoint_parameters
    endpoint_indices endpoint_return endpoint_scrutinee endpoint_output endpoint_raw endpoint_named
    endpoint_motive endpoint_result] in output_shape, output_shape'.
  fold ind u u' s s' raw raw' named named' motive motive' args args' result result' motives motives'
    in output_shape, output_shape'.
  change (compared ΓE output output' result).
  rw output_shape output_shape'.
  exact (compare_empty_eliminator_applications ΣE target_formed.1 ΓE ind mibE ideclE u u' s s'
    params params' motives motives' args args' σ σ' motive named outer focus wf_s wf_s'
    sorts_compare instance_compare parameters_related components_related local_Δ local_Δ' sorts_Δ'
    sorted sorted' signature head head' param_walk param_walk' param_ok param_ok' paired_params
    motives_typed motives_typed' motives_compared arg_walk arg_walk' paired_args
    motive_at names raw_sorts motive_typed motive_sorted result_sorted).
Qed.
End CompareEmptyCaseEndpoints.

From MetaRocq.PCUIC Require PCUICRenameTyp.

Section EmptyCaseComparison.
Context {cf : checker_flags}.
Local Existing Instance empty_positivity_criterion.
Local Existing Instance AlwaysRejectGuard.always_reject_guard.
Local Existing Instance AlwaysRejectGuard.always_reject_guard_correct.
Context (Σ : Source.global_env_ext) (ΣE : global_env_ext).
Context (source_formed : PCUICTyping.wf_ext Σ).
Context (target_formed : PElimTyping.wf_ext pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses ΣE).
Context (environment_at : environment_translation Σ = Some ΣE).

Local Abbreviation trans := (translate_term translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation trans_context := (translate_context translate_case reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation typed := (PElimTyping.typing empty_positivity_induction_hypotheses ΣE).
Local Abbreviation compared := (PElimCumulativitySpec.convSpec0 empty_positivity_induction_hypotheses (PElimTyping.typing empty_positivity_induction_hypotheses) ΣE).
Local Abbreviation typing_witness := (translated_typing empty_positivity_induction_hypotheses translate_case
  reject_recursive_block reject_recursive_block ΣE).
Local Abbreviation comparison_witness := (translated_comparison empty_positivity_induction_hypotheses translate_case
  reject_recursive_block reject_recursive_block ΣE).

(** Compare the two generated target eliminator applications from the
    translated return comparison and the two declared argument walks. *)
Definition compare_empty_case_endpoints :=
  forall Γ ci p p' c c' mib idecl
    (left : empty_case_endpoint Σ ΣE Γ ci p c mib idecl)
    (right : empty_case_endpoint Σ ΣE Γ ci p' c' mib idecl),
  endpoint_context right = endpoint_context left ->
  endpoint_block right = endpoint_block left ->
  endpoint_component right = endpoint_component left ->
  compare_sort (PElimLookup.global_ext_constraints ΣE) Conv p.(PCUICAst.psort) p'.(PCUICAst.psort) ->
  PElimCumulativitySpec.cmp_universe_instance
    (compare_universe (PElimLookup.global_ext_constraints ΣE) Conv) p.(PCUICAst.puinst) p'.(PCUICAst.puinst) ->
  PElimCumulativitySpec.conv_ctx_inst (fun Δ => compared Δ) (endpoint_context left)
    (endpoint_parameters left ++ endpoint_indices left)
    (endpoint_parameters right ++ endpoint_indices right)
    (List.rev (ind_telescope (endpoint_block left) (endpoint_component left) p.(PCUICAst.puinst))) ->
  compared (endpoint_named left ++ endpoint_context left) (endpoint_return left) (endpoint_return right)
    (tSort p.(PCUICAst.psort)) ->
  compared (endpoint_context left) (endpoint_scrutinee left) (endpoint_scrutinee right)
    (tInd ci.(ci_ind) p.(PCUICAst.puinst) (endpoint_parameters left ++ endpoint_indices left)) ->
  compared (endpoint_context left) (endpoint_output left) (endpoint_output right) (endpoint_result left).

Local Ltac case_premise_smaller :=
  cbn [PCUICCumulSize.convSpec0_size];
  apply Nat.lt_succ_r;
  let rec descend :=
    first [apply Nat.le_refl
      | match goal with
        | |- ?n <= Nat.max ?left ?right =>
          first [apply (Nat.le_trans n left); [descend|apply Nat.le_max_l]
                |apply (Nat.le_trans n right); [descend|apply Nat.le_max_r]]
        end
      | lia] in
  descend.

Lemma empty_positivity_empty_case_comparison :
  compare_empty_case_endpoints -> empty_case_comparison Σ ΣE.
Proof.
  intros compare_endpoint Γ t u A derivation is_case typingIH comparisonIH.
  destruct derivation as
    [t u v A closed left right
    |t u A compared
    |t A typed
    |t u A B s compared sorted compared_types
    |ind u u' args args' mib idecl local declared valid valid' instances arguments
    |ind ctor u u' args args' mib idecl cdecl local declared valid valid' instances arguments
    |s s' local valid valid' sorts
    |kn constant u u' local declared valid valid' instances
    |na na' t t' u u' A A' B B' sA sA' sB sB' names sortsA sort_validA sortsB sort_validB binder domains codomains functions arguments
    |na na' A A' B B' sA sA' sB sB' t t' names sortsA sort_validA sortsB sort_validB binder domains codomains bodies
    |na na' A A' B B' sA sA' sB sB' names sortsA sort_validA sortsB sort_validB binder domains codomains
    |na na' value value' A A' B B' s s' sB t t' names sorts sort_valid binder values domains codomains bodies
    |ci p p' ps ps' c c' brs brs' typs indices indices' mib idecl
      predctx motive predctx' motive' declared sorts
      return_typed sides branches result_typed return_typed' sides' branches'
      predicates scrutinees branch_comparison right_typed
    |projection c c' u u' mib idecl cdecl pdecl args args' s s' declared
    |mfix mfix' focus declaration selected local accepted
    |mfix mfix' focus declaration selected local accepted
    |primitive primitive' prim_ty constant local registered declared invariants payload payload' compared_payload
    |na A body argument B sA sB na' A' B' sA' sB' binder sorted typed argument_typed lambda_typed
    |na A body argument B sA sB binder typed sorted
    |n body declaration local selected has_body
    |ci mib idecl cdecl c u args p ps brs br indices declared instances relevance typed relevant selected
      arguments type_eq return_typed side branches result_typed branch_at nargs
    |ci mib idecl cdecl indices c p ps brs br s declared relevance allowed fields typed irrelevant
      return_typed side branches result_typed selected branch_at compared
    |mfix focus args narg fn argument Targ T typed unfolded constructor_shape selected argument_typed relevant
    |projection u params s mfix focus args narg fn T typed typed_result unfolded
    |kn constant body declared u typed has_body
    |projection u params s mib idecl cdecl pdecl args u' argument T typed typed_arg selected declared arguments type_eq
    |lift u constant mk u' constructor n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
      declared tag declared' tag' payload_eq argument_eq nonpropositional quotient_typed relevant typed typed_result
    |ind u constant mk u' constructor n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
      declared tag declared' tag' payload_eq argument_eq quotient_typed relevant typed typed_result
    |t u A typed typed' irrelevant
    |na t u A B sA sB binder sorted typed typed' compared
    |t u ind mib idecl cdecl instance args declared
    |t u A s s' compared sorted valid ordered
    |t u A s s' compared sorted valid ordered
    |A A' s s' t t' valid valid' valid_right valid_right' same_sort same_sort' ordered ordered' compared
    |A s s' sorted valid same_sort
    |A s s' s'' sorted valid valid' ordered ordered'
    |na A B sA sB s' binder sorted valid ordered
    |na A B s1 s1' s2 binder sorted sorted' valid valid' ordered
    |ci p scrutinee branches s' T valid ordered raised original
    |mfix mfix' idx T typed typed' related
    |mfix mfix' idx T typed typed' related
    |T T' s' t' f f' sU typed typed' arities equal compared
    |na sA sB A B na' sA' sB' A' B' s s' f a binder sorted argument conclusion lifted contracted
    |ind u u' args args' mib idecl variance upper local declared variance_at movable valid valid'
      instances instantiated instantiated' shape wf_upper leq equal
    |ind ctor u u' params params' fields fields' mib idecl cdecl variance T local declared
      variance_at valid valid' instances params_count params_count' typed typed' compared
    |ind value T literal viewed].
  all: try contradiction.
  2: {
    cbn [PCUICCumulSize.convSpec0_size] in typingIH.
    eapply empty_positivity_case_motive_lift; try eassumption.
    - exact (typingIH _ _ _ original ltac:(lia)).
    - exact (typingIH _ _ _ raised ltac:(lia)). }
  cbn [PCUICCumulSize.convSpec0_size] in typingIH, comparisonIH.
  assert (left_metadata : indices = p.(PCUICAst.pindices) /\ ps = p.(PCUICAst.psort)).
  { destruct sides. split; symmetry; assumption. }
  assert (right_metadata : indices' = p'.(PCUICAst.pindices) /\ ps' = p'.(PCUICAst.psort)).
  { destruct sides'. split; symmetry; assumption. }
  destruct left_metadata as [-> ->], right_metadata as [-> ->].
  assert (left_predicate : predctx = PCUICCases.inst_case_predicate_context p).
  { destruct sides. exact (PCUICRenameTyp.case_predicate_context_eq conv_pctx). }
  pose proof (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := source_formed.1) declared).2
    as formed_component.
  pose proof (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := source_formed.1) declared).1
    as formed_block.
  pose proof (admitted_source_component_empty _ _ _
    (formed_source_block_admitted _ _ _ _ formed_block) (proj2 declared)) as empty_ctors.
  assert (empty_branches : brs = [] /\ brs' = []).
  { clear typingIH comparisonIH is_case. split.
    - destruct branches as [_ checked]. rewrite empty_ctors in checked. now inversion checked.
    - destruct branches' as [_ checked]. rewrite empty_ctors in checked. now inversion checked. }
  destruct empty_branches as [-> ->].
  pose proof (typingIH _ _ _ return_typed ltac:(case_premise_smaller)) as return_witness.
  pose proof (typingIH _ _ _ return_typed' ltac:(case_premise_smaller)) as return_witness'.
  pose proof (typingIH _ _ _ result_typed ltac:(case_premise_smaller)) as result_witness.
  pose proof (PCUICCumulSize.csc_conj Σ typing_witness comparison_witness _ typingIH comparisonIH
    sides ltac:(case_premise_smaller)) as bounded_sides.
  pose proof (PCUICCumulSize.csc_conj Σ typing_witness comparison_witness _ typingIH comparisonIH
    sides' ltac:(case_premise_smaller)) as bounded_sides'.
  pose proof (comparisonIH _ _ _ _ scrutinees ltac:(case_premise_smaller)) as compared_scrutinees.
  destruct compared_scrutinees as [ΓE [cE [cE' [family [context_at [scrutinee_at
    [scrutinee_at' [family_at scrutinee_comparison]]]]]]]].
  destruct (inversion_case_bounded_at_declaration Σ source_formed.1 _ _ _ _ _ _ _ _
    right_typed declared) as [_ [_ [right_result right_result_small]]].
  pose proof (typingIH _ _ _ right_result ltac:(eapply Nat.lt_trans; [exact right_result_small|case_premise_smaller])) as result_witness'.
  pose (left := empty_positivity_case_endpoint Σ ΣE source_formed target_formed environment_at
    Γ ci p c mib idecl _ _ cE declared return_witness bounded_sides
    (result_typed, result_witness) scrutinee_at).
  pose (right := empty_positivity_case_endpoint Σ ΣE source_formed target_formed environment_at
    Γ ci p' c' mib idecl _ _ cE' declared return_witness' bounded_sides'
    (right_result, result_witness') scrutinee_at').
  assert (context_left : endpoint_context left = ΓE).
  { pose proof (endpoint_context_at left). congruence. }
  assert (context_right : endpoint_context right = endpoint_context left).
  { pose proof (endpoint_context_at left). pose proof (endpoint_context_at right). congruence. }
  assert (same_declaration : endpoint_block right = endpoint_block left /\
      endpoint_component right = endpoint_component left).
  { pose proof (endpoint_declaration_at left). pose proof (endpoint_declaration_at right).
    split; congruence. }
  destruct same_declaration as [right_block right_component].
  pose proof (PCUICCumulSize.conv_predicate_conj Σ typing_witness comparison_witness _ typingIH comparisonIH
    predicates ltac:(case_premise_smaller)) as bounded_predicates.
  pose proof (translation_universe_constraints _ _ _ environment_at) as constraints.
  assert (target_sorts : compare_sort (PElimLookup.global_ext_constraints ΣE) Conv p.(PCUICAst.psort) p'.(PCUICAst.psort)).
  { now rewrite <- constraints. }
  assert (target_instances : PElimCumulativitySpec.cmp_universe_instance
    (compare_universe (PElimLookup.global_ext_constraints ΣE) Conv) p.(PCUICAst.puinst) p'.(PCUICAst.puinst)).
  { rewrite <- constraints. exact (unbox bounded_predicates.2.1). }
  assert (argument_comparisons : PElimCumulativitySpec.conv_ctx_inst
    (fun Δ => compared Δ) (endpoint_context left)
    (endpoint_parameters left ++ endpoint_indices left)
    (endpoint_parameters right ++ endpoint_indices right)
    (List.rev (ind_telescope (endpoint_block left) (endpoint_component left) p.(PCUICAst.puinst)))).
  { exact (empty_positivity_translate_case_argument_comparison Σ ΣE target_formed.1 Γ
      (endpoint_context left) mib idecl (endpoint_block left) (endpoint_component left)
      p.(PCUICAst.puinst) _ _ _ _ _ _ _ _ (endpoint_context_at left) (endpoint_telescope_at left)
      bounded_predicates.1 (endpoint_parameters_at left) (endpoint_parameters_at right)
      (endpoint_indices_at left) (endpoint_indices_at right)). }
  assert (return_comparison : compared (endpoint_named left ++ endpoint_context left)
    (endpoint_return left) (endpoint_return right) (tSort p.(PCUICAst.psort))).
  { assert (scope_at : trans_context (app_context Γ (PCUICCases.inst_case_predicate_context p)) =
      Some (endpoint_named left ++ endpoint_context left)).
    { rewrite <- left_predicate. unfold app_context, predctx, translate_context.
      apply (DeclarationLemmas.translate_context_declarations _ _ _ _).2. apply All2_app.
      - apply (DeclarationLemmas.translate_context_declarations _ 0 _ _).1.
        exact (endpoint_predicate_context_at left).
      - apply (DeclarationLemmas.translate_context_declarations _ 0 _ _).1.
        exact (endpoint_context_at left). }
    destruct (translated_comparison_at_context empty_positivity_induction_hypotheses translate_case reject_recursive_block
      reject_recursive_block ΣE _ _ _ _ _ scope_at bounded_predicates.2.2.2.2)
      as [body [body' [sortE [body_at [body_at' [sort_at native]]]]]].
    rw (endpoint_return_at left) in body_at. injection body_at as <-.
    rw (endpoint_return_at right) in body_at'. injection body_at' as <-.
    cbn in sort_at. injection sort_at as <-. exact native. }
  assert (left_scrutinee : endpoint_scrutinee left = cE).
  { pose proof (endpoint_scrutinee_at left). congruence. }
  assert (right_scrutinee_at : endpoint_scrutinee right = cE').
  { pose proof (endpoint_scrutinee_at right). congruence. }
  assert (compared_scrutinee : compared (endpoint_context left)
    (endpoint_scrutinee left) (endpoint_scrutinee right)
    (tInd ci.(ci_ind) p.(PCUICAst.puinst) (endpoint_parameters left ++ endpoint_indices left))).
  { rw context_left left_scrutinee right_scrutinee_at.
    cbn [translate_term] in family_at.
    rw (All2_map_option_out _ _ _
      (@All2_app _ _ _ _ _ _ _ (endpoint_parameters_at left) (endpoint_indices_at left))) in family_at.
    now injection family_at as <-. }
  exists (endpoint_context left), (endpoint_output left), (endpoint_output right), (endpoint_result left).
  repeat split; try solve [apply endpoint_context_at|apply endpoint_output_at|apply endpoint_result_at].
  now apply (compare_endpoint Γ ci p p' c c' mib idecl left right).
Qed.
Lemma empty_positivity_case_comparison : empty_case_comparison Σ ΣE.
Proof.
  apply empty_positivity_empty_case_comparison.
  intros Γ ci p p' c c' mib idecl left right same_context same_block same_component
    sorts instances arguments returns scrutinees.
  eapply compare_empty_case_endpoint_terms; eassumption.
Qed.

End EmptyCaseComparison.

Section ConversionPreservation.
Context {cf : checker_flags}.
Local Existing Instance empty_positivity_criterion.
Local Existing Instance AlwaysRejectGuard.always_reject_guard.

(** The translation preserves typed conversion with the same ambient context
    and common type translated on both sides. *)
Lemma empty_positivity_conversion Σ ΣE Γ ΓE t tE u uE A AE :
  PCUICTyping.wf_ext Σ ->
  PElimTyping.wf_ext pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses ΣE ->
  environment_translation Σ = Some ΣE ->
  translate_context translate_case reject_recursive_block reject_recursive_block ΣE Γ =
    Some ΓE ->
  translate_term translate_case reject_recursive_block reject_recursive_block ΣE t =
    Some tE ->
  translate_term translate_case reject_recursive_block reject_recursive_block ΣE u =
    Some uE ->
  translate_term translate_case reject_recursive_block reject_recursive_block ΣE A =
    Some AE ->
  PCUICCumulativitySpec.convSpec PCUICTyping.typing Σ Γ t u A ->
  PElimCumulativitySpec.convSpec empty_positivity_induction_hypotheses
    (PElimTyping.typing empty_positivity_induction_hypotheses)
    ΣE ΓE tE uE AE.
Proof.
  intros source_formed target_formed environment_at context_at left_at right_at type_at compared.
  pose proof (empty_positivity_typing_comparison Σ ΣE source_formed target_formed environment_at
    (empty_positivity_empty_case_typing Σ ΣE source_formed target_formed environment_at)
    (empty_positivity_case_comparison Σ ΣE source_formed target_formed environment_at))
    as [_ translate_comparison].
  eapply translated_comparison_at_terms; [exact context_at|exact left_at|exact right_at|exact type_at|].
  exact (translate_comparison _ _ _ _ compared).
Qed.

(** Preserve local typing using the bounded typing and comparison induction. *)
Lemma empty_positivity_local_typing Σ ΣE :
  PCUICTyping.wf_ext Σ ->
  PElimTyping.wf_ext pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses ΣE ->
  environment_translation Σ = Some ΣE ->
  empty_positivity_case_typing Σ ΣE ->
  forall Γ t A, PCUICTyping.typing Σ Γ t A ->
    translated_typing empty_positivity_induction_hypotheses
      translate_case reject_recursive_block reject_recursive_block ΣE Γ t A.
Proof.
  intros source_formed target_formed environment_at case_typing.
  exact (empty_positivity_typing_comparison Σ ΣE source_formed target_formed environment_at
    case_typing (empty_positivity_case_comparison Σ ΣE source_formed target_formed environment_at)).1.
Qed.

(** Assemble the typing specification from the proved typing and comparison rules. *)
Definition empty_positivity_pcuic_to_pelim_from_case_typing :
  (forall Σ ΣE,
    PCUICTyping.wf_ext Σ ->
    PElimTyping.wf_ext pelim_empty_positivity_criterion
      empty_positivity_induction_hypotheses ΣE ->
    environment_translation Σ = Some ΣE ->
    empty_positivity_case_typing Σ ΣE) ->
  @PCUICToPElimSpecification cf empty_positivity_criterion
    AlwaysRejectGuard.always_reject_guard pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses environment_translation
    (fun _ => translate_term translate_case reject_recursive_block reject_recursive_block).
Proof.
  intro case_typing.
  assert (local_typing : forall Σ ΣE,
    PCUICTyping.wf_ext Σ ->
    PElimTyping.wf_ext pelim_empty_positivity_criterion
      empty_positivity_induction_hypotheses ΣE ->
    environment_translation Σ = Some ΣE ->
    forall Γ t A, PCUICTyping.typing Σ Γ t A ->
    translated_typing empty_positivity_induction_hypotheses
      translate_case reject_recursive_block reject_recursive_block ΣE Γ t A).
  { intros Σ ΣE source_formed target_formed environment_at.
    exact (empty_positivity_local_typing Σ ΣE source_formed target_formed environment_at
      (case_typing Σ ΣE source_formed target_formed environment_at)). }
  constructor. intros Σ source_formed.
  destruct (empty_positivity_environment_formation local_typing Σ source_formed)
    as [ΣE [environment_at target_formed]].
  exists ΣE. split; [exact environment_at|]. split; [exact target_formed|].
  exact (local_typing Σ ΣE source_formed target_formed environment_at).
Defined.

(** The constructor-free PCUIC to PElim translation preserves typing. *)
Definition empty_positivity_pcuic_to_pelim_correct :
  @PCUICToPElimSpecification cf empty_positivity_criterion
    AlwaysRejectGuard.always_reject_guard pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses environment_translation
    (fun _ => translate_term translate_case reject_recursive_block reject_recursive_block) :=
  empty_positivity_pcuic_to_pelim_from_case_typing empty_positivity_empty_case_typing.

End ConversionPreservation.
