(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PElim Require Import PElimTyping.
From MetaRocq.PCUIC Require PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICClosed PCUICClosedTyp PCUICCases.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import
  EmptyPositivityEliminators EmptyPositivityPElimToPCUIC.
From MetaRocq.PElim Require Import PElimEliminators.
From MetaRocq.Recursion.Translation Require Import PElimToPCUIC.
From MetaRocq.PCUIC Require Import PCUICUnivSubstitutionConv.
From MetaRocq.Recursion.Specification Require Import PElimToPCUICSpecification.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICConstructorObserver.
From MetaRocq.PCUIC Require Import PCUICAnnotatedBeta PCUICAnnotatedSpine
  PCUICCaseInstantiation PCUICContextSubst PCUICCtxInst PCUICIrrelevantIota
  PCUICTelescopeWf PCUICEquality PCUICRenameTyp PCUICWeakeningTyp
  PCUICGlobalEnv PCUICConversionBoundary PCUICLiftSubst PCUICAstUtils PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICUnivSubst.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningConv PCUICContextSelfInstantiation
  PCUICBranchInstantiation PCUICAnnotatedTypingBoundary PCUICCumulativitySpec
  PCUICSubstCongr PCUICContextConversionTyp PCUICAnnotatedSmash PCUICSigmaCalculus
  PCUICInstDef PCUICInstConv PCUICProofSubstitution PCUICAlphaCase.
From MetaRocq.PCUIC Require Import PCUICPositivitySpecification.
From MetaRocq.PCUIC Require Import PCUICAlphaCase.
From MetaRocq.Recursion.Translation Require Import PElimToPCUICLemmas
  PElimToPCUICCorrect.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import
  EmptyPositivity.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import
  EmptyPositivityEliminatorLemmas EmptyPositivityPElimToPCUICLemmas.

From MetaRocq.Utils Require Import monad_utils.
Import MRMonadNotation.
Local Open Scope monad_scope.

#[local] Existing Instance empty_positivity_criterion.

(** The canonical source rule translates to the same lifted return comparison
    on the empty PCUIC match. *)
Lemma empty_translation_motive_up {cf : checker_flags}
    {gc : PCUICGuard.GuardChecker} {guard_correct : @GuardCheckerCorrect cf gc}
    Σ ΣP ΓP ind u s s' mib idecl names return_type params indices scrutinee tP uP TP :
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_empty_eliminator Σ ΣP ->
  PElimLookup.declared_inductive Σ.1 ind mib idecl ->
  mib.(PElimEnvironment.ind_bodies) = [idecl] ->
  #|params| = PElimEnvironment.context_assumptions mib.(PElimEnvironment.ind_params) ->
  #|indices| = PElimEnvironment.context_assumptions idecl.(PElimEnvironment.ind_indices) ->
  #|names| = #|motive_arguments ind mib idecl u params| ->
  PElimLookup.wf_sort Σ s' ->
  leq_sort (PElimLookup.global_ext_constraints Σ) s s' ->
  translate_term translate_empty_eliminator ΣP
    (empty_case_application ind mib idecl u s' names params indices
      (PElimAst.tUp s s' return_type) scrutinee) = Some tP ->
  translate_term translate_empty_eliminator ΣP
    (empty_case_application ind mib idecl u s names params indices return_type scrutinee) = Some uP ->
  PCUICTyping.typing ΣP ΓP tP TP ->
  PCUICTyping.typing ΣP ΓP uP TP ->
  PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP ΓP tP uP TP.
Proof.
  intros formed agreement [declared selected] singleton param_count index_count names_count
    sorted leq raised_at lower_at raised_typed lower_typed.
  destruct (translation_declared_minductive translate_empty_eliminator _ _ _ _ agreement declared)
    as [mibP [declaredP block]].
  pose proof (translation_block_signatures translate_empty_eliminator _ _ _ _ block) as signatures.
  destruct (All2_nth_error_Some ind.(inductive_ind) idecl signatures selected)
    as [ideclP [selectedP signature]].
  destruct signature as [index_ctx [_ [sort_eq [_ relevance_eq]]]].
  destruct (translation_block_parameters translate_empty_eliminator _ _ _ _ block)
    as [param_ctx _].
  assert (target_singleton : mibP.(PCUICEnvironment.ind_bodies) = [ideclP]).
  { pose proof signatures as counts. apply All2_length in counts. rw singleton in counts.
    assert (focus : ind.(inductive_ind) = 0).
    { rw singleton in selected. now destruct ind.(inductive_ind) as [|[|i]]. }
    destruct mibP.(PCUICEnvironment.ind_bodies) as [|head [|other tail]] eqn:bodies;
      try discriminate counts.
    rw focus in selectedP. cbn in selectedP. now injection selectedP as ->. }
  pose proof (PCUICLookup.declared_inductive_lookup_gen
    (declared_inductive_to_gen (wfΣ := formed.1) (conj declaredP selectedP))) as found.
  pose (closed := fun ind' u' s0 body =>
    EmptySignatureClosed.target_expansion_closed ΣP ind' u' s0 body formed).
  destruct (EmptySignatureTranslation.empty_case_application_translation ΣP closed
    ind mib mibP idecl ideclP u s names params indices return_type scrutinee uP
    singleton param_ctx index_ctx sort_eq relevance_eq signatures param_count index_count
    names_count lower_at) as
    (paramsP & indicesP & returnP & scrutineeP & namedP & headP &
     params_at & indices_at & return_at & scrutinee_at & named_eq & _ & names_countP & expanded & ->).
  destruct (EmptySignatureTranslation.empty_case_application_translation ΣP closed
    ind mib mibP idecl ideclP u s' names params indices (PElimAst.tUp s s' return_type) scrutinee tP
    singleton param_ctx index_ctx sort_eq relevance_eq signatures param_count index_count
    names_count raised_at) as
    (paramsP' & indicesP' & returnP' & scrutineeP' & namedP' & headP' &
      params_at' & indices_at' & return_at' & scrutinee_at' & named_eq' & _ & _ & expanded' & ->).
  rw params_at in params_at'. injection params_at' as <-.
  rw indices_at in indices_at'. injection indices_at' as <-.
  rw scrutinee_at in scrutinee_at'. injection scrutinee_at' as <-.
  cbn [translate_term] in return_at'. rw return_at in return_at'.
  cbn [bind option_monad] in return_at'. injection return_at' as <-.
  rewrite named_eq in lower_typed |- *.
  rewrite named_eq' in raised_typed |- *.
  assert (target_param_count : #|paramsP| = context_assumptions mibP.(PCUICEnvironment.ind_params)).
  { pose proof (map_option_out_length _ _ params_at) as size. rw length_map in size.
    rw -size param_count.
    exact (translate_context_assumptions _ _ _ _ param_ctx). }
  assert (target_index_count : #|indicesP| = context_assumptions ideclP.(PCUICEnvironment.ind_indices)).
  { pose proof (map_option_out_length _ _ indices_at) as size. rw length_map in size.
    rw -size index_count.
    exact (translate_context_assumptions _ _ _ _ index_ctx). }
  eapply (EmptyExpansionComparison.target_empty_application_motive_up (wfΣ := formed.1)
    ΓP ind mibP ideclP u s s' names paramsP indicesP returnP scrutineeP headP headP' TP);
    try eassumption.
  - eapply translation_wf_sort; eassumption.
  - rw -(translation_universe_constraints _ _ _ agreement). exact leq.
Qed.

(** The implementation-dependent translation obligations hold for any correct
    target guard, using its PCUIC typing metatheory directly. *)
Definition empty_positivity_pelim_to_pcuic_intermediate {cf : checker_flags}
    {gc : PCUICGuard.GuardChecker} {guard_correct : @GuardCheckerCorrect cf gc} :
  @PElimToPCUICIntermediateSpecification cf
    pelim_empty_positivity_criterion empty_positivity_criterion gc
    empty_positivity_induction_hypotheses translate_empty_eliminator.
Proof.
  constructor.
  - intros Σ ind u s body formed generated.
    exact (EmptySignatureClosed.target_expansion_closed Σ ind u s body formed generated).
  - intros Σ Σ' ind u s body formed formed' extension generated.
    pose proof generated as shape. unfold translate_empty_eliminator in shape.
    destruct (PCUICLookup.lookup_inductive Σ.1 ind) as [[mib idecl]|] eqn:found;
      [|discriminate].
    assert (fresh : NoDup (map fst Σ'.1.(PCUICEnvironment.declarations))).
    { eapply PCUICGlobalMaps.NoDup_on_global_decls. exact formed'.1.2. }
    rw -(EmptyEliminatorLemmas.target_expansion_extends
      Σ Σ' ind u s mib idecl fresh extension found).
    exact generated.
  - exact EmptyExpansionUniverses.target_expansion_universes.
  - intros Σ ΣP Γ ΓP ind u s mib idecl T TP q source_formed target_formed
      agreement context_translated declared instance sorted allowed generated translated typed.
    eapply empty_eliminator_translation_typing; [exact source_formed.1|..]; eassumption.
  - exact EmptyExpansionComparison.target_expansion_congruent.
  - intros Σ ΣP Γ ΓP ind u s s' mib idecl names return_type params indices scrutinee T tP uP TP
      _ target_formed agreement _ declared singleton _ _ param_count index_count names_count
      sorted leq raised lower _ raised_typed lower_typed.
    eapply empty_translation_motive_up; eassumption.
  - intros Σ ΣP kn mib mibP _ _ _ block positive.
    exact (empty_translation_positive_inductive _ _ _ _ _ block positive).
  - intros Σ ΣP kn mib mibP source_formed target_formed translated.
    exact (empty_translation_variance _ _ _ _ _ _ source_formed translated).
Defined.

(** Empty-head congruence and ordinary conversion rules are transported by the
    joint induction. Both sides of the proof are derived without an oracle. *)
Lemma empty_translation_preserves_conversion {cf : checker_flags}
    {gc : PCUICGuard.GuardChecker} {guard_correct : @GuardCheckerCorrect cf gc} :
  @translation_preserves_conversion cf
    pelim_empty_positivity_criterion empty_positivity_criterion gc
    empty_positivity_induction_hypotheses
    translate_empty_eliminator.
Proof.
  unfold translation_preserves_conversion.
  intros Σ ΣP Γ ΓP t tP u uP A AP source_formed target_formed agreement
    context_translated left_translated right_translated type_translated compared.
  eapply translation_conversion_empty_inductives with
    (intermediate := empty_positivity_pelim_to_pcuic_intermediate); try eassumption.
  intros ind mib idecl declared.
  eapply source_declared_component_empty; eassumption.
Qed.

(** Local preservation is the typing projection of the same joint induction. *)
Lemma empty_translation_local_typing {cf : checker_flags}
    {gc : PCUICGuard.GuardChecker} {guard_correct : @GuardCheckerCorrect cf gc} Σ ΣP :
  PElimTyping.wf_ext pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses Σ ->
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_empty_eliminator Σ ΣP ->
  forall Γ t A,
    PElimTyping.typing empty_positivity_induction_hypotheses
      Σ Γ t A ->
    translated_typing translate_empty_eliminator ΣP Γ t A.
Proof.
  intros source_formed target_formed agreement Γ t A typed.
  eapply translation_typing_empty_inductives with
    (intermediate := empty_positivity_pelim_to_pcuic_intermediate).
  - exact source_formed.
  - exact target_formed.
  - exact agreement.
  - intros ind mib idecl declared. eapply source_declared_component_empty; eassumption.
  - exact typed.
Qed.


Module EmptyInductiveTranslation.
Section Formation.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}
  {guard_correct : @GuardCheckerCorrect cf gc}.
Context (Σ : PElimEnvironment.global_env_ext) (ΣP : PCUICEnvironment.global_env_ext).
Context (source_formed : PElimTyping.wf_ext pelim_empty_positivity_criterion
  empty_positivity_induction_hypotheses Σ).
Context (target_formed : PCUICTyping.wf_ext ΣP).
Context (agreement : translation_environment_agreement translate_empty_eliminator Σ ΣP).

(** A source arity's sorting derivation yields its translated arity certificate
    in the empty context, with the same sort and relevance evidence. *)
Lemma arity_translates kn mib i component :
  PElimGlobalMaps.on_ind_body
    (PElimEnvTyping.lift_typing
      (PElimTyping.typing empty_positivity_induction_hypotheses))
    Σ kn mib i component ->
  ∑ arityP,
    translate_term translate_empty_eliminator ΣP component.(PElimEnvironment.ind_type) = Some arityP ×
    PCUICEnvTyping.lift_typing PCUICTyping.typing ΣP [] (TypRel arityP rel_of_Type).
Proof.
  intro checked.
  destruct (PElimGlobalMaps.onArity checked) as [_ [s [sorted relevance]]].
  pose proof (empty_translation_local_typing Σ ΣP source_formed target_formed agreement
    [] _ _ sorted) as translated.
  destruct (translated_sorting translate_empty_eliminator _ _ _ _ translated)
    as [ctxP [arityP [context_translation [arity_translation arity_sorted]]]].
  change (Some (@nil PCUICEnvironment.context_decl) = Some ctxP) in context_translation.
  injection context_translation as <-.
  exists arityP. split; [exact arity_translation|].
  split; [exact tt|]. exists s. split; assumption.
Qed.

(** Parameters are a source local-context certificate. Mapping its individual
    judgments through local preservation supplies the reusable context fold. *)
Lemma parameters_translate kn mib :
  PElimGlobalMaps.on_inductive
    (pc := pelim_empty_positivity_criterion)
    (PElimEnvTyping.lift_typing
      (PElimTyping.typing empty_positivity_induction_hypotheses))
    Σ kn mib ->
  ∑ paramsP,
    translate_context translate_empty_eliminator ΣP mib.(PElimEnvironment.ind_params) = Some paramsP ×
    PCUICEnvTyping.All_local_env
      (PCUICEnvTyping.lift_typing1 (PCUICTyping.typing ΣP)) paramsP.
Proof.
  intro checked.
  assert (parameters_conjoined : PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing_conj
      (PElimTyping.typing empty_positivity_induction_hypotheses Σ)
      (translated_typing translate_empty_eliminator ΣP)) mib.(PElimEnvironment.ind_params)).
  { eapply PElimEnvTyping.All_local_env_impl; [exact (PElimGlobalMaps.onParams checked)|].
    intros Γ judgment typed. eapply PElimEnvTyping.lift_typing_impl; [exact typed|].
    intros t A derivation. split; [exact derivation|].
    exact (empty_translation_local_typing Σ ΣP source_formed target_formed agreement
      Γ t A derivation). }
  exact (translation_local_context empty_positivity_induction_hypotheses
    translate_empty_eliminator Σ ΣP _ parameters_conjoined).
Qed.

(** The original arity is a fold over parameters and indices. Successful
    translation of that arity exposes both telescope traversals, so no new
    source weakening, universe-instantiation or telescope theorem is required. *)
Lemma block_translation_succeeds kn mib :
  PElimGlobalMaps.on_inductive
    (pc := pelim_empty_positivity_criterion)
    (PElimEnvTyping.lift_typing
      (PElimTyping.typing empty_positivity_induction_hypotheses))
    Σ kn mib ->
  ∑ mibP, translate_mutual_inductive_body translate_empty_eliminator ΣP kn mib = Some mibP.
Proof.
  intro checked.
  destruct (parameters_translate _ _ checked) as [paramsP [parameters parameters_typed]].
  apply translate_empty_block_succeeds.
  - now exists paramsP.
  - intros component member.
    apply In_nth_error in member as [i selected].
    pose proof (Alli_nth_error _ _ _ _ _ _ (PElimGlobalMaps.onInductives checked) selected)
      as component_formed. cbn [Nat.add] in component_formed.
    destruct (arity_translates _ _ _ _ component_formed) as [arityP [translated typed]].
    pose proof translated as unfolded_arity.
    rw (PElimGlobalMaps.ind_arity_eq component_formed) in unfolded_arity.
    destruct (translate_it_mkProd_or_LetIn_success_inv _ _ _ _ _ _ unfolded_arity)
      as [paramsP' [indices_typeP [_ translated_indices_type]]].
    destruct (translate_it_mkProd_or_LetIn_success_inv _ _ _ _ _ _ translated_indices_type)
      as [indicesP [sortP [translated_indices _]]].
    split; [now exists indicesP|]. split; [now exists arityP|]. split.
    + exact (formed_component_empty _ _ _ _ _ _ checked selected).
    + exact (formed_component_no_projections _ _ _ _ _ _ component_formed
        (formed_component_empty _ _ _ _ _ _ checked selected)).
Qed.

(** All target declaration fields are reconstructed from translated parameters,
    translated arity certificates and empty constructor/projection payloads. *)
Lemma empty_inductive_declaration kn mib :
  PElimGlobalMaps.on_inductive
    (pc := pelim_empty_positivity_criterion)
    (PElimEnvTyping.lift_typing
      (PElimTyping.typing empty_positivity_induction_hypotheses))
    Σ kn mib ->
  ∑ mibP,
    translate_mutual_inductive_body translate_empty_eliminator ΣP kn mib = Some mibP ×
    PCUICGlobalMaps.on_inductive
      (pc := empty_positivity_criterion)
      (PCUICEnvTyping.lift_typing PCUICTyping.typing) ΣP kn mibP.
Proof.
  intro checked.
  destruct (block_translation_succeeds _ _ checked) as [mibP translated].
  destruct (parameters_translate _ _ checked) as [paramsP [parameters parameters_typed]].
  pose proof (translation_block_parameters translate_empty_eliminator _ _ _ _ translated).1
    as target_parameters.
  rw parameters in target_parameters. injection target_parameters as params_equal.
  rw params_equal in parameters_typed.
  exists mibP. split; [exact translated|].
  eapply translation_empty_inductive; [exact checked|exact translated| |exact parameters_typed| | |].
  - intros i component selected.
    exact (formed_component_empty _ _ _ _ _ _ checked selected).
  - intros i componentP selectedP.
    pose proof (translation_block_signatures translate_empty_eliminator _ _ _ _ translated)
      as signatures.
    destruct (All2_nth_error_Some_r _ _ signatures selectedP)
      as [component [selected signature]].
    pose proof (Alli_nth_error _ _ _ _ _ _ (PElimGlobalMaps.onInductives checked) selected)
      as component_formed. cbn [Nat.add] in component_formed.
    destruct (arity_translates _ _ _ _ component_formed) as [arityP [arity_translation arity_typed]].
    destruct signature as [_ [translated_type _]].
    rw translated_type in arity_translation. injection arity_translation as <-. exact arity_typed.
  - exact (empty_translation_variance _ _ _ _ _ _ checked translated).
  - destruct (PElimGlobalMaps.on_inductive_positive checked) as [arities | positive].
    + left. exact (translation_block_arities translate_empty_eliminator
        ΣP kn mib mibP translated arities).
    + right. exact (empty_translation_positive_inductive _ _ _ _ _ translated positive).
Qed.

End Formation.
End EmptyInductiveTranslation.

Section EmptyEnvironmentFormation.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}
  {guard_correct : @GuardCheckerCorrect cf gc}.

(** A constant is translated at its own universe extension. Its source body
    and type provide exactly the local judgments needed by the generic
    declaration assembly; quotient-name certification is transported separately. *)
Lemma empty_constant_declaration Σ ΣP kn constant :
  PElimTyping.wf_ext pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses Σ ->
  @PCUICTyping.wf_ext empty_positivity_criterion cf gc ΣP ->
  translation_environment_agreement translate_empty_eliminator Σ ΣP ->
  PElimGlobalMaps.on_constant_decl
    (PElimEnvTyping.lift_typing
      (PElimTyping.typing empty_positivity_induction_hypotheses))
    Σ kn constant ->
  ∑ constantP,
    (DeclarationTranslation.translate_constant_body
      (fun _ => translate_term translate_empty_eliminator ΣP) constant = Some constantP) ×
    PCUICGlobalMaps.on_constant_decl
      (PCUICEnvTyping.lift_typing PCUICTyping.typing) ΣP kn constantP.
Proof.
  intros source_formed target_formed agreement [checked [quotient]].
  eapply translation_constant_formation.
  - exact agreement.
  - exact target_formed.
  - intros name equality.
    exact (empty_translation_no_quot_eq Σ.1 name source_formed.1 equality).
  - eapply PElimEnvTyping.lift_typing_impl; [exact checked|].
    intros t A typed. split; [exact typed|].
    exact (empty_translation_local_typing Σ ΣP source_formed target_formed agreement [] t A typed).
  - exact quotient.
Qed.

(** The two declaration cases use the same already translated prefix. Neither
    case assumes formation of the environment containing the new declaration. *)
Lemma empty_global_declaration Σ ΣP kn declaration :
  PElimTyping.wf_ext pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses Σ ->
  @PCUICTyping.wf_ext empty_positivity_criterion cf gc ΣP ->
  translation_environment_agreement translate_empty_eliminator Σ ΣP ->
  PElimGlobalMaps.on_global_decl
    (pc := pelim_empty_positivity_criterion)
    (PElimEnvTyping.lift_typing
      (PElimTyping.typing empty_positivity_induction_hypotheses))
    Σ kn declaration ->
  ∑ declarationP,
    (translate_global_decl translate_empty_eliminator ΣP kn declaration = Some declarationP) ×
    PCUICGlobalMaps.on_global_decl (pc := empty_positivity_criterion)
      (PCUICEnvTyping.lift_typing PCUICTyping.typing) ΣP kn declarationP.
Proof.
  intros source_formed target_formed agreement checked.
  destruct declaration as [constant|mib].
  - destruct (empty_constant_declaration _ _ _ _ source_formed target_formed agreement checked)
      as [constantP [translated formed]].
    exists (PCUICEnvironment.ConstantDecl constantP). split.
    + cbn [translate_global_decl]. now rewrite translated.
    + exact formed.
  - destruct (EmptyInductiveTranslation.empty_inductive_declaration
      Σ ΣP source_formed target_formed agreement kn mib checked)
      as [mibP [translated formed]].
    exists (PCUICEnvironment.InductiveDecl mibP). split.
    + cbn [translate_global_decl]. now rewrite translated.
    + exact formed.
Qed.

(** Translate declarations oldest first and preserve their formation. The
    coherence proof and the local declaration proofs discharge the generic
    environment induction independently. *)
Theorem empty_translation_environment_formation Σ :
  PElimTyping.wf_ext pelim_empty_positivity_criterion
    empty_positivity_induction_hypotheses Σ ->
  ∑ ΣP,
    (translate_environment translate_empty_eliminator Σ = Some ΣP) ×
    @PCUICTyping.wf_ext empty_positivity_criterion cf gc ΣP.
Proof.
  intros formed. eapply translation_environment_formation.
  - exact EmptyEnvironmentAgreement.environment_agreement.
  - exact empty_global_declaration.
  - exact formed.
Qed.

End EmptyEnvironmentFormation.


Section FinalAssembly.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}
  {guard_correct : @GuardCheckerCorrect cf gc}.

(** Local typing and global formation use the same correct target guard. *)
Definition empty_positivity_pelim_to_pcuic_specification :
  @PElimToPCUICSpecification cf pelim_empty_positivity_criterion
    empty_positivity_criterion gc
    empty_positivity_induction_hypotheses translate_empty_eliminator.
Proof.
  constructor. intros Σ source_formed.
  destruct (empty_translation_environment_formation Σ source_formed)
    as [ΣP [translated target_formed]].
  exists ΣP. split; [exact translated|]. split; [exact target_formed|].
  intros Γ t A typed.
  eapply empty_translation_local_typing; try eassumption.
  eapply EmptyEnvironmentAgreement.environment_agreement; eassumption.
Defined.

End FinalAssembly.
