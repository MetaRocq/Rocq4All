(* Distributed under the terms of the MIT license. *)
(** * Completeness of the neutral comparison step (head agreement), for any level

    [TemplateConversionAgreements.TemplateConversionHeadAgreement.template_head_agreement_step] and its
    dependencies (Agreement, CaseAgreement, GlobalAgreement,
    RecursiveAgreement, NeutralAgreement, Comparison) with the operations
    at the smaller budget abstracted, as in [TemplateConversionLevelNeutral]
    (whose extra clauses [level_neutral_shape] and [level_bare_heads] are
    used here too). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICUnivSubstitutionConv PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations TemplateMetadataCompleteness.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateMetadataCompletenessFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionInference
  TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateConversionSimulations.TemplateConversionTelescope
  TemplateConversionSimulationsFuel.TemplateConversionTelescope
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  TemplateConversionSimulationsFuel.TemplateConversionGlobalSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulationsFuel.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateMetadataCompletenessFuel TemplateConversionFoundations.TemplateConversionVariables
  TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionBlock
  TemplateConversionFoundationsFuel.TemplateConversionBlock
  TemplateConversionFoundations.TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require TemplateConversionSimulations TemplateConversionFoundations
  TemplateElaborationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete
  TemplateConversionAgreements.
From MetaRocq.LazyLegacy Require TemplateConversionSimulationsFuel TemplateConversionFoundationsFuel
  TemplateConversionAgreementsFuel.
Import TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  TemplateConversionFoundationsFuel.TemplateConversionCorrectness TemplateElaborationCompleteness
  PCUICConversionCongruence PCUICSafeConversionComplete
  TemplateConversionAgreements.TemplateConversionCaseTelescope
  TemplateConversionAgreementsFuel.TemplateConversionCaseTelescope
  TemplateConversionAgreements.TemplateConversionArgumentTypes
  TemplateConversionAgreementsFuel.TemplateConversionArgumentTypes.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require TemplateConversionAgreements TemplateConversionSimulations.
From MetaRocq.LazyLegacy Require TemplateConversionAgreementsFuel TemplateConversionSimulationsFuel.
Import TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionSimulations.TemplateConversionReadiness
  TemplateConversionSimulationsFuel.TemplateConversionReadiness
  TemplateConversionAgreements.TemplateConversionGlobalPositive
  TemplateConversionAgreementsFuel.TemplateConversionGlobalPositive
  TemplateConversionAgreements.TemplateConversionRecursivePositive
  TemplateConversionAgreementsFuel.TemplateConversionRecursivePositive
  TemplateConversionAgreements.TemplateConversionCasePositive
  TemplateConversionAgreementsFuel.TemplateConversionCasePositive
  TemplateConversionAgreements.TemplateConversionAgreement
  TemplateConversionAgreementsFuel.TemplateConversionAgreement
  TemplateConversionAgreements.TemplateConversionGlobalAgreement
  TemplateConversionAgreementsFuel.TemplateConversionGlobalAgreement
  TemplateConversionAgreements.TemplateConversionHeadAgreement
  TemplateConversionAgreementsFuel.TemplateConversionHeadAgreement.
From MetaRocq.PCUIC Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonSteps.
From MetaRocq.LazyLegacy Require Import TemplateConversionLevel TemplateConversionLevelSpec
  TemplateConversionEngine TemplateConversionLevelNeutral.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Section LevelHeadAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations) (n : nat).
Variables (head infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (worker : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation compare := (template_compare_with n worker).
Local Abbreviation next := (template_compare_neutral_level declarations universes n head infer sort_of worker neutral).
Hypothesis regular : level_compare_regular compare.
Hypothesis heads : level_heads Σ head.
Hypothesis readers : level_readers Σ infer.
Hypothesis sorts : level_sorts Σ sort_of.
Hypothesis complete : level_complete Σ compare.
Hypothesis terms : level_terms Σ compare.
Hypothesis types : level_types Σ compare.
Hypothesis neutrals : level_neutrals Σ neutral.
Hypothesis head_complete : level_head_complete Σ neutral.
Hypothesis shape : level_neutral_shape Σ neutral.
Hypothesis bare : level_bare_heads declarations infer.
Let sound := terms.
Let terms_sound := terms.
Let types_sound := types.
Let neutral_sound := neutrals.

Lemma neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B -> template_head_ready (trans t) -> template_head_ready (trans u) ->
 declarative_neutral_agree Σ Γ t u ->
 neutral (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.
Proof.
 intros Γ' t' u' A' B' b typed_t typed_u ready_t ready_u related read.
 exact (head_complete _ _ _ _ _ _ typed_t typed_u ready_t ready_u (tdha_neutral Σ Γ' t' u' related) read).
Qed.

Lemma lv_bare_inductive Γ ind u md id raw
 (declared : declared_inductive Σ ind md id)
 (read : infer (trans_local Γ) (Ast.tInd ind u) = Some raw) :
 raw = trans (subst_instance u id.(ind_type)).
Proof.
 destruct (bare (trans_local Γ) (Ast.tInd ind u)) as [none|same]; [rw none in read; discriminate|].
 rw same in read.
 assert (computed : template_infer_step declarations (fun _ _ => None) (fun _ _ => None) (fun _ _ => None)
   (trans_local Γ) (Ast.tInd ind u) = Some (trans (subst_instance u id.(ind_type))))
   by exact (template_infer_bare_inductive wfΣ translated universes 0 Γ ind u md id declared
     (template_infer_step_ind_found (declarations := declarations) (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) (trans_local Γ) ind u ltac:(intros none; rw none in read; discriminate))).
 rw computed in read. now injection read.
Qed.

Lemma lv_bare_constructor Γ ind k u md id cd raw
 (declared : declared_constructor Σ (ind,k) md id cd)
 (consistent : consistent_instance_ext Σ md.(ind_universes) u)
 (read : infer (trans_local Γ) (Ast.tConstruct ind k u) = Some raw) :
 raw = trans (subst_instance u cd.(cstr_type)).
Proof.
 destruct (bare (trans_local Γ) (Ast.tConstruct ind k u)) as [none|same]; [rw none in read; discriminate|].
 rw same in read.
 assert (computed : template_infer_step declarations (fun _ _ => None) (fun _ _ => None) (fun _ _ => None)
   (trans_local Γ) (Ast.tConstruct ind k u) = Some (trans (subst_instance u cd.(cstr_type))))
   by exact (template_infer_constructor_type wfΣ translated universes 0 Γ ind k u md id cd declared consistent).
 rw computed in read. now injection read.
Qed.

(** Comparison.v *)
Theorem template_lv_compare_recursive_agreement_correct {Γ} is_cofix ds es k l
  (blocks : forall b,
    template_compare_recursive_block compare (trans_local Γ)
      (map template_erased_definition ds) (map template_erased_definition es) = Some b ->
    (b = true <-> ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ ds es ∥)) :
  forall b,
  next (trans_local Γ)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) = Some b ->
  (b = true <-> ∥ declarative_neutral_agree Σ Γ (template_recursive_source is_cofix ds k)
    (template_recursive_source is_cofix es l) ∥).
Proof.
  intros b.
  assert (step : next (trans_local Γ)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) =
    if TemplateSyntacticComparison.template_syntax_equal (S n)
    (trans (template_recursive_source is_cofix ds k)) (trans (template_recursive_source is_cofix es l))
    then Some true else if Nat.eqb k l then
      template_compare_recursive_block compare (trans_local Γ)
        (map template_erased_definition ds) (map template_erased_definition es)
    else Some false).
  { destruct is_cofix; reflexivity. }
  rw step.
  destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
    (trans (template_recursive_source is_cofix ds k)) (trans (template_recursive_source is_cofix es l))) eqn:syntactic.
  - intro computed. injection computed as <-. split; [intro accepted|intros; reflexivity].
    assert (fields : k = l /\ forallb2 (template_definition_syntax n)
      (map template_erased_definition ds) (map template_erased_definition es) = true).
    { apply (template_recursive_syntax_components n is_cofix).
      destruct is_cofix; exact syntactic. }
    apply (proj2 (template_recursive_agreement_iff is_cofix ds es k l)).
    split; [exact (proj1 fields)|].
    refine ((proj1 (blocks true _)) eq_refl).
    apply template_compare_block_syntactic. exact (proj2 fields).

  - destruct (Nat.eqb k l) eqn:indices.
    + apply Nat.eqb_eq in indices. intro computed.
      pose proof (compared := blocks b computed). split.
      * intro accepted. apply (proj2 (template_recursive_agreement_iff is_cofix ds es k l)).
        exact (conj indices ((proj1 compared) accepted)).
      * intro agreed. apply (proj2 compared).
        exact (proj2 ((proj1 (template_recursive_agreement_iff is_cofix ds es k l)) agreed)).
    + intro computed. injection computed as <-. split; [discriminate|].
      intro agreed. pose proof (same := proj1 ((proj1 (template_recursive_agreement_iff is_cofix ds es k l)) agreed)).
      subst l. now rw Nat.eqb_refl in indices.
Qed.


Theorem template_lv_compare_recursive_correct {Γ ds es k l T U} is_cofix
  (left : ∥ typing Σ Γ (template_recursive_source is_cofix ds k) T ∥)
  (right : ∥ typing Σ Γ (template_recursive_source is_cofix es l) U ∥)
  (types_correct : forall n d e, nth_error ds n = Some d -> nth_error es n = Some e -> forall b,
    template_compare_types compare (trans_local Γ) (trans d.(dtype)) (trans e.(dtype)) = Some b ->
    template_verdict Σ Γ (tSort d.(dsort)) d.(dtype) e.(dtype) b)
  (bodies_correct : forall n d e, nth_error ds n = Some d -> nth_error es n = Some e ->
    ∥ typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ∥ -> forall b,
    compare (trans_local (Γ ,,, fix_context ds)) (trans (lift0 #|fix_context ds| d.(dtype)))
      (template_relevance_sort d.(dname).(binder_relevance)) (trans d.(dbody)) (trans e.(dbody)) = Some b ->
    template_verdict Σ (Γ ,,, fix_context ds) (lift0 #|fix_context ds| d.(dtype)) d.(dbody) e.(dbody) b) :
  forall b,
  next (trans_local Γ)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) = Some b ->
  (b = true <-> ∥ declarative_neutral_agree Σ Γ (template_recursive_source is_cofix ds k)
    (template_recursive_source is_cofix es l) ∥).
Proof.
  assert (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
  { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) left)|exact (fix_block_context_wf (sq wfΣ) left)]. }
  assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) left)|exact (fix_block_data (sq wfΣ) left)]. }
  assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) right)|exact (fix_block_data (sq wfΣ) right)]. }
  assert (context_trans : trans_local (Γ ,,, fix_context ds) =
    template_fix_context (map template_erased_definition ds) ++ trans_local Γ).
  { change (map trans_decl (fix_context ds ++ Γ) =
      template_fix_context (map template_erased_definition ds) ++ trans_local Γ). rw map_app.
    change (trans_local (fix_context ds) ++ trans_local Γ =
      template_fix_context (map template_erased_definition ds) ++ trans_local Γ). now rw trans_fix_context. }
  apply template_lv_compare_recursive_agreement_correct.
  intros b computed.
  refine (template_compare_block_correct wfΣ hInj hNorm _ _ left_context
    (map_squash fst left_data) (map_squash fst right_data)
    (map_squash snd left_data) (map_squash snd right_data) types_correct _ computed).
  intros i d e at_left at_right typed b0 successful.
  apply (bodies_correct i d e at_left at_right typed b0).
  rw context_trans trans_lift fix_context_length. rw length_map in successful. exact successful.
Qed.

(** Agreement.v *)
Theorem template_lv_neutral_spines_agree {Γ f g args other T U answer}
 (left : typing Σ Γ (mkApps f args) T) (right : typing Σ Γ (mkApps g other) U)
 (left_head : isApp f = false) (right_head : isApp g = false)
 (left_nonempty : args <> []) (right_nonempty : other <> [])
 (left_ready : template_head_ready (trans (mkApps f args)))
 (right_ready : template_head_ready (trans (mkApps g other)))
 (agreement : declarative_neutral_agree Σ Γ (mkApps f args) (mkApps g other))
 (computed : next (trans_local Γ)
   (trans (mkApps f args)) (trans (mkApps g other)) = Some answer) : answer = true.
Proof.
 pose proof (left_prefix := template_application_spine_no_prefix wfΣ hInj left_nonempty left).
 pose proof (right_prefix := template_application_spine_no_prefix wfΣ hInj right_nonempty right).
 pose proof (left_erased := template_trans_application_spine f args left_head left_prefix left_nonempty).
 pose proof (right_erased := template_trans_application_spine g other right_head right_prefix right_nonempty).
 pose proof (decomposed := declarative_agreement_decompose_app_rec agreement [] [] All2_nil).
 change (declarative_neutral_agree Σ Γ (decompose_app (mkApps f args)).1
   (decompose_app (mkApps g other)).1 *
   All2 (spine_entry_declarative_agreement Σ Γ) (decompose_app (mkApps f args)).2
     (decompose_app (mkApps g other)).2) in decomposed.
 rw (decompose_app_mkApps f args ltac:(now rw left_head))
   (decompose_app_mkApps g other ltac:(now rw right_head)) in decomposed.
 pose proof (argument_agreements := All2_map_inv
   (observer_declarative_spine_arguments left_head right_head agreement)).
 rw left_erased right_erased template_neutral_level_application in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tApp (trans f) (map (fun a => trans a.(aa_arg)) args))
   (Ast.tApp (trans g) (map (fun a => trans a.(aa_arg)) other))) eqn:shortcut.
 - now injection computed.
 - destruct (neutral (trans_local Γ) (trans f) (trans g))
     as [accepted|] eqn:compared_heads; [|discriminate].
   destruct (template_mkApps_components_typed left) as [[F f_typed] _].
   destruct (template_mkApps_components_typed right) as [[G g_typed] _].
   rw left_erased in left_ready. rw right_erased in right_ready.
   pose proof (yes := neutral_complete _ _ _ _ _ _ f_typed g_typed
     (proj1 (proj2 (proj2 left_ready))) (proj1 (proj2 (proj2 right_ready))) decomposed.1 compared_heads).
   subst accepted.
   destruct (infer (trans_local Γ) (trans f)) as [rawC|] eqn:read_head; [|discriminate].
   destruct (neutral_sound _ _ _ _ _ f_typed g_typed
     (proj1 (proj2 (proj2 left_ready))) (proj1 (proj2 (proj2 right_ready))) compared_heads) as [agreed].
   destruct (readers _ _ _ _ f_typed read_head) as [[C [erasedC inferredC]]].
   rw -erasedC in computed.
   exact (template_compare_argument_spine_agrees wfΣ hInj head compare heads
     (fun Γ A s r t u answer sorted same lt ut cv c => complete Γ A s t u answer sorted lt ut cv
       (eq_trans (proj1 regular _ _ _ _ _ _ (eq_sym same)) c)) args
     Γ f g other T U C answer left right inferredC (conv_retarget (wfΣ := wfΣ) agreed inferredC)
     argument_agreements computed).
Qed.


Theorem template_lv_neutral_source_applications_agree {Γ t u T U answer}
 (left : typing Σ Γ t T) (right : typing Σ Γ u U)
 (left_app : isApp t = true) (right_app : isApp u = true)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (agreement : declarative_neutral_agree Σ Γ t u)
 (computed : next (trans_local Γ)
   (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (decompose_app t) as [f args] eqn:decomposed.
 destruct (decompose_app u) as [g other] eqn:decomposed'.
 pose proof (left_head := decompose_app_notApp _ _ _ decomposed).
 pose proof (right_head := decompose_app_notApp _ _ _ decomposed').
 pose proof (left_rebuilt := decompose_app_inv decomposed).
 pose proof (right_rebuilt := decompose_app_inv decomposed').
 assert (left_nonempty : args <> []).
 { intro empty. rw left_rebuilt empty /= in left_app. congruence. }
 assert (right_nonempty : other <> []).
 { intro empty. rw right_rebuilt empty /= in right_app. congruence. }
 rw left_rebuilt right_rebuilt in computed, left_ready, right_ready, agreement.
 rw left_rebuilt in left. rw right_rebuilt in right.
 exact (template_lv_neutral_spines_agree left right left_head right_head left_nonempty right_nonempty
   left_ready right_ready agreement computed).
Qed.

Theorem template_lv_neutral_projections_agree {Γ p q u v pars other s r c d T U answer}
 (left : typing Σ Γ (tProj p u pars s c) T) (right : typing Σ Γ (tProj q v other r d) U)
 (left_ready : template_head_ready (trans (tProj p u pars s c)))
 (right_ready : template_head_ready (trans (tProj q v other r d)))
 (agreement : declarative_neutral_agree Σ Γ (tProj p u pars s c) (tProj q v other r d))
 (computed : next (trans_local Γ)
   (trans (tProj p u pars s c)) (trans (tProj q v other r d)) = Some answer) : answer = true.
Proof.
 depelim agreement.
 change ((if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tProj p (trans c)) (Ast.tProj p (trans d)) then Some true else
   if eqb p p then neutral (trans_local Γ) (trans c) (trans d)
   else Some false) = Some answer) in computed.
 rw ReflectEq.eqb_refl in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tProj p (trans c)) (Ast.tProj p (trans d))) eqn:shortcut.
 - now injection computed.
 - destruct (inversion_tProj left) as [md [id [cd [pd [declared [cu [typed_c rest]]]]]]].
   destruct (inversion_tProj right) as [md' [id' [cd' [pd' [declared' [cv [typed_d rest']]]]]]].
   eapply (neutral_complete _ _ _ _ _ _ typed_c typed_d left_ready right_ready); eassumption.
Qed.

(** CaseAgreement.v *)
Theorem template_lv_case_branches_at_agree {Γ ci md id p c brs T rawmd rawid brs' typs answer}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (agreement : cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs brs' typs)
 (computed : template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid
   (template_erased_predicate p) 0 (map template_erased_branch brs) (map template_erased_branch brs') = Some answer) :
 answer = true.
Proof.
 destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
 destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
 pose proof (relevant := template_case_branch_relevance side).
 assert (walk : forall k ctors bs bs' typs answer,
   All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k ctors bs ->
   cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p bs bs' typs ->
   template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
     k (map template_erased_branch bs) (map template_erased_branch bs') = Some answer -> answer = true).
 { intros k ctors bs bs' result_types result_answer jl.
   induction jl as [|k cd br ctors bs judge tail ih] in bs', result_types, result_answer |- *; intros related checked.
   - depelim related. now injection checked.
   - depelim related. destruct judge as [hd jleft].
     cbn [map template_compare_case_branches_at] in checked.
     rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 hd) in checked.
     cbn in checked.
     change (map decl_name (bcontext br)) with (Ast.bcontext (template_erased_branch br)) in checked.
     rw (template_case_branch_application wfΣ hd side block body jleft.1) in checked.
     destruct (template_context_names _ _) as [names|]; [|discriminate].
     change (Ast.bbody (template_erased_branch br)) with (trans br.(bbody)) in checked.
     change (Ast.bbody (template_erased_branch y)) with (trans y.(bbody)) in checked.
     destruct (compare _ _ _ (trans br.(bbody)) (trans y.(bbody))) as [accepted|] eqn:compared; [|discriminate].
     rw (proj1 regular _ _ _ _ _ _ relevant) in compared.
     assert (context_trans : trans_local (Γ ,,, inst_case_branch_context p br) =
       trans_local (inst_case_branch_context p br) ++ trans_local Γ) by apply map_app.
     rw -context_trans in compared.
     assert (left_context : (case_branch_type ci.(ci_ind) md id p br
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).1 = inst_case_branch_context p br).
     { change (case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd = inst_case_branch_context p br).
       exact (case_branch_context_eq jleft.1). }
     lazymatch goal with entry : cumul_branch _ _ _ _ _ _ |- _ =>
       pose proof (converted := entry.2) end.
     cbn beta in converted. rw -left_context in converted compared.
     pose proof (retargeted := conv_retarget (wfΣ := wfΣ) converted jleft.2.2.1).
     pose proof (typed_bodies := cumul_typing wfΣ _ Conv _ _ _ retargeted).
     pose proof (yes := complete _ _ _ _ _ _ jleft.2.2.2 typed_bodies.1 typed_bodies.2 retargeted compared).
     subst accepted. exact (ih _ _ _ related checked). }
 exact (walk _ _ _ _ _ _ judges agreement computed).
Qed.

Theorem template_lv_neutral_case_components_agree {Γ ci p p' c c' brs brs' T U md id typs indices answer}
 (left : typing Σ Γ (tCase ci p c brs) T) (right : typing Σ Γ (tCase ci p' c' brs') U)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (predicate : cumul_predicate (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
   (compare_universe Σ Conv) Γ p p' (List.rev (ind_telescope md id p.(puinst))) p.(psort))
 (scrutinees : cumulSpec0 typing Σ Γ Conv c c'
   (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
 (branches : cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs brs' typs)
 (computed : next (trans_local Γ)
   (trans (tCase ci p c brs)) (trans (tCase ci p' c' brs')) = Some answer) : answer = true.
Proof.
 change (next (trans_local Γ)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci (template_erased_predicate p') (trans c') (map template_erased_branch brs')) = Some answer) in computed.
 rw template_neutral_level_case in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci (template_erased_predicate p') (trans c') (map template_erased_branch brs'))) eqn:shortcut.
 - now injection computed.
 - unfold template_compare_case_step in computed. rw ReflectEq.eqb_refl in computed.
   destruct (StagedAgree.agree_declared_inductive_sum wfΣ translated declared)
     as [[rawmd [rawid [[block body] lookup]]]|pending];
     [|rw (StagedAgree.pending_inductive_none pending) in computed; discriminate computed].
   rw lookup in computed.
   change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))) in computed.
   change (Ast.pinvert (template_erased_predicate p')) with (Some (map trans p'.(pindices))) in computed.
   cbn iota beta in computed.
   destruct predicate as [arguments [instances [contexts returned]]].
   assert (instance_test : universes.(template_instance_compare) p.(puinst) p'.(puinst) = Some true).
   { rw template_constraint_instance_eqb. f_equal. now apply normal_instance_eqb_spec. }
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst) in computed.
   change (Ast.puinst (template_erased_predicate p')) with p'.(puinst) in computed.
   change (Ast.pparams (template_erased_predicate p)) with (map trans p.(pparams)) in computed.
   change (Ast.pparams (template_erased_predicate p')) with (map trans p'.(pparams)) in computed.
   rw instance_test in computed.
   destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
   pose proof side as side0. destruct side0 as [_ _ cu _ _ _ _ ind_inst _ _ _ _].
   pose proof (wfΓ := typing_wf_local left).
   assert (telescope_wf : wf_local Σ (Γ ,,, List.rev (List.rev (ind_telescope md id p.(puinst))))).
   { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared cu).1. }
   rw (template_inductive_telescope_trans _ _ _ _ _ _ block body) -!map_app in computed.
   destruct (template_compare_telescope _ _ _ _ _) as [walked|] eqn:walk_test; [|discriminate].
   pose proof (yes := template_compare_telescope_complete wfΣ compare
     (fun Γ A s r t u b sorted same l r' cv c => complete Γ A s t u b sorted l r' cv
       (eq_trans (proj1 regular _ _ _ _ _ _ (eq_sym same)) c)) Γ _ _ _ _
     (sq telescope_wf) arguments walk_test). subst walked.
   assert (node_left : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
     (tSort (subst_instance p.(puinst) id.(ind_sort)))) by (eapply type_Ind; eassumption).
   pose proof (retargeted := conv_retarget (wfΣ := wfΣ) scrutinees hc).
   destruct (compare _ _ _ (trans c) (trans c')) as [scrutinee|] eqn:scrutinee_test; [|discriminate].
   rw (template_translated_sort _ _ _ _ _ _ body) in scrutinee_test.
   change (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(puinst)) (map trans (p.(pparams) ++ p.(pindices))))
     with (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) in scrutinee_test.
   pose proof (typed_scrutinees := cumul_typing wfΣ _ Conv _ _ _ retargeted).
   pose proof (yes := complete _ _ _ _ _ _ node_left typed_scrutinees.1 typed_scrutinees.2
     retargeted scrutinee_test). subst scrutinee.
   rw (template_predicate_context_source wfΣ declared side block body) in computed.
   assert (context_trans : trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p) =
     trans_local (case_predicate_context ci.(ci_ind) md id p) ++ trans_local Γ) by apply map_app.
   rw -context_trans in computed.
   change (Ast.preturn (template_erased_predicate p)) with (trans p.(preturn)) in computed.
   change (Ast.preturn (template_erased_predicate p')) with (trans p'.(preturn)) in computed.
   destruct (template_compare_types _ _ (trans p.(preturn)) (trans p'.(preturn))) as [returns|] eqn:return_test; [|discriminate].
   rw (proj2 regular _ p.(psort)) in return_test.
   assert (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id)) by (destruct side; assumption).
   rw -(case_predicate_context_eq cache) in returned.
   assert (sort_sort : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) (tSort p.(psort))
     (tSort (Sort.super p.(psort)))).
   { eapply type_Sort; [exact (typing_wf_local hret)|exact (typing_wf_sort wfΣ hret)]. }
   pose proof (typed_returns := cumul_typing wfΣ _ Conv _ _ _ returned).
   pose proof (yes := complete _ _ _ _ _ _ sort_sort typed_returns.1 typed_returns.2 returned return_test).
   subst returns.
   exact (template_lv_case_branches_at_agree left declared block body branches computed).
Qed.

Theorem template_lv_neutral_cases_agree {Γ ci ci' p p' c c' brs brs' T U answer}
 (left : typing Σ Γ (tCase ci p c brs) T) (right : typing Σ Γ (tCase ci' p' c' brs') U)
 (agreement : declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci' p' c' brs'))
 (computed : next (trans_local Γ)
   (trans (tCase ci p c brs)) (trans (tCase ci' p' c' brs')) = Some answer) : answer = true.
Proof.
 depelim agreement. eapply (template_lv_neutral_case_components_agree left right); eassumption.
Qed.

(** GlobalAgreement.v *)
Theorem template_lv_neutral_declared_spines_agree {Γ h g args other answer}
 (left_head : template_global_head h = true) (right_head : template_global_head g = true)
 (agreement : template_global_head_agree Σ h g)
 (pairs : All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other)
 (head_readers : forall raw, infer (trans_local Γ) h = Some raw ->
   ∥ ∑ C, (trans C = raw) * (template_argument_types Σ Γ C args * template_argument_types Σ Γ C other) ∥)
 (computed : next (trans_local Γ)
   (Ast.mkApps h (map trans args)) (Ast.mkApps g (map trans other)) = Some answer) : answer = true.
Proof.
 destruct args as [|a args]; depelim pairs.
 - exact (template_neutral_level_global_agree declarations n head infer sort_of worker neutral _ _ _ _ agreement computed).
 - rw (template_global_mkApps h _ _ left_head) (template_global_mkApps g _ _ right_head)
     template_neutral_level_application in computed.
   fold (map trans args) (map trans l') in computed.
   destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
     (Ast.tApp h (trans a :: map trans args)) (Ast.tApp g (trans y :: map trans l')));
     [now injection computed|].
   destruct (neutral (trans_local Γ) h g)
     as [metadata|] eqn:checked_heads; [|discriminate].
   pose proof (yes := proj2 (proj2 shape) _ _ _ _ agreement checked_heads). subst metadata.
   destruct (infer (trans_local Γ) h) as [rawC|] eqn:read; [|discriminate].
   destruct (head_readers _ eq_refl) as [[C [erased [walk_left walk_right]]]].
   rw -erased in computed.
   eapply template_compare_declared_arguments_agree;
     [exact wfΣ|exact hInj|exact heads| |exact walk_left|exact walk_right| |exact computed].
   2: now constructor.
   intros Δ X sx rx x1 x2 result sorted same left right converted compared.
   apply (complete Δ X sx x1 x2 result sorted left right converted).
   exact (eq_trans (proj1 regular _ _ _ _ _ _ (eq_sym same)) compared).
Qed.

Theorem template_lv_neutral_inductives_agree {Γ ind u v args other A B md id answer}
 (left : typing Σ Γ (tInd ind u args) A) (right : typing Σ Γ (tInd ind v other) B)
 (declared : declared_inductive Σ ind md id)
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (pairs : All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other)
 (computed : next (trans_local Γ)
   (trans (tInd ind u args)) (trans (tInd ind v other)) = Some answer) : answer = true.
Proof.
 destruct (inversion_tInd left) as [md0 [id0 [context [declared0 [cu left_args]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [-> ->].
 destruct (inversion_tInd right) as [md0 [id0 [context' [declared1 [cv right_args]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> ->].
 assert (back : cmp_universe_instance (compare_universe Σ Conv) v u) by (now symmetry).
 assert (right_at_left : ctx_inst (typing Σ) Γ other (List.rev (ind_telescope md id u))).
 { unfold ind_telescope in right_args |- *.
   exact (ctx_inst_instances (conv_boundary_ind_lookup (wfΣ := wfΣ) declared) cv cu back context
     (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) right_args). }
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared cu) as [telescope_wf sort_wf].
 pose proof (body_sorted := type_Sort Σ (Γ ,,, ind_telescope md id u)
   (subst_instance u id.(ind_sort)) telescope_wf sort_wf).
 pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
 pose proof (walk_left := template_argument_types_of_telescope wfΣ Γ _ _ _ args left_args arity_sorted).
 pose proof (walk_right := template_argument_types_of_telescope wfΣ Γ _ _ _ other right_at_left arity_sorted).

 eapply (template_lv_neutral_declared_spines_agree
   (h := Ast.tInd ind u) (g := Ast.tInd ind v) eq_refl eq_refl (conj eq_refl instances) pairs); [|exact computed].
 intros raw read. rw (lv_bare_inductive Γ ind u md id raw declared read). sq. eexists. split; [rw (template_inductive_arity wfΣ declared); reflexivity|].
 exact (walk_left, walk_right).
Qed.
Theorem template_lv_neutral_constructors_agree {Γ ind k u v args other A B md id cd answer}
 (left : typing Σ Γ (tConstruct ind k u args) A) (right : typing Σ Γ (tConstruct ind k v other) B)
 (declared : declared_constructor Σ (ind,k) md id cd)
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (pairs : All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other)
 (computed : next (trans_local Γ)
   (trans (tConstruct ind k u args)) (trans (tConstruct ind k v other)) = Some answer) : answer = true.
Proof.
 destruct (inversion_tConstruct left) as [md0 [id0 [cd0 [context [declared0 [cu left_args]]]]]].
 destruct (declared_constructor_inj
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [-> [-> <-]].
 destruct (inversion_tConstruct right) as [md0 [id0 [cd0 [context' [declared1 [cv right_args]]]]]].
 destruct (declared_constructor_inj
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> [-> <-]].
 assert (back : cmp_universe_instance (compare_universe Σ Conv) v u) by (now symmetry).
 pose proof (right_at_left := ComputationalSoundness.constructor_telescope_at_compared_instance wfΣ
   declared right cu back).
 pose proof (body_sorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared cu).
 pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
 pose proof (walk_left := template_argument_types_of_telescope wfΣ Γ _ _ _ args left_args arity_sorted).
 pose proof (walk_right := template_argument_types_of_telescope wfΣ Γ _ _ _ other right_at_left arity_sorted).

 eapply (template_lv_neutral_declared_spines_agree
   (h := Ast.tConstruct ind k u) (g := Ast.tConstruct ind k v) eq_refl eq_refl (conj eq_refl (conj eq_refl instances)) pairs); [|exact computed].
 intros raw read. rw (lv_bare_constructor Γ ind k u md id cd raw declared cu read). sq. eexists. split; [rw (template_constructor_arity wfΣ declared); reflexivity|].
 exact (walk_left, walk_right).
Qed.

(** RecursiveAgreement.v *)
Theorem template_lv_neutral_recursive_agree {Γ ds es k l T U answer} is_cofix
 (left : typing Σ Γ (template_recursive_source is_cofix ds k) T)
 (right : typing Σ Γ (template_recursive_source is_cofix es l) U)
 (agreement : declarative_neutral_agree Σ Γ
   (template_recursive_source is_cofix ds k) (template_recursive_source is_cofix es l))
 (computed : next (trans_local Γ)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l)) = Some answer) : answer = true.
Proof.
 assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
   All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
 { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq left))|exact (fix_block_data (sq wfΣ) (sq left))]. }
 assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es *
   All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
 { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq right))|exact (fix_block_data (sq wfΣ) (sq right))]. }
 destruct left_data as [[lt lb]], right_data as [[rt rb]].
 refine ((proj2 (template_lv_compare_recursive_correct is_cofix
   (sq left) (sq right) _ _ answer computed)) (sq agreement)).
 - intros index d e selected selected' b read.
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ lt selected))) as [ld].
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ rt selected'))) as [rd].
   rw (proj2 regular _ d.(dsort)) in read.
   assert (sort_sort : typing Σ Γ (tSort d.(dsort)) (tSort (Sort.super d.(dsort))))
     by (eapply type_Sort; [exact (typing_wf_local ld)|exact (typing_wf_sort wfΣ ld)]).
   split.
   + intro yes. subst b. exact (types_sound _ _ _ _ _ ld rd read).
   + intros [converted].
     exact (complete _ _ _ _ _ _ sort_sort ld (cumul_typing wfΣ _ Conv _ _ _ converted).2 converted read).
 - intros index d e selected selected' [moved] b read.
   pose proof (declared := All_nth_error _ _ _ _ _ lt selected).
   destruct (def_type_typing (sq declared)) as [sorted].
   destruct (def_body_typing (sq (All_nth_error _ _ _ _ _ lb selected))) as [ld].
   destruct (def_lifted_sorting (sq wfΣ) (sq ld) (sq sorted)) as [lifted].
   rw -(proj1 regular _ _ d.(dsort) _ _ _
     (eq_sym (template_binder_relevance_sort declared))) in read.
   split.
   + intro yes. subst b. exact (sound _ _ _ _ _ lifted ld moved read).
   + intros [converted]. exact (complete _ _ _ _ _ _ lifted ld moved converted read).
Qed.

(** NeutralAgreement.v *)
Lemma template_lv_neutral_constants_agree Γ kn u v answer
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (computed : next Γ
   (Ast.tConst kn u) (Ast.tConst kn v) = Some answer) : answer = true.
Proof.
 change ((if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tConst kn u) (Ast.tConst kn v) then Some true else
   if eqb kn kn then (template_universes Σ).(template_instance_compare) u v
   else Some false) = Some answer) in computed.
 rw ReflectEq.eqb_refl in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n) (Ast.tConst kn u) (Ast.tConst kn v));
   [now injection computed|].
 rw template_constraint_instance_eqb in computed.
 assert (equal : normal_form_eqb Σ (normal_instance u) (normal_instance v) = true)
   by (now apply normal_instance_eqb_spec).
 rw equal in computed. now injection computed.
Qed.


Theorem template_lv_neutral_agreement_step {Γ t u A B answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (agreement : declarative_neutral_agree Σ Γ t u)
 (computed : next (trans_local Γ) (trans t) (trans u) = Some answer) :
 answer = true.
Proof.
 pose proof agreement as original. depelim agreement.
 - rw template_neutral_level_rels Nat.eqb_refl in computed. now injection computed.
 - eapply template_lv_neutral_constants_agree; eassumption.
 - exact (template_lv_neutral_source_applications_agree left right eq_refl eq_refl
     left_ready right_ready original computed).
 - exact (template_lv_neutral_cases_agree left right original computed).
 - exact (template_lv_neutral_projections_agree
     left right left_ready right_ready original computed).
 - exact (template_lv_neutral_recursive_agree
     false left right original computed).
 - exact (template_lv_neutral_recursive_agree
     true left right original computed).
 - (* primitives: only the syntactic shortcut answers *)
   unfold template_compare_neutral_level in computed.
   destruct (TemplateSyntacticComparison.template_syntax_equal (S n) _ _); [now injection computed|].
   repeat match goal with q : prim_val |- _ => destruct q as [? []] end;
     cbn [trans trans_prim] in computed; discriminate computed.
Qed.

(** HeadAgreement.v *)
Theorem template_lv_head_agreement_step {Γ t u A B answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (agreement : template_declarative_head_agree Σ Γ t u)
 (computed : next (trans_local Γ) (trans t) (trans u) = Some answer) :
 answer = true.
Proof.
 depelim agreement.
 - exact (template_lv_neutral_agreement_step left right left_ready right_ready d computed).
 - destruct (inversion_tInd left) as [md [id [context [declared rest]]]].
   exact (template_lv_neutral_inductives_agree
     left right declared c a computed).
 - destruct (inversion_tConstruct left) as [md [id [cd [context [declared rest]]]]].
   exact (template_lv_neutral_constructors_agree
     left right declared c a computed).
Qed.
End LevelHeadAgreement.

(** ** The level fact for the neutral comparison's completeness (obligation
    [agreement_level] of [TemplateConversionEngineVerdict], with the two
    extra clauses of [TemplateConversionLevelNeutral]). *)
Theorem template_head_agreement_level {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations)
 n head infer sort_of worker neutral :
 level_compare_regular (template_compare_with n worker) -> level_head_ready head ->
 level_heads Σ head -> level_readers Σ infer -> level_sorts Σ sort_of ->
 level_complete Σ (template_compare_with n worker) ->
 level_terms Σ (template_compare_with n worker) -> level_types Σ (template_compare_with n worker) ->
 level_neutrals Σ neutral -> level_head_complete Σ neutral ->
 level_neutral_shape Σ neutral -> level_bare_heads declarations infer ->
 level_head_complete Σ (template_compare_neutral_level declarations (template_universes Σ) n head infer sort_of worker neutral).
Proof.
 intros regular ready heads readers sorts complete terms types neutrals head_complete shape bare
   Γ t u A B answer left right lr rr agreement computed.
 exact (template_lv_head_agreement_step wfΣ hInj hNorm translated n head infer sort_of worker neutral
   regular heads readers complete terms types neutrals head_complete shape bare left right lr rr agreement computed).
Qed.
