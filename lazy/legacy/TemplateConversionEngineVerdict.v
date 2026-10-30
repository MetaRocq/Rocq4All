(* Distributed under the terms of the MIT license. *)
(** * Verdicts of the engine-driven direct conversion block

    [TemplateConversionPositiveSoundness.template_conversion_positive_sound]
    and [TemplateConversionCompleteness.template_conversion_complete_on_return]
    for the block of [TemplateConversionEngine.v], by the same mutual
    induction on the budget, and the three verdict theorems with the
    statements of [template_direct_verdict],
    [template_direct_certified_agreement] and
    [template_direct_fuel_consistent].

    The induction consumes one fact per operation and level, stated for
    arbitrary operations at the smaller budget ([TemplateConversionLevelSpec]):
    - the type reader, sort reader, neutral comparison and comparison worker
      are the old block's steps ([TemplateConversionLevel.v]); their level
      facts are [TemplateConversionLevelReaders/Neutral/Agreement/Worker.v],
      the old proofs with the operations abstracted;
    - the weak-head reducer is the engine wrapper; its two level facts
      ([engine_heads_step], [engine_strong_step]) depend on the engine and
      are the two Section hypotheses here.  [lazy/theories/EngineDriver.v]
      proves them from the engine's specification ([EngineSpec.LAZY_ENGINE],
      L1) and restates the three theorems for an engine. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateFixpointCompleteness.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionSimulations
  TemplateConversionFoundations TemplateConversionAgreements TemplateConversionVerdicts
  TemplateElaborationCompleteness PCUICSafeConversionComplete.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionSimulationsFuel
  TemplateConversionFoundationsFuel TemplateConversionAgreementsFuel TemplateConversionVerdictsFuel
  TemplateConversionLevel TemplateConversionLevelSpec TemplateConversionEngine
  TemplateConversionLevelReaders TemplateConversionLevelNeutral TemplateConversionLevelAgreement
  TemplateConversionLevelWorker.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionFoundations.TemplateConversionCorrectness
  TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateConversionSimulations.TemplateConversionReadiness
  TemplateConversionSimulationsFuel.TemplateConversionReadiness
  TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionVerdictsFuel.TemplateConversionTermPositive
  TemplateConversionVerdictsFuel.TemplateConversionTermAgreement
  TemplateConversionAgreements.TemplateConversionAgreement
  TemplateConversionAgreementsFuel.TemplateConversionAgreement
  TemplateConversionAgreements.TemplateConversionHeadAgreement
  TemplateConversionAgreementsFuel.TemplateConversionHeadAgreement
  TemplateConversionVerdicts.TemplateConversionWhnfSimulation
  TemplateConversionVerdictsFuel.TemplateConversionWhnfSimulation
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic TemplateElaborationCompleteness
  PCUICSafeConversionComplete TemplateConversionLevel TemplateConversionLevelSpec
  TemplateConversionEngine TemplateConversionLevelReaders TemplateConversionLevelNeutral
  TemplateConversionLevelAgreement TemplateConversionLevelWorker.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record engine_positive_sound_at {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) reduce
 (declarations : Ast.Env.global_declarations) (fuel : nat) : Prop := {
 engine_positive_heads :
   level_heads Σ (engine_whnf reduce declarations (template_universes Σ) fuel);
 engine_positive_readers :
   level_readers Σ (engine_infer reduce declarations (template_universes Σ) fuel);
 engine_positive_sorts :
   level_sorts Σ (engine_sort reduce declarations (template_universes Σ) fuel);
 engine_positive_terms : level_terms Σ
   (template_compare_with fuel (engine_compare_worker reduce declarations (template_universes Σ) fuel));
 engine_positive_types : level_types Σ
   (template_compare_with fuel (engine_compare_worker reduce declarations (template_universes Σ) fuel));
 engine_positive_neutrals :
   level_neutrals Σ (engine_compare_neutral reduce declarations (template_universes Σ) fuel);
 engine_positive_typed : forall Γ t u A B,
   typing Σ Γ t A -> typing Σ Γ u B ->
   template_compare_typed fuel (engine_infer reduce declarations (template_universes Σ) fuel)
     (engine_sort reduce declarations (template_universes Σ) fuel)
     (template_compare_with fuel (engine_compare_worker reduce declarations (template_universes Σ) fuel))
     (trans_local Γ) (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥
}.

Record engine_complete_at {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) reduce
 (declarations : Ast.Env.global_declarations) (fuel : nat) : Prop := {
 engine_complete_heads :
   level_strong_heads Σ (engine_whnf reduce declarations (template_universes Σ) fuel);
 engine_complete_terms : level_complete Σ
   (template_compare_with fuel (engine_compare_worker reduce declarations (template_universes Σ) fuel));
 engine_complete_neutrals :
   level_head_complete Σ (engine_compare_neutral reduce declarations (template_universes Σ) fuel);
 engine_complete_typed : forall Γ t u A B answer,
   typing Σ Γ t A -> typing Σ Γ u B -> cumulSpec0 typing Σ Γ Conv t u A ->
   template_compare_typed fuel (engine_infer reduce declarations (template_universes Σ) fuel)
     (engine_sort reduce declarations (template_universes Σ) fuel)
     (template_compare_with fuel (engine_compare_worker reduce declarations (template_universes Σ) fuel))
     (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true
}.

Section EngineVerdict.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Variable reduce : nat -> Ast.Env.global_declarations -> Ast.Env.context -> Ast.term -> option Ast.term.
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation ewhnf := (engine_whnf reduce declarations universes).
Local Abbreviation einfer := (engine_infer reduce declarations universes).
Local Abbreviation esort := (engine_sort reduce declarations universes).
Local Abbreviation eworker := (engine_compare_worker reduce declarations universes).
Local Abbreviation eneutral := (engine_compare_neutral reduce declarations universes).
Local Abbreviation ecompare n := (template_compare_with n (eworker n)).

(** *** The level facts of the engine wrapper ([lazy/theories/EngineDriver.v]). *)
Hypothesis engine_heads_step : forall n,
 level_heads Σ (ewhnf n) -> level_terms Σ (ecompare n) -> level_heads Σ (ewhnf (S n)).
Hypothesis engine_strong_step : forall n,
 level_terms Σ (ecompare n) -> level_complete Σ (ecompare n) ->
 level_strong_heads Σ (ewhnf n) -> level_strong_heads Σ (ewhnf (S n)).

Let shortcuts fuel : level_shortcuts Σ fuel :=
 fun Γ t u A B left right accepted =>
 template_syntactic_sound wfΣ hInj hNorm fuel Γ t u accepted A B left right.

Let regular n : level_compare_regular (ecompare n).
Proof.
 split.
 - intros. now apply engine_compare_relevance_only.
 - intros. apply engine_compare_types_at_sort.
Qed.

Lemma engine_compare_with_types_positive fuel {Γ t u sa sb}
 (left : typing Σ Γ t (tSort sa)) (right : typing Σ Γ u (tSort sb))
 (worker : eworker fuel (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u (tSort sa) ∥)
 (computed : ecompare fuel (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u (tSort sa) ∥.
Proof.
 unfold template_compare_with in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ _ left right shortcut).
 - assert (relevant : Sort.is_sprop (Sort.super sa) = false) by (destruct sa; reflexivity).
   rw relevant in computed. exact (worker computed).
Qed.

Theorem engine_conversion_positive_sound fuel : engine_positive_sound_at Σ reduce declarations fuel.
Proof.
 induction fuel as [|n [heads readers sorts terms types neutrals typed]].
 - assert (heads : level_heads Σ (ewhnf 0)) by (intros ? ? ? ? ? read; discriminate read).
   assert (readers : level_readers Σ (einfer 0)) by (intros ? ? ? ? ? read; discriminate read).
   assert (sorts : level_sorts Σ (esort 0)) by (intros ? ? ? ? ? read; discriminate read).
   assert (terms : level_terms Σ (ecompare 0)).
   { intros Γ A s t u sorted left right computed.
     eapply template_compare_with_accepts; [exact (shortcuts 0)|exact left|exact right|exact sorted| |exact computed].
     discriminate. }
   assert (types : level_types Σ (ecompare 0)).
   { intros Γ A B sa sb left right computed.
     eapply engine_compare_with_types_positive; [exact left|exact right| |exact computed]. discriminate. }
   constructor; try assumption.
   + intros Γ t u A B left right ready_t ready_u computed.
     rw engine_compare_neutral_zero in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u)) eqn:shortcut; [|discriminate].
     exact (shortcuts _ _ _ _ _ _ left right shortcut).
   + intros Γ t u A B left right computed.
     exact (template_compare_typed_accepts wfΣ 0 _ _ _ (shortcuts 0) readers sorts types terms left right computed).
 - assert (worker : forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
     eworker (S n) (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
     ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
   { intros Γ A s t u sorted left right computed. rw engine_compare_worker_step in computed.
     exact (template_compare_step_terms_accepts wfΣ hInj hNorm translated _ _
       (fun Δ X Y sx sy l r c => types Δ X Y sx sy l r
         (eq_trans (eq_sym (engine_compare_types_at_sort reduce declarations universes n _ sx _ _)) c))
       (fun Δ X sx rx x y sorted same l r c => terms Δ X sx x y sorted l r
         (eq_trans (engine_compare_relevance_only reduce declarations universes n _ _ _ _ _ _ (eq_sym same)) c))
       neutrals _ heads (engine_whnf_head_ready reduce declarations universes n) sorted left right computed). }
   assert (new_terms : level_terms Σ (ecompare (S n))).
   { intros Γ A s t u sorted left right computed.
     eapply template_compare_with_accepts; [exact (shortcuts (S n))|exact left|exact right|exact sorted| |exact computed].
     exact (worker _ _ _ _ _ sorted left right). }
   assert (new_types : level_types Σ (ecompare (S n))).
   { intros Γ A B sa sb left right computed.
     eapply engine_compare_with_types_positive; [exact left|exact right| |exact computed].
     intro read. rw engine_compare_worker_step in read.
     destruct n as [|m].
     - unfold template_compare_step in read. discriminate read.
     - exact (template_worker_types_level wfΣ hInj hNorm declarations (S m) _ _ _
         (engine_whnf_sort reduce declarations universes m)
         (regular (S m)) (engine_whnf_head_ready reduce declarations universes (S m))
         heads types neutrals left right read). }
   assert (new_heads : level_heads Σ (ewhnf (S n))) by exact (engine_heads_step n heads terms).
   assert (new_readers : level_readers Σ (einfer (S n))) by exact (template_reader_level_sound wfΣ hInj hNorm translated _ _ _ heads readers sorts
     (engine_infer_bare_readers reduce declarations universes n)).
   assert (new_sorts : level_sorts Σ (esort (S n))) by exact (template_sort_level_sound wfΣ _ _ heads readers).
   constructor; try assumption.
   + intros Γ t u A B left right ready_t ready_u computed.
     rw engine_compare_neutral_next in computed.
     exact (template_neutral_level_sound wfΣ hInj hNorm translated n _ _ _ _ _ (regular n)
       (engine_whnf_head_ready reduce declarations universes n)
       heads readers sorts terms types neutrals (engine_compare_neutral_shape (Σ := Σ) reduce declarations n)
       (engine_infer_bare_heads reduce declarations universes n) (shortcuts (S n))
       _ _ _ _ _ left right ready_t ready_u computed).
   + intros Γ t u A B left right computed.
     exact (template_compare_typed_accepts wfΣ (S n) _ _ _ (shortcuts (S n)) new_readers new_sorts new_types new_terms left right computed).
Qed.

Corollary engine_direct_acceptance_sound fuel {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct_engine reduce declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (engine_conversion_positive_sound fuel) as [heads readers sorts terms types neutrals typed].
 exact (terms _ _ _ _ _ sorted left right computed).
Qed.

(** Successful comparison of convertible inputs cannot return [false].
    This theorem does not assert that a fuel-limited call returns a verdict. *)
Theorem engine_conversion_complete_on_return fuel : engine_complete_at Σ reduce declarations fuel.
Proof.
 induction fuel as [|n [strong_heads complete head_complete typed_complete]].
 - constructor.
   + intros ? ? ? ? ? ? ? ? read; discriminate read.
   + intros Γ A s t u answer sorted left right converted computed.
     unfold template_compare_with in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u)); [now injection computed|].
     destruct (Sort.is_sprop s); [now injection computed|discriminate].
   + intros Γ t u A B answer left right ready_t ready_u agreement computed.
     rw engine_compare_neutral_zero in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u));
       [now injection computed|discriminate].
   + intros Γ t u A B answer left right converted computed.
     unfold template_compare_typed in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u));
       [now injection computed|discriminate].
 - destruct (engine_conversion_positive_sound n) as [heads readers sorts terms types neutrals typed].
   assert (new_heads : level_strong_heads Σ (ewhnf (S n)))
     by exact (engine_strong_step n terms complete strong_heads).
   assert (new_neutrals : level_head_complete Σ (eneutral (S n))).
   { intros Γ t u A B answer left right ready_t ready_u agreement read.
     rw engine_compare_neutral_next in read.
     exact (template_head_agreement_level wfΣ hInj hNorm translated n _ _ _ _ _ (regular n)
       (engine_whnf_head_ready reduce declarations universes n)
       heads readers sorts complete terms types neutrals head_complete
       (engine_compare_neutral_shape (Σ := Σ) reduce declarations n)
       (engine_infer_bare_heads reduce declarations universes n)
       _ _ _ _ _ _ left right ready_t ready_u agreement read). }
   assert (new_terms : level_complete Σ (ecompare (S n))).
   { intros Γ A s t u answer sorted left right converted computed.
     unfold template_compare_with in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u)); [now injection computed|].
     destruct (Sort.is_sprop s) eqn:nonproof; [now injection computed|].
     rw engine_compare_worker_step in computed.
     exact (template_compare_step_terms_agree wfΣ hInj hNorm hComparison translated _ _
       (fun Δ X sx rx x y b sorted same l r cv c => complete Δ X sx x y b sorted l r cv
         (eq_trans (engine_compare_relevance_only reduce declarations universes n _ _ _ _ _ _ (eq_sym same)) c))
       (fun Δ X Y sx b l r cv c => complete Δ (tSort sx) (Sort.super sx) X Y b
         (type_Sort Σ Δ sx (typing_wf_local l) (typing_wf_sort wfΣ l)) l r cv
         (eq_trans (eq_sym (engine_compare_types_at_sort reduce declarations universes n _ sx _ _)) c))
       head_complete
       _ strong_heads (engine_whnf_head_ready reduce declarations universes n) sorted nonproof left right converted computed). }
   destruct (engine_conversion_positive_sound (S n))
     as [p_heads new_readers new_sorts p_terms p_types p_neutrals p_typed].
   constructor; try assumption.
   intros Γ t u A B answer left right converted computed.
   eapply (template_compare_typed_agrees wfΣ (S n) _ _ _ new_readers new_sorts);
     [|exact new_terms|exact left|exact right|exact converted|exact computed].
   intros Δ X Y sx sy b typedX typedY compared read.
   assert (sort_sort : typing Σ Δ (tSort sx) (tSort (Sort.super sx)))
     by (eapply type_Sort; [exact (typing_wf_local typedX)|exact (typing_wf_sort wfΣ typedX)]).
   exact (new_terms _ _ _ _ _ _ sort_sort typedX (cumul_typing wfΣ _ Conv _ _ _ compared).2 compared read).
Qed.

(** ** The verdict theorems, with the statements of
    [TemplateConversionCompleteness]'s for the engine-driven block. *)
Theorem template_direct_verdict_engine fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct_engine reduce declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 split.
 - intro accepted. subst answer.
   exact (engine_direct_acceptance_sound fuel sorted left right computed).
 - intros [converted].
   destruct (engine_conversion_complete_on_return fuel) as [heads terms neutrals typed].
   exact (terms _ _ _ _ _ _ sorted left right converted computed).
Qed.

Theorem template_direct_certified_agreement_engine fuel {Γ A s t u answer}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : isconv_template_direct_engine reduce declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) :
 answer = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq (lazy_heads _)) (sq hNorm) (sq hComparison) left right sorted).
Proof.
 apply (proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) (sq (lazy_heads _)) left right sorted)).
 destruct left as [left], right as [right], sorted as [sorted].
 exact (template_direct_verdict_engine fuel sorted left right computed).
Qed.

Corollary template_direct_fuel_consistent_engine fuel other_fuel {Γ A s t u answer other_answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct_engine reduce declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer)
 (other_computed : isconv_template_direct_engine reduce declarations universes other_fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some other_answer) : answer = other_answer.
Proof.
 pose proof (first := template_direct_certified_agreement_engine fuel (sq left) (sq right) (sq sorted) computed).
 pose proof (second := template_direct_certified_agreement_engine other_fuel (sq left) (sq right) (sq sorted) other_computed).
 congruence.
Qed.
End EngineVerdict.
