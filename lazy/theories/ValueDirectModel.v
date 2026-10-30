(* Distributed under the terms of the MIT license. *)
(** * ValueDirectModel.v — the verified value engines as conversion models of the direct checker (WP-U3)

    The direct checker consumes conversion through a [direct_conversion_model]
    ([TemplateDirectConversionModel]): a weak-head reducer [model_head] and a
    conversion test [model_convert], with the two-field contract
    [direct_conversion_contract].  A [conversion_engine] is a model for every
    environment plus its contract.  Here: a GENERIC engine model over an
    abstract partial comparison [engine_compare] ([partial_engine_model],
    [partial_engine_contract], [partial_conversion_engine]), whose only
    obligation is [partial_engine_verdict]: on a typed same-type problem the
    comparison is defined and every [Some] answer is the verdict.  The
    fuelled value drivers ([ValueDriverLazy.BL], [ValueDriverEager.BE]) are
    TEST instances ([fuelled_lazy_engine], [fuelled_eager_engine]): the
    checker's engines are to be partial-fixpoint computations without fuel.

    - [model_head] is the split step's ([split_model] on the completed
      backend): the value engines compare, they do not read back weak-head
      normal forms ([partial_engine_model_head]).
    - [model_convert] is [infer_template_conversion_with] verbatim
      ([TemplateConversionTwoContexts]) except its final step: the two
      readers and the two sort readers, then the comparison of the two
      inferred types on the split step, exactly as before; if the types
      agree, the term comparison asks the engine at the left side's
      inferred type and sort ([engine_compare … Γ A s t u], the shape of the
      kernel's [conv] at a known type), and falls back to the split step's
      request [split_compare Γ A s Γ B r t u] when the engine answers [None]
      (its LIMITs).
    - The contract ([partial_engine_contract]) copies urp's
      [infer_template_conversion_split_independent_total]: an engine answer
      is justified by [partial_engine_verdict] at the inferred type (the
      right side is retyped there by [type_Cumul] from the type agreement),
      an engine [None] by [template_split_value_total].  For the fuelled
      test instances the verdict is [template_direct_verdict_block_{lazy,eager}],
      for every fuel and oracle.
    - The type comparison stays on the split step.  The engine's verdict
      theorems are same-type verdicts ([t u : A]); the inferred types [A : s]
      and [B : r] have in general different sorts, and the value engines
      have no proved heterogeneous type-level verdict (the [vtypes]/[level_types]
      facts are acceptance soundness only).  Follow-up: a type-level verdict
      at [(tSort s, Sort.super s)] would let the engine answer the type
      comparison too (performance only).
    - Staged part (WP-U3b): the constructor types of an inductive block are
      checked in a staged environment (the block a pending entry).  An engine
      also supplies a [staged_partial_comparator] (it receives the staged
      declarations [ds]) with the obligation [staged_partial_engine_verdict]
      (the same verdict, under [staged_declarations_translation Σ ds] instead
      of [trans_global_decls Σ = Some declarations]); [partial_staged_model]
      and [staged_partial_engine_contract] copy urp's
      [infer_template_conversion_staged_independent_total].  The fuelled
      test drivers keep [no_staged_comparator] (the staged split step); the
      fuel-free engines' verdicts hold under the engines' agreement
      [StagedAgree.env_agree] ([agree_engine_verdicts]), so their staged part
      is the same comparison on the completed declarations below the pending
      block ([staged_view_comparator], [agree_staged_verdicts]; urp-u8staged).
    - Engine assumptions (WP-U7f1): [partial_conversion_engine] takes the
      engine's [engine_assumptions] ([engine_assumption]: a proposition on
      environments, under the flags and the guard); the verdict obligations
      [partial_engine_verdicts]/[staged_partial_engine_verdicts] may use
      them, and the checker running the engine is certified under them for
      every well-formed environment.  The fuelled test instances assume
      nothing ([no_engine_assumptions]); the fuel-free engines will assume
      [EngineSpec.SN] (their definedness).
    - [kernel_oracle] is Rocq's [Conv_oracle.dep_order] default at
      [l2r = false] (as lv-lazy-pr's [ValueElaboration]); the theorems hold
      for every oracle. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require PCUICPrimitiveFree.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuard
  PCUICGuardSpecification PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible
  PCUICClosedTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionOrigins
  TemplateConversionBackend TemplateConversionSplitNeutrals TemplateConversionSplitTotality
  TemplateDirectConversionModel PCUICSafeConversionView PCUICSafeConversionComplete
  TemplateStagedEnvironment TemplateStagedConversion TemplateStagedTotality.
From MetaRocq.Lazy Require ValueDriverLazy ValueDriverEager.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionOrigins.TemplateConversionTypeOrigins
  TemplateConversionTwoContextsGraph TemplateConversionTwoContextsTotal
  TemplateConversionTwoContextsReaderTotal TemplateConversionTwoContextsInferredTotal
  TemplateConversionFoundations.TemplateConversionComparison.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module T := Ast.

(** Rocq's [Conv_oracle.dep_order] at [l2r = false]: a variable ([inr],
    a de Bruijn level) is unfolded before a constant, otherwise the right
    side. *)
Definition kernel_oracle (k1 k2 : kername + nat) : bool :=
  match k1, k2 with inr _, inl _ => true | _, _ => false end.

(** The interface of [ValueDriverBlock.value_compare]. *)
Definition value_comparator : Type :=
  Ast.Env.global_declarations -> template_universe_comparison ->
  (kername + nat -> kername + nat -> bool) -> nat ->
  Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.

(** The interface of an engine: a partial comparison at a known type and
    sort; [None] means "no answer" (the split step decides). *)
Definition partial_comparator : Type :=
  Ast.Env.global_declarations -> template_universe_comparison ->
  Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> partial (option bool).

(** [infer_template_conversion_with] with the engine first on the final
    term comparison. *)
Definition local_comparator : Type :=
  Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> partial (option bool).

Definition engine_conversion_with (compare : local_comparator)
    (run : forall q, partial (template_split_response q)) Γ t u : partial (option bool) :=
 p_bind (run (split_local (request_infer Γ t))) (fun inferred =>
 match inferred with
 | None => p_ret None
 | Some A => p_bind (run (split_local (request_sort Γ A))) (fun sorted =>
   match sorted with
   | None => p_ret None
   | Some s => p_bind (run (split_local (request_infer Γ u))) (fun inferred' =>
     match inferred' with
     | None => p_ret None
     | Some B => p_bind (run (split_local (request_sort Γ B))) (fun sorted' =>
       match sorted' with
       | None => p_ret None
       | Some r => p_bind (run (split_compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0)
           Γ (T.tSort Sort.type0) (Sort.super Sort.type0) A B)) (fun agreement =>
         match agreement with
         | Some true => p_bind (compare Γ A s t u) (fun engine =>
           match engine with
           | Some answer => p_ret (Some answer)
           | None => run (split_compare Γ A s Γ B r t u)
           end)
         | _ => p_ret agreement
         end)
       end)
     end)
   end)
 end).

(** The engine's model over a split backend: the backend's reducer, the
    engine's conversion.  [partial_engine_model] is the one over the completed
    backend (the environment checker's constant declarations). *)
Definition partial_backend_model (compare : local_comparator) declarations universes
    `{backend : template_split_backend declarations universes} :
    direct_conversion_model declarations universes := {|
  model_head Γ A := template_backend_run declarations universes (split_local (request_whnf Γ A));
  model_convert := engine_conversion_with compare (template_backend_run declarations universes)
|}.

Definition partial_engine_model (compare : partial_comparator) declarations universes :
    direct_conversion_model declarations universes :=
  partial_backend_model (compare declarations universes) declarations universes
    (backend := template_completed_backend declarations universes).

(** Reduction is unchanged: the engines' reducer is the split step's. *)
Lemma partial_engine_model_head compare declarations universes :
  @model_head declarations universes (partial_engine_model compare declarations universes) =
  @model_head declarations universes (engine_model old_engine declarations universes).
Proof.
  unfold partial_engine_model, partial_backend_model, old_engine, split_model.
  cbn [engine_model model_head]. reflexivity.
Qed.

Section Entry.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Lemma engine_conversion_entry (compare : local_comparator) Γ t u A B s r agreement result
 (left : graph body (split_local (request_infer Γ t)) (Some A))
 (left_sort : graph body (split_local (request_sort Γ A)) (Some s))
 (right : graph body (split_local (request_infer Γ u)) (Some B))
 (right_sort : graph body (split_local (request_sort Γ B)) (Some r))
 (types : graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0) A B) (Some agreement))
 (continued : (if agreement then
     p_bind (compare Γ A s t u) (fun engine =>
     match engine with
     | Some answer => p_ret (Some answer)
     | None => template_backend_run declarations universes (split_compare Γ A s Γ B r t u)
     end)
   else p_ret (Some false)) ↦ result) :
 engine_conversion_with compare (template_backend_run declarations universes) Γ t u ↦ result.
Proof.
 unfold engine_conversion_with.
 eapply hasdef_bind with (w := Some A); [apply template_backend_graph_value; exact left|].
 eapply hasdef_bind with (w := Some s); [apply template_backend_graph_value; exact left_sort|].
 eapply hasdef_bind with (w := Some B); [apply template_backend_graph_value; exact right|].
 eapply hasdef_bind with (w := Some r); [apply template_backend_graph_value; exact right_sort|].
 eapply hasdef_bind with (w := Some agreement); [apply template_backend_graph_value; exact types|].
 destruct agreement; exact continued.
Qed.
End Entry.

(** ** The contract

    The engine's obligation: on a typed same-type problem its comparison is
    defined, and a [Some] answer is the verdict.  [None] is always allowed. *)
Definition partial_engine_verdict {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    declarations (compare : partial_comparator) : Prop :=
  forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
  exists result : option bool,
    compare declarations (template_universes Σ) (trans_local Γ) (trans A) s (trans t) (trans u) ↦ result /\
    forall answer, result = Some answer -> template_verdict Σ Γ A t u answer.

(** Such an engine yields a total, exact conversion model.  The proof is urp's
    [infer_template_conversion_split_independent_total] with the final step
    split on the engine's answer. *)
Section Contract.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : PCUICPrimitiveFree.RetroknowledgeWellformed Σ}
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Context (compare : partial_comparator) (verdict : partial_engine_verdict Σ declarations compare).

Theorem engine_conversion_total {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 engine_conversion_with (compare declarations universes)
   (template_backend_run declarations universes (backend := template_completed_backend declarations universes))
   (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
 destruct left as [left], right as [right], sorted as [sorted].
 destruct (template_split_reader_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison translated t Γ A left)
   as [X [typedL readL]].
 destruct (template_split_reader_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison translated u Γ B right)
   as [Y [typedR readR]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedL) as [sx sortedX].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedR) as [sy sortedY].
 destruct (template_split_sort_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison translated sortedX) as [rX [ownX sortL]].
 destruct (template_split_sort_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison translated sortedY) as [rY [ownY sortR]].
 pose proof (typesL := ComputationalSoundness.typing_types_comparison wfΣ left typedL sorted).
 assert (contexts : ∥ conv_ctx Σ Γ Γ ∥).
 { exact (sq (cumul_ctx_pb_refl (typing_wf_local left))). }
 pose (typeRequest := {| types_left := template_type_self wfΣ Γ X rX (sq ownX);
   types_right := template_type_self wfΣ Γ Y rY (sq ownY);
   types_left_sort := rX; types_right_sort := rY; types_left_kind := eq_refl;
   types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
   types_contexts := contexts |}).
 pose proof (typeGraph := template_split_types_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison translated typeRequest).
 unfold template_split_type_agreement in typeGraph.
 destruct (template_type_origin_decide wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison typeRequest) as [yes|error no].
 - cbn [conversion_answer] in typeGraph. destruct yes as [typeConversion].
   change (cumulSpec0 typing Σ Γ Conv X Y (tSort rX)) in typeConversion.
   assert (typedCommon : typing Σ Γ u X).
   { eapply type_Cumul; [exact typedR|exact ownX|now apply cumul_Sym]. }
   (* The answer at the inferred type [X], from the engine or the split step. *)
   assert (atX : exists answer,
     p_bind (compare declarations universes (trans_local Γ) (trans X) rX (trans t) (trans u)) (fun engine =>
     match engine with
     | Some answer => p_ret (Some answer)
     | None => template_backend_run declarations universes
         (backend := template_completed_backend declarations universes)
         (split_compare (trans_local Γ) (trans X) rX (trans_local Γ) (trans Y) rY (trans t) (trans u))
     end) ↦ Some answer /\ (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u X ∥)).
   { destruct (verdict Γ X rX t u ownX typedL typedCommon) as [engine [computed verdicts]].
     destruct engine as [answer|].
     - exists answer. split.
       + eapply hasdef_bind; [exact computed|]. apply hasdef_ret.
       + exact (verdicts answer eq_refl).
     - pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
         problem_type := X; problem_sort := rX; problem_kind := CompareValue;
         problem_left_typed := sq typedL; problem_right_typed := sq typedCommon; problem_type_sorted := sq ownX |}).
       pose (ownOrigin := @Build_view_problem_origin cf gc Σ problem Γ Y rY (sq typedR) (sq ownY) contexts).
       pose (origin := {| origin_request := problem; request_origin := ownOrigin |}).
       destruct (template_split_value_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison translated origin eq_refl)
         as [answer [valueGraph agrees]].
       exists answer. split; [|exact agrees].
       eapply hasdef_bind; [exact computed|].
       apply template_split_graph_value. exact valueGraph. }
   destruct atX as [answer [continued agrees]].
   exists answer. split.
   + eapply (engine_conversion_entry declarations universes
       (backend := template_completed_backend declarations universes)) with (agreement := true).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact typeGraph.
     * exact continued.
   + split.
     * intro accepted. destruct (proj1 agrees accepted) as [converted]. apply sq.
       exact (conv_retarget (wfΣ := wfΣ) converted left).
     * intros [converted]. apply agrees, sq.
       exact (conv_retarget (wfΣ := wfΣ) converted typedL).
 - cbn [conversion_answer] in typeGraph. exists false. split.
   + eapply (engine_conversion_entry declarations universes
       (backend := template_completed_backend declarations universes)) with (agreement := false).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact typeGraph.
     * apply hasdef_ret.
   + split; [discriminate|]. intros [converted]. exfalso. apply no, sq.
     pose proof (typedAtA := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
     pose proof (typesR := ComputationalSoundness.typing_types_comparison wfΣ typedAtA typedR sorted).
     apply (conv_retarget (wfΣ := wfΣ) (A := tSort s) (B := tSort rX)); [|exact ownX].
     eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)| |exact typesR].
     exact (cumul_Sym typing Σ Γ Conv _ _ _ typesL).
Qed.

Theorem partial_engine_contract :
  direct_conversion_contract Σ declarations (partial_engine_model compare declarations universes).
Proof.
  constructor.
  - intros Γ A s typed.
    destruct (@direct_model_head_complete cf gc Σ declarations _
      (completed_direct_conversion_contract wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison declarations translated) Γ A s typed)
      as [H [computed rest]].
    exists H. split; [|exact rest].
    rw (partial_engine_model_head compare declarations universes).
    exact computed.
  - intros Γ t u A B s left right sorted.
    exact (engine_conversion_total left right sorted).
Qed.
End Contract.

(** ** The staged model: constructor types of an inductive block

    During constructor checking the environment is staged
    ([TemplateStagedEnvironment]): the block under check is a pending entry
    (its arities only).  The direct checker then runs on the view
    [staged_completed_view ds] and the staged split backend.  An engine's
    staged comparison receives the staged declarations [ds] themselves. *)
Definition staged_partial_comparator : Type :=
  template_staged_declarations -> template_universe_comparison ->
  Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> partial (option bool).

Definition partial_staged_model (compare : staged_partial_comparator) : staged_conversion_models :=
  fun ds universes => partial_backend_model (compare ds universes) (staged_completed_view ds) universes
    (backend := staged_split_backend ds universes).

(** The staged obligation: [partial_engine_verdict] with the staged
    translation in place of the completed one. *)
Definition staged_partial_engine_verdict {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    ds (compare : staged_partial_comparator) : Prop :=
  forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
  exists result : option bool,
    compare ds (template_universes Σ) (trans_local Γ) (trans A) s (trans t) (trans u) ↦ result /\
    forall answer, result = Some answer -> template_verdict Σ Γ A t u answer.

Section StagedContract.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : PCUICPrimitiveFree.RetroknowledgeWellformed Σ}
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (ds : template_staged_declarations)
 (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds).
Local Abbreviation universes := (template_universes Σ).
Context (compare : staged_partial_comparator) (verdict : staged_partial_engine_verdict Σ ds compare).

(** urp's [infer_template_conversion_staged_independent_total] with the
    final step split on the engine's answer. *)
Theorem staged_engine_conversion_total {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 engine_conversion_with (compare ds universes)
   (template_backend_run (staged_completed_view ds) universes (backend := staged_split_backend ds universes))
   (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
 destruct left as [left], right as [right], sorted as [sorted].
 destruct (staged_structural_reader_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison ds translated t Γ A left)
   as [X [typedL readL]].
 destruct (staged_structural_reader_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison ds translated u Γ B right)
   as [Y [typedR readR]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedL) as [sx sortedX].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedR) as [sy sortedY].
 destruct (staged_structural_sort_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison ds translated sortedX) as [rX [ownX sortL]].
 destruct (staged_structural_sort_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison ds translated sortedY) as [rY [ownY sortR]].
 pose proof (typesL := ComputationalSoundness.typing_types_comparison wfΣ left typedL sorted).
 assert (contexts : ∥ conv_ctx Σ Γ Γ ∥).
 { exact (sq (cumul_ctx_pb_refl (typing_wf_local left))). }
 pose (typeRequest := {| types_left := template_type_self wfΣ Γ X rX (sq ownX);
   types_right := template_type_self wfΣ Γ Y rY (sq ownY);
   types_left_sort := rX; types_right_sort := rY; types_left_kind := eq_refl;
   types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
   types_contexts := contexts |}).
 pose proof (typeGraph := staged_types_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison ds translated typeRequest).
 unfold template_split_type_agreement in typeGraph.
 destruct (template_type_origin_decide wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison typeRequest) as [yes|error no].
 - cbn [conversion_answer] in typeGraph. destruct yes as [typeConversion].
   change (cumulSpec0 typing Σ Γ Conv X Y (tSort rX)) in typeConversion.
   assert (typedCommon : typing Σ Γ u X).
   { eapply type_Cumul; [exact typedR|exact ownX|now apply cumul_Sym]. }
   assert (atX : exists answer,
     p_bind (compare ds universes (trans_local Γ) (trans X) rX (trans t) (trans u)) (fun engine =>
     match engine with
     | Some answer => p_ret (Some answer)
     | None => template_backend_run (staged_completed_view ds) universes
         (backend := staged_split_backend ds universes)
         (split_compare (trans_local Γ) (trans X) rX (trans_local Γ) (trans Y) rY (trans t) (trans u))
     end) ↦ Some answer /\ (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u X ∥)).
   { destruct (verdict Γ X rX t u ownX typedL typedCommon) as [engine [computed verdicts]].
     destruct engine as [answer|].
     - exists answer. split.
       + eapply hasdef_bind; [exact computed|]. apply hasdef_ret.
       + exact (verdicts answer eq_refl).
     - pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
         problem_type := X; problem_sort := rX; problem_kind := CompareValue;
         problem_left_typed := sq typedL; problem_right_typed := sq typedCommon; problem_type_sorted := sq ownX |}).
       pose (ownOrigin := @Build_view_problem_origin cf gc Σ problem Γ Y rY (sq typedR) (sq ownY) contexts).
       pose (origin := {| origin_request := problem; request_origin := ownOrigin |}).
       destruct (staged_value_total wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison ds translated origin eq_refl)
         as [answer [valueGraph agrees]].
       exists answer. split; [|exact agrees].
       eapply hasdef_bind; [exact computed|].
       apply staged_split_graph_value. exact valueGraph. }
   destruct atX as [answer [continued agrees]].
   exists answer. split.
   + eapply (engine_conversion_entry (staged_completed_view ds) universes
       (backend := staged_split_backend ds universes)) with (agreement := true).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact typeGraph.
     * exact continued.
   + split.
     * intro accepted. destruct (proj1 agrees accepted) as [converted]. apply sq.
       exact (conv_retarget (wfΣ := wfΣ) converted left).
     * intros [converted]. apply agrees, sq.
       exact (conv_retarget (wfΣ := wfΣ) converted typedL).
 - cbn [conversion_answer] in typeGraph. exists false. split.
   + eapply (engine_conversion_entry (staged_completed_view ds) universes
       (backend := staged_split_backend ds universes)) with (agreement := false).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact typeGraph.
     * apply hasdef_ret.
   + split; [discriminate|]. intros [converted]. exfalso. apply no, sq.
     pose proof (typedAtA := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
     pose proof (typesR := ComputationalSoundness.typing_types_comparison wfΣ typedAtA typedR sorted).
     apply (conv_retarget (wfΣ := wfΣ) (A := tSort s) (B := tSort rX)); [|exact ownX].
     eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)| |exact typesR].
     exact (cumul_Sym typing Σ Γ Conv _ _ _ typesL).
Qed.

Lemma partial_staged_model_head :
  @model_head (staged_completed_view ds) universes (partial_staged_model compare ds universes) =
  @model_head (staged_completed_view ds) universes (staged_split_model ds universes).
Proof.
  unfold partial_staged_model, partial_backend_model, staged_split_model, split_model.
  cbn [model_head]. reflexivity.
Qed.

Theorem staged_partial_engine_contract :
  direct_conversion_contract Σ (staged_completed_view ds) (partial_staged_model compare ds universes).
Proof.
  constructor.
  - intros Γ A s typed.
    destruct (@direct_model_head_complete cf gc Σ (staged_completed_view ds) _
      (staged_direct_conversion_contract wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison ds translated) Γ A s typed)
      as [H [computed rest]].
    exists H. split; [|exact rest].
    rw partial_staged_model_head.
    exact computed.
  - intros Γ t u A B s left right sorted.
    exact (staged_engine_conversion_total left right sorted).
Qed.
End StagedContract.

(** ** Engines

    A partial comparison with its verdict on the translation of every
    well-formed environment is a [conversion_engine].  The verdict may use
    the engine's assumptions of the environment ([assumptions], the field
    [engine_assumptions] of the engine: e.g. strong normalisation of typed
    terms for the fuel-free engines' definedness); the checker running the
    engine is certified under them
    ([TemplateDirectKernelEnvironment.direct_kernel_environment_certificate_with]). *)
Definition engine_assumption : Type :=
  forall (cf : checker_flags) (gc : GuardChecker), global_env_ext -> Prop.

(** No assumption ([old_engine]'s, and the fuelled test instances'). *)
Definition no_engine_assumptions : engine_assumption := fun _ _ _ => True.

Definition partial_engine_verdicts (assumptions : engine_assumption) (compare : partial_comparator) : Prop :=
  forall (cf : checker_flags) (gc : GuardChecker) (gcc : PCUICGuardSpecification.GuardCheckerCorrect)
    (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) (assumed : assumptions cf gc Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations),
    partial_engine_verdict Σ declarations compare.

Definition staged_partial_engine_verdicts (assumptions : engine_assumption) (compare : staged_partial_comparator) : Prop :=
  forall (cf : checker_flags) (gc : GuardChecker) (gcc : PCUICGuardSpecification.GuardCheckerCorrect)
    (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) (assumed : assumptions cf gc Σ) ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds),
    staged_partial_engine_verdict Σ ds compare.

Definition partial_conversion_engine (assumptions : engine_assumption) (compare : partial_comparator)
    (verdicts : partial_engine_verdicts assumptions compare)
    (staged_compare : staged_partial_comparator)
    (staged_verdicts : staged_partial_engine_verdicts assumptions staged_compare) : conversion_engine := {|
  engine_assumptions := assumptions;
  engine_model := partial_engine_model compare;
  engine_contract cf gc gcc Σ wfΣ retro hInj hNorm hComparison assumed declarations translated :=
    @partial_engine_contract cf gc gcc Σ wfΣ retro hInj hNorm hComparison declarations translated compare
      (verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated);
  engine_staged_model := partial_staged_model staged_compare;
  engine_staged_contract cf gc gcc Σ wfΣ retro hInj hNorm hComparison assumed ds translated :=
    @staged_partial_engine_contract cf gc gcc Σ wfΣ retro hInj hNorm hComparison ds translated staged_compare
      (staged_verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed ds translated)
|}.

(** No staged engine: the staged comparison that never answers, so the
    staged model is the staged split step's conversion (under any
    assumptions). *)
Definition no_staged_comparator : staged_partial_comparator :=
  fun _ _ _ _ _ _ _ => p_ret None.

Lemma no_staged_verdicts assumptions : staged_partial_engine_verdicts assumptions no_staged_comparator.
Proof.
  intros cf gc gcc Σ wfΣ hInj hNorm hComparison assumed ds translated Γ A s t u sorted left right.
  exists None. split; [apply hasdef_ret|discriminate].
Qed.

(** ** Staged engines (urp-u8staged, WP-U7h route A)

    An engine whose verdict holds under the engines' agreement
    [StagedAgree.env_agree] (the completed translation, or a pending block on
    top of a completed one: [agree_engine_verdicts]) answers the staged calls
    too: [staged_view_comparator] runs it on the completed declarations below
    the pending block ([StagedAgree.staged_engine_view]; urp's staged
    environments [stage_arities raw kn s] have the view [raw]), and declines
    on a staged list of any other shape.  The pending inductives are unknown
    names to the engine (rigid heads; it declines where it needs their
    declaration). *)
Definition agree_engine_verdicts (assumptions : engine_assumption) (compare : partial_comparator) : Prop :=
  forall (cf : checker_flags) (gc : GuardChecker) (gcc : PCUICGuardSpecification.GuardCheckerCorrect)
    (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) (assumed : assumptions cf gc Σ) declarations
    (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations),
    partial_engine_verdict Σ declarations compare.

Lemma agree_completed_verdicts assumptions compare :
  agree_engine_verdicts assumptions compare -> partial_engine_verdicts assumptions compare.
Proof.
  intros verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated.
  exact (verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations (StagedAgree.agree_trans translated)).
Qed.

Definition staged_view_comparator (compare : partial_comparator) : staged_partial_comparator :=
  fun ds universes Γ A s t u =>
    match StagedAgree.staged_engine_view ds with
    | Some declarations => compare declarations universes Γ A s t u
    | None => p_ret None
    end.

Lemma agree_staged_verdicts assumptions compare :
  agree_engine_verdicts assumptions compare ->
  staged_partial_engine_verdicts assumptions (staged_view_comparator compare).
Proof.
  intros verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed ds translated Γ A s t u sorted left right.
  unfold staged_view_comparator.
  destruct (StagedAgree.staged_engine_view ds) as [declarations|] eqn:view.
  - exact (verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations
      (StagedAgree.staged_engine_view_agree _ _ _ translated view) Γ A s t u sorted left right).
  - exists None. split; [apply hasdef_ret|discriminate].
Qed.

(** The value engines' verdict obligation: as [agree_engine_verdicts], under
    the lazy guard laws ([LazyGuard.LazyGuardCorrect]).  (PR #8: the engines
    take the quotient steps themselves, [ValueDriverBlock.vquot]; no
    quotient freedom is assumed, WP-Q Q4.) *)
Definition lazy_engine_verdicts (assumptions : engine_assumption) (compare : partial_comparator) : Prop :=
  forall (cf : checker_flags) (gc : GuardChecker) (gcc : LazyGuardCorrect)
    (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    (assumed : assumptions cf gc Σ) declarations
    (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations),
    partial_engine_verdict Σ declarations compare.

(** The guard stability comes from the engine's assumptions. *)
Lemma lazy_agree_verdicts assumptions compare
    (stable : forall cf gc Σ, assumptions cf gc Σ -> ∥ @GuardRed1Stable cf gc ∥) :
  lazy_engine_verdicts assumptions compare -> agree_engine_verdicts assumptions compare.
Proof.
  intros verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated Γ A s t u sorted left right.
  destruct (stable cf gc Σ assumed) as [st].
  exact (verdicts cf gc {| lazy_guard_correct := gcc; lazy_guard_stable := st |} Σ wfΣ hInj hNorm hComparison
    assumed declarations translated Γ A s t u sorted left right).
Qed.

(** Reduction unchanged: every such engine's reducer is [old_engine]'s. *)
Lemma partial_conversion_engine_head assumptions compare verdicts staged_compare staged_verdicts declarations universes :
  @model_head declarations universes
    (engine_model (partial_conversion_engine assumptions compare verdicts staged_compare staged_verdicts) declarations universes) =
  @model_head declarations universes (engine_model old_engine declarations universes).
Proof. apply partial_engine_model_head. Qed.

(** ** TEST instances: the fuelled value drivers

    [value_compare] at a fixed fuel, as a total partial computation.  These
    exercise the generic contract against the proved verdict theorems; the
    checker's engines will be partial-fixpoint computations without fuel,
    so these are deliberately NOT named [lazy_engine]/[eager_engine]. *)
Definition fuelled_comparator (compare : value_comparator)
    (oracle : kername + nat -> kername + nat -> bool) (fuel : nat) : partial_comparator :=
  fun declarations universes Γ A s t u => p_ret (compare declarations universes oracle fuel Γ A s t u).

(** Their assumption: the guard stability of [LazyGuard] (PR #8: no longer a
    field of [GuardCheckerCorrect]). *)
Definition stability_assumptions : engine_assumption := fun cf gc _ => ∥ @GuardRed1Stable cf gc ∥.

Lemma fuelled_lazy_verdicts fuel :
  lazy_engine_verdicts stability_assumptions (fuelled_comparator ValueDriverLazy.BL.value_compare kernel_oracle fuel).
Proof.
  intros cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated Γ A s t u sorted left right.
  pose proof (Build_LazyHeads _ _ _ (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison)) as hH.
  eexists. split; [apply hasdef_ret|].
  intros answer computed.
  exact (ValueDriverLazy.template_direct_verdict_block_lazy wfΣ hInj hNorm hComparison translated
    kernel_oracle fuel sorted left right computed).
Qed.

Lemma fuelled_eager_verdicts fuel :
  lazy_engine_verdicts stability_assumptions (fuelled_comparator ValueDriverEager.BE.value_compare kernel_oracle fuel).
Proof.
  intros cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated Γ A s t u sorted left right.
  pose proof (Build_LazyHeads _ _ _ (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison)) as hH.
  eexists. split; [apply hasdef_ret|].
  intros answer computed.
  exact (ValueDriverEager.template_direct_verdict_block_eager wfΣ hInj hNorm hComparison translated
    kernel_oracle fuel sorted left right computed).
Qed.

(** The fuelled drivers have no staged verdict: their staged part is
    [no_staged_comparator]. *)
Definition fuelled_lazy_engine (fuel : nat) : conversion_engine :=
  partial_conversion_engine stability_assumptions
    (fuelled_comparator ValueDriverLazy.BL.value_compare kernel_oracle fuel)
    (agree_completed_verdicts _ _ (lazy_agree_verdicts _ _ (fun _ _ _ a => a) (fuelled_lazy_verdicts fuel)))
    no_staged_comparator (no_staged_verdicts stability_assumptions).
Definition fuelled_eager_engine (fuel : nat) : conversion_engine :=
  partial_conversion_engine stability_assumptions
    (fuelled_comparator ValueDriverEager.BE.value_compare kernel_oracle fuel)
    (agree_completed_verdicts _ _ (lazy_agree_verdicts _ _ (fun _ _ _ a => a) (fuelled_eager_verdicts fuel)))
    no_staged_comparator (no_staged_verdicts stability_assumptions).
