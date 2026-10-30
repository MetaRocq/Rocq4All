(* Distributed under the terms of the MIT license. *)
(** * ValueDirectEntries.v — every conversion-related request of the direct checker through an engine (WP-LIM-9 entry, WP-LIM-10)

    [LAZY_URP_NOFUEL.md] §2.15 item 10 (Entries), §3 WP-LIM-9/WP-LIM-10.  Gate [lazy/gates/WP-urp-lim910.md].

    [ValueDirectModel] lets an engine answer the term comparison only: the
    type agreement [A ≟ B] of the two inferred types and the weak-head
    requests [model_head] ([reduce_to_prod/ind/sort] of the checker's
    inference) stay on the split step.  Here an engine supplies three
    ENTRIES ([entries_on]):
    - [en_compare]: the term comparison at a known type and sort (U3's
      [partial_comparator]);
    - [en_types]: the agreement of two types [A : tSort s] and [B : tSort r]
      (verdict [types_verdict]: [A ≡ B : tSort s]);
    - [en_head]: a weak-head form of a type (verdict [head_verdict]: the
      answer is [trans H] of a typed [whnf] [H] convertible to the input,
      the split step's [whnf_step] contract [direct_model_head_complete]).
    Each entry may answer [None]; the model then asks the split step.  The
    three fallbacks are the three definitions [conversion_or], [types_or],
    [head_or] (one [engine_or] each): removing a fallback is the one-line
    change of its definition to [fun engine _ => engine] once the entry is
    total (the totality packets LIM-1..8), and the counting copy of the
    extraction counts their [None] branches.
    - [entries_model]/[staged_entries_model]: [ValueDirectModel]'s models
      with the three entries; [entries_contract]/[staged_entries_contract]:
      their [direct_conversion_contract]s from [entries_verdict] (the three
      verdicts), with the split step's totality for the fallbacks (as
      [ValueDirectModel.engine_conversion_total]).
    - [entries_conversion_engine]: the [conversion_engine] (assumptions,
      completed and staged models with their contracts);
      [staged_view_entries] and the agreement lemmas as
      [ValueDirectModel]'s (no quotient decline: WP-Q Q4). *)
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
From MetaRocq.Lazy Require Import ValueDirectModel.
From MetaRocq.Lazy Require StagedAgree.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionOrigins.TemplateConversionTypeOrigins
  TemplateConversionTwoContextsGraph TemplateConversionTwoContextsTotal
  TemplateConversionTwoContextsReaderTotal TemplateConversionTwoContextsInferredTotal
  TemplateConversionFoundations.TemplateConversionComparison.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module T := Ast.

(** ** The entries *)

(** The three entries of an engine over environments of type [D] (the
    completed declarations, or the staged ones). *)
Record entries_on (D : Type) := {
  en_compare : D -> template_universe_comparison ->
    Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> partial (option bool);
  en_types : D -> template_universe_comparison -> Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool);
  en_head : D -> template_universe_comparison -> Ast.Env.context -> Ast.term -> partial (option Ast.term)
}.
Arguments en_compare {D} _.
Arguments en_types {D} _.
Arguments en_head {D} _.

Definition partial_entries := entries_on Ast.Env.global_declarations.
Definition staged_partial_entries := entries_on template_staged_declarations.

(** ** The fallbacks: an engine answer, else the split step *)

Definition engine_or {X} (engine fallback : partial (option X)) : partial (option X) :=
  p_bind engine (fun answer => match answer with Some a => p_ret (Some a) | None => fallback end).

(** One definition per kind of request (LIM-9/10: each becomes [fun engine _ => engine]). *)
Definition conversion_or (engine fallback : partial (option bool)) : partial (option bool) := engine_or engine fallback.
Definition types_or (engine fallback : partial (option bool)) : partial (option bool) := engine_or engine fallback.
Definition head_or (engine fallback : partial (option Ast.term)) : partial (option Ast.term) := engine_or engine fallback.

Lemma engine_or_some {X} (engine fallback : partial (option X)) a :
  engine ↦ Some a -> engine_or engine fallback ↦ Some a.
Proof. intros h. eapply hasdef_bind; [exact h|]. apply hasdef_ret. Qed.

Lemma engine_or_none {X} (engine fallback : partial (option X)) v :
  engine ↦ None -> fallback ↦ v -> engine_or engine fallback ↦ v.
Proof. intros h f. eapply hasdef_bind; [exact h|]. exact f. Qed.

(** ** The conversion request with the type agreement through the engine *)

Definition local_types : Type := Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool).
Definition local_head : Type := Ast.Env.context -> Ast.term -> partial (option Ast.term).

(** [ValueDirectModel.engine_conversion_with] with the type agreement asked
    of [types] first. *)
Definition engine_conversion_full (types : local_types) (compare : local_comparator)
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
       | Some r => p_bind (types_or (types Γ A B)
           (run (split_compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0)
              Γ (T.tSort Sort.type0) (Sort.super Sort.type0) A B))) (fun agreement =>
         match agreement with
         | Some true => conversion_or (compare Γ A s t u) (run (split_compare Γ A s Γ B r t u))
         | _ => p_ret agreement
         end)
       end)
     end)
   end)
 end).

Definition entries_backend_model (head : local_head) (types : local_types) (compare : local_comparator)
    declarations universes `{backend : template_split_backend declarations universes} :
    direct_conversion_model declarations universes := {|
  model_head Γ A := head_or (head Γ A)
    (template_backend_run declarations universes (split_local (request_whnf Γ A)));
  model_convert := engine_conversion_full types compare (template_backend_run declarations universes)
|}.

Definition entries_model (e : partial_entries) declarations universes :
    direct_conversion_model declarations universes :=
  entries_backend_model (en_head e declarations universes) (en_types e declarations universes)
    (en_compare e declarations universes) declarations universes
    (backend := template_completed_backend declarations universes).

Definition staged_entries_model (e : staged_partial_entries) : staged_conversion_models :=
  fun ds universes => entries_backend_model (en_head e ds universes) (en_types e ds universes)
    (en_compare e ds universes) (staged_completed_view ds) universes (backend := staged_split_backend ds universes).

Section Entry.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Lemma engine_conversion_full_entry (types : local_types) (compare : local_comparator) Γ t u A B s r agreement result
 (left : graph body (split_local (request_infer Γ t)) (Some A))
 (left_sort : graph body (split_local (request_sort Γ A)) (Some s))
 (right : graph body (split_local (request_infer Γ u)) (Some B))
 (right_sort : graph body (split_local (request_sort Γ B)) (Some r))
 (agreed : types_or (types Γ A B) (template_backend_run declarations universes
   (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0) A B)) ↦ Some agreement)
 (continued : (if agreement then
     conversion_or (compare Γ A s t u) (template_backend_run declarations universes (split_compare Γ A s Γ B r t u))
   else p_ret (Some false)) ↦ result) :
 engine_conversion_full types compare (template_backend_run declarations universes) Γ t u ↦ result.
Proof.
 unfold engine_conversion_full.
 eapply hasdef_bind with (w := Some A); [apply template_backend_graph_value; exact left|].
 eapply hasdef_bind with (w := Some s); [apply template_backend_graph_value; exact left_sort|].
 eapply hasdef_bind with (w := Some B); [apply template_backend_graph_value; exact right|].
 eapply hasdef_bind with (w := Some r); [apply template_backend_graph_value; exact right_sort|].
 eapply hasdef_bind with (w := Some agreement); [exact agreed|].
 destruct agreement; exact continued.
Qed.
End Entry.

(** ** The verdicts *)

Section Verdicts.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

(** The term comparison: [ValueDirectModel.partial_engine_verdict] on the
    applied comparator. *)
Definition compare_verdict (compare : local_comparator) : Prop :=
  forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
  exists result : option bool,
    compare (trans_local Γ) (trans A) s (trans t) (trans u) ↦ result /\
    forall answer, result = Some answer -> template_verdict Σ Γ A t u answer.

(** The type agreement of two typed types (their sorts may differ): an
    answer is the conversion at the left one's sort. *)
Definition types_verdict (types : local_types) : Prop :=
  forall Γ A B s r, typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
  exists result : option bool,
    types (trans_local Γ) (trans A) (trans B) ↦ result /\
    forall answer, result = Some answer -> (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv A B (tSort s) ∥).

(** The weak-head request: an answer is the split step's [whnf_step]
    contract ([direct_model_head_complete]). *)
Definition head_verdict (head : local_head) : Prop :=
  forall Γ A s, typing Σ Γ A (tSort s) ->
  exists result : option Ast.term,
    head (trans_local Γ) (trans A) ↦ result /\
    forall raw, result = Some raw -> exists H, raw = trans H /\
      ∥ typing Σ Γ H (tSort s) * cumulSpec0 typing Σ Γ Conv A H (tSort s) * TypingCertificates.whnf Σ Γ H ∥.

Definition entries_verdict {D} (e : entries_on D) (d : D) : Prop :=
  let U := template_universes Σ in
  compare_verdict (en_compare e d U) /\ types_verdict (en_types e d U) /\ head_verdict (en_head e d U).
End Verdicts.

(** ** The contract (completed environments) *)

Section Contract.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : PCUICPrimitiveFree.RetroknowledgeWellformed Σ}
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation run := (template_backend_run declarations universes
  (backend := template_completed_backend declarations universes)).
Context (e : partial_entries) (verdict : entries_verdict Σ e declarations).

Theorem entries_conversion_total {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 engine_conversion_full (en_types e declarations universes) (en_compare e declarations universes) run
   (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
 destruct verdict as [vcompare [vtypes _]].
 destruct left as [left], right as [right], sorted as [sorted].
 pose proof (hHeads := PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison).
 destruct (template_split_reader_total wfΣ hInj hHeads hNorm hComparison translated t Γ A left)
   as [X [typedL readL]].
 destruct (template_split_reader_total wfΣ hInj hHeads hNorm hComparison translated u Γ B right)
   as [Y [typedR readR]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedL) as [sx sortedX].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedR) as [sy sortedY].
 destruct (template_split_sort_total wfΣ hInj hHeads hNorm hComparison translated sortedX) as [rX [ownX sortL]].
 destruct (template_split_sort_total wfΣ hInj hHeads hNorm hComparison translated sortedY) as [rY [ownY sortR]].
 pose proof (typesL := ComputationalSoundness.typing_types_comparison wfΣ left typedL sorted).
 assert (contexts : ∥ conv_ctx Σ Γ Γ ∥).
 { exact (sq (cumul_ctx_pb_refl (typing_wf_local left))). }
 (* The type agreement, from the engine or the split step. *)
 assert (agreed : exists agreement,
   types_or (en_types e declarations universes (trans_local Γ) (trans X) (trans Y))
     (run (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
        (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) (trans X) (trans Y))) ↦ Some agreement /\
   (agreement = true <-> ∥ cumulSpec0 typing Σ Γ Conv X Y (tSort rX) ∥)).
 { destruct (vtypes Γ X Y rX rY ownX ownY) as [engine [computed verdicts]].
   destruct engine as [agreement|].
   - exists agreement. split; [exact (engine_or_some _ _ _ computed)|exact (verdicts _ eq_refl)].
   - pose (typeRequest := {| types_left := template_type_self wfΣ Γ X rX (sq ownX);
       types_right := template_type_self wfΣ Γ Y rY (sq ownY);
       types_left_sort := rX; types_right_sort := rY; types_left_kind := eq_refl;
       types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
       types_contexts := contexts |}).
     pose proof (typeGraph := template_split_types_total wfΣ hInj hHeads hNorm hComparison translated typeRequest).
     unfold template_split_type_agreement in typeGraph.
     destruct (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison typeRequest) as [yes|error no].
     + exists true. split; [|split; [intros _; exact yes|reflexivity]].
       apply (engine_or_none _ _ _ computed). apply template_backend_graph_value. exact typeGraph.
     + exists false. split; [|split; [discriminate|intros c; exfalso; exact (no c)]].
       apply (engine_or_none _ _ _ computed). apply template_backend_graph_value. exact typeGraph. }
 destruct agreed as [agreement [agreedGraph agrees]].
 destruct agreement.
 - destruct (proj1 agrees eq_refl) as [typeConversion].
   assert (typedCommon : typing Σ Γ u X).
   { eapply type_Cumul; [exact typedR|exact ownX|now apply cumul_Sym]. }
   assert (atX : exists answer,
     conversion_or (en_compare e declarations universes (trans_local Γ) (trans X) rX (trans t) (trans u))
       (run (split_compare (trans_local Γ) (trans X) rX (trans_local Γ) (trans Y) rY (trans t) (trans u)))
     ↦ Some answer /\ (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u X ∥)).
   { destruct (vcompare Γ X rX t u ownX typedL typedCommon) as [engine [computed verdicts]].
     destruct engine as [answer|].
     - exists answer. split; [exact (engine_or_some _ _ _ computed)|exact (verdicts answer eq_refl)].
     - pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
         problem_type := X; problem_sort := rX; problem_kind := CompareValue;
         problem_left_typed := sq typedL; problem_right_typed := sq typedCommon; problem_type_sorted := sq ownX |}).
       pose (ownOrigin := @Build_view_problem_origin cf gc Σ problem Γ Y rY (sq typedR) (sq ownY) contexts).
       pose (origin := {| origin_request := problem; request_origin := ownOrigin |}).
       destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated origin eq_refl)
         as [answer [valueGraph agreesV]].
       exists answer. split; [|exact agreesV].
       apply (engine_or_none _ _ _ computed). apply template_split_graph_value. exact valueGraph. }
   destruct atX as [answer [continued agreesA]].
   exists answer. split.
   + eapply (engine_conversion_full_entry declarations universes
       (backend := template_completed_backend declarations universes)) with (agreement := true).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact agreedGraph.
     * exact continued.
   + split.
     * intro accepted. destruct (proj1 agreesA accepted) as [converted]. apply sq.
       exact (conv_retarget (wfΣ := wfΣ) converted left).
     * intros [converted]. apply agreesA, sq.
       exact (conv_retarget (wfΣ := wfΣ) converted typedL).
 - exists false. split.
   + eapply (engine_conversion_full_entry declarations universes
       (backend := template_completed_backend declarations universes)) with (agreement := false).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact agreedGraph.
     * apply hasdef_ret.
   + split; [discriminate|]. intros [converted]. exfalso.
     enough (c : ∥ cumulSpec0 typing Σ Γ Conv X Y (tSort rX) ∥) by (pose proof (proj2 agrees c); discriminate).
     apply sq.
     pose proof (typedAtA := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
     pose proof (typesR := ComputationalSoundness.typing_types_comparison wfΣ typedAtA typedR sorted).
     apply (conv_retarget (wfΣ := wfΣ) (A := tSort s) (B := tSort rX)); [|exact ownX].
     eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)| |exact typesR].
     exact (cumul_Sym typing Σ Γ Conv _ _ _ typesL).
Qed.

Theorem entries_contract :
  direct_conversion_contract Σ declarations (entries_model e declarations universes).
Proof.
  constructor.
  - intros Γ A s typed.
    destruct verdict as [_ [_ vhead]].
    destruct (vhead Γ A s typed) as [engine [computed verdicts]].
    destruct engine as [raw|].
    + destruct (verdicts raw eq_refl) as [H [-> rest]].
      exists H. split; [|exact rest].
      exact (engine_or_some _ _ _ computed).
    + destruct (@direct_model_head_complete cf gc Σ declarations _
        (completed_direct_conversion_contract wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison declarations translated) Γ A s typed)
        as [H [splitHead rest]].
      exists H. split; [|exact rest].
      exact (engine_or_none _ _ _ computed splitHead).
  - intros Γ t u A B s left right sorted.
    exact (entries_conversion_total left right sorted).
Qed.
End Contract.

(** ** The contract (staged environments) *)

Section StagedContract.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : PCUICPrimitiveFree.RetroknowledgeWellformed Σ}
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (ds : template_staged_declarations)
 (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation run := (template_backend_run (staged_completed_view ds) universes
  (backend := staged_split_backend ds universes)).
Context (e : staged_partial_entries) (verdict : entries_verdict Σ e ds).

Theorem staged_entries_conversion_total {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 engine_conversion_full (en_types e ds universes) (en_compare e ds universes) run
   (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
 destruct verdict as [vcompare [vtypes _]].
 destruct left as [left], right as [right], sorted as [sorted].
 pose proof (hHeads := PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison).
 destruct (staged_structural_reader_total wfΣ hInj hHeads hNorm hComparison ds translated t Γ A left)
   as [X [typedL readL]].
 destruct (staged_structural_reader_total wfΣ hInj hHeads hNorm hComparison ds translated u Γ B right)
   as [Y [typedR readR]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedL) as [sx sortedX].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedR) as [sy sortedY].
 destruct (staged_structural_sort_total wfΣ hInj hHeads hNorm hComparison ds translated sortedX) as [rX [ownX sortL]].
 destruct (staged_structural_sort_total wfΣ hInj hHeads hNorm hComparison ds translated sortedY) as [rY [ownY sortR]].
 pose proof (typesL := ComputationalSoundness.typing_types_comparison wfΣ left typedL sorted).
 assert (contexts : ∥ conv_ctx Σ Γ Γ ∥).
 { exact (sq (cumul_ctx_pb_refl (typing_wf_local left))). }
 assert (agreed : exists agreement,
   types_or (en_types e ds universes (trans_local Γ) (trans X) (trans Y))
     (run (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
        (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) (trans X) (trans Y))) ↦ Some agreement /\
   (agreement = true <-> ∥ cumulSpec0 typing Σ Γ Conv X Y (tSort rX) ∥)).
 { destruct (vtypes Γ X Y rX rY ownX ownY) as [engine [computed verdicts]].
   destruct engine as [agreement|].
   - exists agreement. split; [exact (engine_or_some _ _ _ computed)|exact (verdicts _ eq_refl)].
   - pose (typeRequest := {| types_left := template_type_self wfΣ Γ X rX (sq ownX);
       types_right := template_type_self wfΣ Γ Y rY (sq ownY);
       types_left_sort := rX; types_right_sort := rY; types_left_kind := eq_refl;
       types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
       types_contexts := contexts |}).
     pose proof (typeGraph := staged_types_total wfΣ hInj hHeads hNorm hComparison ds translated typeRequest).
     unfold template_split_type_agreement in typeGraph.
     destruct (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison typeRequest) as [yes|error no].
     + exists true. split; [|split; [intros _; exact yes|reflexivity]].
       apply (engine_or_none _ _ _ computed). apply staged_split_graph_value. exact typeGraph.
     + exists false. split; [|split; [discriminate|intros c; exfalso; exact (no c)]].
       apply (engine_or_none _ _ _ computed). apply staged_split_graph_value. exact typeGraph. }
 destruct agreed as [agreement [agreedGraph agrees]].
 destruct agreement.
 - destruct (proj1 agrees eq_refl) as [typeConversion].
   assert (typedCommon : typing Σ Γ u X).
   { eapply type_Cumul; [exact typedR|exact ownX|now apply cumul_Sym]. }
   assert (atX : exists answer,
     conversion_or (en_compare e ds universes (trans_local Γ) (trans X) rX (trans t) (trans u))
       (run (split_compare (trans_local Γ) (trans X) rX (trans_local Γ) (trans Y) rY (trans t) (trans u)))
     ↦ Some answer /\ (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u X ∥)).
   { destruct (vcompare Γ X rX t u ownX typedL typedCommon) as [engine [computed verdicts]].
     destruct engine as [answer|].
     - exists answer. split; [exact (engine_or_some _ _ _ computed)|exact (verdicts answer eq_refl)].
     - pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
         problem_type := X; problem_sort := rX; problem_kind := CompareValue;
         problem_left_typed := sq typedL; problem_right_typed := sq typedCommon; problem_type_sorted := sq ownX |}).
       pose (ownOrigin := @Build_view_problem_origin cf gc Σ problem Γ Y rY (sq typedR) (sq ownY) contexts).
       pose (origin := {| origin_request := problem; request_origin := ownOrigin |}).
       destruct (staged_value_total wfΣ hInj hHeads hNorm hComparison ds translated origin eq_refl)
         as [answer [valueGraph agreesV]].
       exists answer. split; [|exact agreesV].
       apply (engine_or_none _ _ _ computed). apply staged_split_graph_value. exact valueGraph. }
   destruct atX as [answer [continued agreesA]].
   exists answer. split.
   + eapply (engine_conversion_full_entry (staged_completed_view ds) universes
       (backend := staged_split_backend ds universes)) with (agreement := true).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact agreedGraph.
     * exact continued.
   + split.
     * intro accepted. destruct (proj1 agreesA accepted) as [converted]. apply sq.
       exact (conv_retarget (wfΣ := wfΣ) converted left).
     * intros [converted]. apply agreesA, sq.
       exact (conv_retarget (wfΣ := wfΣ) converted typedL).
 - exists false. split.
   + eapply (engine_conversion_full_entry (staged_completed_view ds) universes
       (backend := staged_split_backend ds universes)) with (agreement := false).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact agreedGraph.
     * apply hasdef_ret.
   + split; [discriminate|]. intros [converted]. exfalso.
     enough (c : ∥ cumulSpec0 typing Σ Γ Conv X Y (tSort rX) ∥) by (pose proof (proj2 agrees c); discriminate).
     apply sq.
     pose proof (typedAtA := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
     pose proof (typesR := ComputationalSoundness.typing_types_comparison wfΣ typedAtA typedR sorted).
     apply (conv_retarget (wfΣ := wfΣ) (A := tSort s) (B := tSort rX)); [|exact ownX].
     eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)| |exact typesR].
     exact (cumul_Sym typing Σ Γ Conv _ _ _ typesL).
Qed.

Theorem staged_entries_contract :
  direct_conversion_contract Σ (staged_completed_view ds) (staged_entries_model e ds universes).
Proof.
  constructor.
  - intros Γ A s typed.
    destruct verdict as [_ [_ vhead]].
    destruct (vhead Γ A s typed) as [engine [computed verdicts]].
    destruct engine as [raw|].
    + destruct (verdicts raw eq_refl) as [H [-> rest]].
      exists H. split; [|exact rest].
      exact (engine_or_some _ _ _ computed).
    + destruct (@direct_model_head_complete cf gc Σ (staged_completed_view ds) _
        (staged_direct_conversion_contract wfΣ hInj (PCUICNormalComparisonInduction.comparison_neutral_injectivity hComparison) hNorm hComparison ds translated) Γ A s typed)
        as [H [splitHead rest]].
      exists H. split; [|exact rest].
      exact (engine_or_none _ _ _ computed splitHead).
  - intros Γ t u A B s left right sorted.
    exact (staged_entries_conversion_total left right sorted).
Qed.
End StagedContract.

(** ** Engines *)

Definition entries_verdicts (assumptions : engine_assumption) (e : partial_entries) : Prop :=
  forall (cf : checker_flags) (gc : GuardChecker) (gcc : PCUICGuardSpecification.GuardCheckerCorrect)
    (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) (assumed : assumptions cf gc Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations),
    entries_verdict Σ e declarations.

Definition staged_entries_verdicts (assumptions : engine_assumption) (e : staged_partial_entries) : Prop :=
  forall (cf : checker_flags) (gc : GuardChecker) (gcc : PCUICGuardSpecification.GuardCheckerCorrect)
    (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) (assumed : assumptions cf gc Σ) ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds),
    entries_verdict Σ e ds.

Definition entries_conversion_engine (assumptions : engine_assumption) (e : partial_entries)
    (verdicts : entries_verdicts assumptions e)
    (se : staged_partial_entries) (staged_verdicts : staged_entries_verdicts assumptions se) : conversion_engine := {|
  engine_assumptions := assumptions;
  engine_model := entries_model e;
  engine_contract cf gc gcc Σ wfΣ retro hInj hNorm hComparison assumed declarations translated :=
    @entries_contract cf gc gcc Σ wfΣ retro hInj hNorm hComparison declarations translated e
      (verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated);
  engine_staged_model := staged_entries_model se;
  engine_staged_contract cf gc gcc Σ wfΣ retro hInj hNorm hComparison assumed ds translated :=
    @staged_entries_contract cf gc gcc Σ wfΣ retro hInj hNorm hComparison ds translated se
      (staged_verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed ds translated)
|}.

(** ** Agreement and staged views (as [ValueDirectModel]'s) *)

Definition agree_entries_verdicts (assumptions : engine_assumption) (e : partial_entries) : Prop :=
  forall (cf : checker_flags) (gc : GuardChecker) (gcc : PCUICGuardSpecification.GuardCheckerCorrect)
    (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) (assumed : assumptions cf gc Σ) declarations
    (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations),
    entries_verdict Σ e declarations.

Lemma agree_completed_entries assumptions e :
  agree_entries_verdicts assumptions e -> entries_verdicts assumptions e.
Proof.
  intros verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated.
  exact (verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations (StagedAgree.agree_trans translated)).
Qed.

(** The staged entries: the completed ones on the completed declarations
    below the pending block; none on a staged list of another shape. *)
Definition staged_view_entries (e : partial_entries) : staged_partial_entries := {|
  en_compare ds U Γ A s t u :=
    match StagedAgree.staged_engine_view ds with Some d => en_compare e d U Γ A s t u | None => p_ret None end;
  en_types ds U Γ A B :=
    match StagedAgree.staged_engine_view ds with Some d => en_types e d U Γ A B | None => p_ret None end;
  en_head ds U Γ A :=
    match StagedAgree.staged_engine_view ds with Some d => en_head e d U Γ A | None => p_ret None end
|}.

(** No answer at all: every verdict holds. *)
Lemma none_entries_verdict {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) :
  compare_verdict Σ (fun _ _ _ _ _ => p_ret None) /\ types_verdict Σ (fun _ _ _ => p_ret None) /\
  head_verdict Σ (fun _ _ => p_ret None).
Proof.
  split; [|split].
  - intros Γ A s t u _ _ _. exists None. split; [apply hasdef_ret|discriminate].
  - intros Γ A B s r _ _. exists None. split; [apply hasdef_ret|discriminate].
  - intros Γ A s _. exists None. split; [apply hasdef_ret|discriminate].
Qed.

Lemma agree_staged_entries assumptions e :
  agree_entries_verdicts assumptions e -> staged_entries_verdicts assumptions (staged_view_entries e).
Proof.
  intros verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed ds translated.
  unfold entries_verdict, staged_view_entries. cbn [en_compare en_types en_head].
  destruct (StagedAgree.staged_engine_view ds) as [declarations|] eqn:view.
  - exact (verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations
      (StagedAgree.staged_engine_view_agree _ _ _ translated view)).
  - exact (none_entries_verdict Σ).
Qed.

(** The value engines' obligation: as [ValueDirectModel.lazy_engine_verdicts]
    (no quotient freedom: the engines take the quotient steps themselves,
    WP-Q Q4). *)
Definition lazy_entries_verdicts (assumptions : engine_assumption) (e : partial_entries) : Prop :=
  forall (cf : checker_flags) (gc : GuardChecker) (gcc : LazyGuardCorrect)
    (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    (assumed : assumptions cf gc Σ) declarations
    (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations),
    entries_verdict Σ e declarations.

Lemma lazy_agree_entries assumptions e
    (stable : forall cf gc Σ, assumptions cf gc Σ -> ∥ @GuardRed1Stable cf gc ∥) :
  lazy_entries_verdicts assumptions e -> agree_entries_verdicts assumptions e.
Proof.
  intros verdicts cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated.
  destruct (stable cf gc Σ assumed) as [st].
  exact (verdicts cf gc {| lazy_guard_correct := gcc; lazy_guard_stable := st |} Σ wfΣ hInj hNorm hComparison
    assumed declarations translated).
Qed.
