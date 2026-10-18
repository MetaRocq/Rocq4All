(* Distributed under the terms of the MIT license. *)
(** Reader dependencies for fixpoint relevance and recursive-argument inspection. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionTranslation TemplateConversionApplication TemplateConversionHeadProgress
 TemplateConversionReaderProgress TemplateConversionReaderPlan TemplateConversionCongruenceProgress
 TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section ReaderPlans.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Record template_argument_reader_plan Γ arg : Type := {
 argument_plan_type : term;
 argument_plan_sort : sort;
 argument_plan_typing : typing Σ Γ arg argument_plan_type;
 argument_plan_sorting : typing Σ Γ argument_plan_type (tSort argument_plan_sort);
 argument_plan_queries : list (template_packed_query (Σ := Σ));
 argument_plan_run : template_queries_complete declarations universes argument_plan_queries ->
   eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ)
     (trans arg) = Some (trans argument_plan_type)) *
   eventually (fun fuel => template_sort declarations universes fuel (trans_local Γ)
     (trans argument_plan_type) = Some argument_plan_sort)
}.
End ReaderPlans.
Arguments argument_plan_type {cf Σ declarations universes Γ arg} _.
Arguments argument_plan_sort {cf Σ declarations universes Γ arg} _.
Arguments argument_plan_typing {cf Σ declarations universes Γ arg} _.
Arguments argument_plan_sorting {cf Σ declarations universes Γ arg} _.
Arguments argument_plan_queries {cf Σ declarations universes Γ arg} _.
Arguments argument_plan_run {cf Σ declarations universes Γ arg} _ _.

Section FiniteReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Theorem template_argument_finite_plan {Γ arg T} (typed : typing Σ Γ arg T) :
 template_argument_reader_plan (Σ := Σ) declarations universes Γ arg.
Proof.
 destruct (template_reader_finite_plan wfΣ hInj hNorm declarations universes translated arg Γ T typed)
   as [X inferred queriesA readA].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 destruct (template_sort_finite_plan wfΣ hInj hNorm declarations universes translated sortedX)
   as [sr sorted queriesS readS].
 refine {| argument_plan_type := X; argument_plan_sort := sr;
   argument_plan_typing := inferred; argument_plan_sorting := sorted;
   argument_plan_queries := queriesA ++ queriesS |}.
 intro ready. split.
 - exact (readA (template_queries_left _ _ _ _ ready)).
 - exact (readS (template_queries_right _ _ _ _ ready)).
Qed.

Lemma template_argument_plan_relevant {Γ arg T}
 (typed : typing Σ Γ arg T) (relevant : is_relevant typing Σ Γ T)
 (plan : template_argument_reader_plan (Σ := Σ) declarations universes Γ arg) :
 Sort.is_sprop (argument_plan_sort plan) = false.
Proof.
 destruct relevant as [s [sorted relevant]].
 rw -(template_assigned_sort_relevance wfΣ hInj hNorm typed (argument_plan_typing plan)
   sorted (argument_plan_sorting plan)).
 destruct s; try reflexivity. discriminate relevant.
Qed.

Theorem template_fix_irrelevant_finite_plan Γ ds idx args narg body a Targ
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (argument : typing Σ Γ a.(aa_arg) Targ) (irrelevant : is_irrelevant typing Σ Γ Targ) :
 {queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args)))}.
Proof.
 pose (plan := template_argument_finite_plan argument).
 exists (argument_plan_queries plan). intro ready.
 destruct (argument_plan_run plan ready) as [read sorted].
 destruct irrelevant as [s [old_sorted irrelevant]].
 assert (proof_sort : Sort.is_sprop (argument_plan_sort plan) = true).
 { rw -(template_assigned_sort_relevance wfΣ hInj hNorm argument (argument_plan_typing plan)
     old_sorted (argument_plan_sorting plan)).
   destruct s; try reflexivity; discriminate irrelevant. }
 exact (template_irrelevant_fix_eventually universes Γ ds idx args narg body a _ _
   unfolded selected proof_sort read sorted).
Qed.

Theorem template_fix_stuck_finite_plan Γ ds idx args narg body a Targ
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (argument : typing Σ Γ a.(aa_arg) Targ) (neutral : C.whne Σ Γ a.(aa_arg)) :
 {queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans a.(aa_arg)) = Some (trans a.(aa_arg))) ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args)))}.
Proof.
 pose (plan := template_argument_finite_plan argument).
 exists (argument_plan_queries plan). intros ready exposed.
 destruct (argument_plan_run plan ready) as [read sorted].
 exact (template_stuck_fix_eventually universes Γ ds idx args narg body a _ _
   unfolded selected neutral read sorted exposed).
Qed.
End FiniteReaders.

Section RawArguments.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Local Lemma recursive_argument_parts {X} (pre : list X) arg suffix :
 nth_error (pre ++ arg :: suffix) #|pre| = Some arg /\
 firstn #|pre| (pre ++ arg :: suffix) = pre /\
 skipn (S #|pre|) (pre ++ arg :: suffix) = suffix.
Proof.
 induction pre as [|x pre ih]; cbn; [auto|]. destruct ih as [selected [prefix tail]].
 repeat split; congruence.
Qed.

Lemma template_recursive_argument_step_equal fuel Γ ds idx body pre arg arg' suffix X Y sx sy
 (unfolded : template_unfold false ds idx = Some (#|pre|, body))
 (read_left : template_infer declarations universes fuel Γ arg = Some X)
 (sort_left : template_sort declarations universes fuel Γ X = Some sx)
 (read_right : template_infer declarations universes fuel Γ arg' = Some Y)
 (sort_right : template_sort declarations universes fuel Γ Y = Some sy)
 (left_relevant : Sort.is_sprop sx = false) (right_relevant : Sort.is_sprop sy = false)
 (same : template_whnf declarations universes fuel Γ arg = template_whnf declarations universes fuel Γ arg') :
 template_application_step (template_whnf declarations universes fuel)
   (template_infer declarations universes fuel) (template_sort declarations universes fuel)
   Γ (Ast.tFix ds idx) (pre ++ arg :: suffix) =
 template_application_step (template_whnf declarations universes fuel)
   (template_infer declarations universes fuel) (template_sort declarations universes fuel)
   Γ (Ast.tFix ds idx) (pre ++ arg' :: suffix).
Proof.
 destruct (recursive_argument_parts pre arg suffix) as [selected [prefix tail]].
 destruct (recursive_argument_parts pre arg' suffix) as [selected' [prefix' tail']].
 unfold template_application_step. rw unfolded selected selected' read_left read_right sort_left sort_right
   left_relevant right_relevant same prefix prefix' tail tail'. reflexivity.
Qed.

Lemma template_whnf_fix_arguments_next fuel Γ ds idx pre arg suffix :
 template_whnf declarations universes (S (S fuel)) Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix)) =
 template_application_step (template_whnf declarations universes (S fuel))
   (template_infer declarations universes (S fuel)) (template_sort declarations universes (S fuel))
   Γ (Ast.tFix ds idx) (pre ++ arg :: suffix).
Proof. destruct pre; reflexivity. Qed.
End RawArguments.


Section ArgumentCongruence.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

(** Inferred argument types may change through reduction. Once both sort
    readings are relevant, only the common argument head affects dispatch. *)
Theorem template_fix_argument_finite_plan Γ ds idx pre a suffix a' body Targ
 (unfolded : unfold_fix ds idx = Some (#|pre|, body))
 (left : typing Σ Γ a.(aa_arg) Targ) (right : typing Σ Γ a' Targ)
 (relevant : is_relevant typing Σ Γ Targ) :
 {queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   template_head_eventually_equal declarations universes (trans_local Γ) (trans a.(aa_arg)) (trans a') ->
   template_head_eventually_equal declarations universes (trans_local Γ)
     (trans (mkApps (tFix ds idx) (pre ++ a :: suffix)))
     (trans (mkApps (tFix ds idx) (pre ++ template_replace_argument a a' :: suffix)))}.
Proof.
 pose (planL := template_argument_finite_plan wfΣ hInj hNorm translated universes left).
 pose (planR := template_argument_finite_plan wfΣ hInj hNorm translated universes right).
 exists (argument_plan_queries planL ++ argument_plan_queries planR).
 intros ready same.
 destruct (argument_plan_run planL (template_queries_left _ _ _ _ ready)) as [readL sortL].
 destruct (argument_plan_run planR (template_queries_right _ _ _ _ ready)) as [readR sortR].
 pose proof (relL := template_argument_plan_relevant wfΣ hInj hNorm universes left relevant planL).
 pose proof (relR := template_argument_plan_relevant wfΣ hInj hNorm universes right relevant planR).
 destruct (eventually_pair _ _ (eventually_pair _ _ readL sortL)
   (eventually_pair _ _ (eventually_pair _ _ readR sortR) same)) as [bound complete].
 exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 destruct (complete (S fuel) ltac:(lia)) as [[readL' sortL'] [[readR' sortR'] same']].
 rw !trans_mkApps !map_app.
 change (template_whnf declarations universes (S (S fuel)) (trans_local Γ)
   (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a.(aa_arg) :: map (fun a => trans a.(aa_arg)) suffix)) =
   template_whnf declarations universes (S (S fuel)) (trans_local Γ)
   (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a' :: map (fun a => trans a.(aa_arg)) suffix))).
 rw !template_whnf_fix_arguments_next.
 refine (template_recursive_argument_step_equal declarations universes (S fuel) (trans_local Γ)
   _ idx (trans body) _ _ _ _ _ _ _ _ _ readL' sortL' readR' sortR' relL relR same').
 now rw trans_unfold_fix unfolded /= length_map.
Qed.
End ArgumentCongruence.
