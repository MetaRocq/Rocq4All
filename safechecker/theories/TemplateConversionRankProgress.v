(* Distributed under the terms of the MIT license. *)
(** Runtime progress rules for the shared certificate order.

    The premise [earlier] is the induction hypothesis for strictly smaller
    tasks, not a global termination assumption. In particular singleton
    guards use exactly the two certificates retained by their caller. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine PCUICAnnotatedProjection
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound
  PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
  PCUICCertifiedComparisonOrder TemplateConversionRank TemplateConversionHeadOrder TemplateConversionSingletonProgress
  TemplateConversionReaderPlan TemplateConversionHeadProgress
  TemplateConversionFixProgress TemplateConversionHeadReduction TemplateConversionEnvironment
  PCUICFixArgumentRelevance
  TemplateMetadataCompleteness TemplateFixpointCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Progress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := Σ))
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_task_progress (task : template_task (Σ := Σ)) : Type :=
  match task with
  | task_head Γ t h => forall A, typing Σ Γ t A ->
      eventually (fun fuel => template_whnf declarations universes fuel
        (trans_local Γ) (trans t) = Some (trans h.(head_task_end)))
  | task_types Γ A B s _ =>
      eventually (fun fuel => ∑ answer,
        isconv_template_direct declarations universes fuel (trans_local Γ)
          (trans (tSort s)) (Sort.super s) (trans A) (trans B) = Some answer)
  | task_values Γ t u A s _ =>
      eventually (fun fuel => ∑ answer,
        isconv_template_direct declarations universes fuel (trans_local Γ)
          (trans A) s (trans t) (trans u) = Some answer)
  end.

(** The first two operations of a type comparison expose the operands.
    Both calls follow retained traces at a strictly smaller rank. *)
Lemma template_ranked_type_heads Γ A B s (parent : template_type_task (Σ := Σ) Γ A B s)
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) ->
    template_task_progress child) :
  ∑ left : template_head_task (Σ := Σ) Γ A,
  ∑ right : template_head_task (Σ := Σ) Γ B,
    template_task_progress (task_head Γ A left) *
    template_task_progress (task_head Γ B right).
Proof.
  destruct (template_type_left_head_smaller Γ A B s parent) as [left smaller_left].
  destruct (template_type_right_head_smaller Γ A B s parent) as [right smaller_right].
  exists left, right. split; apply earlier; assumption.
Qed.

(** Only relevance decides whether a value needs its type and subjects
    exposed. The source typing proof is passed on unchanged to each query. *)
Lemma template_ranked_value_heads Γ t u A s (parent : template_value_task (Σ := Σ) Γ t u A s)
  (nonproof : Sort.is_sprop s = false)
  (earlier : forall child, template_task_lt child (task_values Γ t u A s parent) ->
    template_task_progress child) :
  (∑ head : template_head_task (Σ := Σ) Γ A, template_task_progress (task_head Γ A head)) *
  (∑ head : template_head_task (Σ := Σ) Γ t, template_task_progress (task_head Γ t head)) *
  (∑ head : template_head_task (Σ := Σ) Γ u, template_task_progress (task_head Γ u head)).
Proof.
  destruct (template_value_type_head_smaller Γ t u A s parent nonproof) as [type_head smaller_type].
  destruct (template_value_left_head_smaller Γ t u A s parent nonproof) as [left smaller_left].
  destruct (template_value_right_head_smaller Γ t u A s parent nonproof) as [right smaller_right].
  split; [split|]; eexists; apply earlier; eassumption.
Qed.

Lemma template_retained_singleton_guard Γ ci p c brs
  (d : C.irrelevant_case_data Σ Γ ci p c brs) :
  (eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel (trans_local (C.ic_context d))
      (trans (tSort d.(C.ic_sort))) (Sort.super d.(C.ic_sort))
      (trans (C.ic_left d)) (trans (C.ic_right d)) = Some answer)) ->
  eventually (fun fuel => ∑ answer,
    template_compare_with fuel (template_compare_worker declarations universes fuel)
      (trans_local (C.ic_context d))
      (Ast.tSort (singleton_plan_sort (template_certified_singleton_plan wfΣ translated d)))
      (Sort.super (singleton_plan_sort (template_certified_singleton_plan wfΣ translated d)))
      (trans (singleton_plan_left (template_certified_singleton_plan wfΣ translated d)))
      (trans (singleton_plan_right (template_certified_singleton_plan wfΣ translated d))) = Some answer).
Proof.
  intros [bound complete]. exists bound. intros fuel enough.
  destruct (complete fuel enough) as [answer computed]. exists answer.
  rw template_certified_singleton_plan_left template_certified_singleton_plan_right.
  rw (template_compare_type_sort_irrelevant declarations universes fuel _ _ d.(C.ic_sort)).
  exact computed.
Qed.

Lemma template_ranked_singleton_step Γ ci p c brs
  (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
  (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
  (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
  (equal : normal_form_eqb Σ nl nr = true) w (rest : C.whred Σ Γ (C.ic_reduct d) w)
  (stop : C.whnf Σ Γ w)
  (earlier : forall child, template_task_lt child
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := w;
         head_task_red := C.dn_red_step Σ Γ _ _ w
           (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest;
         head_task_stop := stop |}) -> template_task_progress child) :
  template_task_progress
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := w;
         head_task_red := C.dn_red_step Σ Γ _ _ w
           (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest;
         head_task_stop := stop |}).
Proof.
  intros A typed.
  pose (plan := template_certified_singleton_plan wfΣ translated d).
  pose proof (guard_progress := earlier _
    (template_step_guard_smaller Γ ci p c brs d nl nr left right equal w rest stop)).
  pose proof (reduct_progress := earlier _
    (template_head_reduct_smaller Γ _ _ w
      (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest stop)).
  apply (template_certified_singleton_iota_progress wfΣ hInj hNorm hComparison
    guards compatible translated d plan left right equal (trans w)).
  - exact (template_retained_singleton_guard Γ ci p c brs d guard_progress).
  - apply (reduct_progress A).
    exact (template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed
      (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal)).
Qed.

Lemma template_ranked_singleton_stop Γ ci p c brs
  (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
  (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
  (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
  (different : normal_form_eqb Σ nl nr = false)
  (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs))
  (earlier : forall child, template_task_lt child
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := tCase ci p c brs; head_task_red := red;
         head_task_stop := C.dn_whnf_ne Σ Γ _
           (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different) |}) ->
    template_task_progress child) :
  template_task_progress
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := tCase ci p c brs; head_task_red := red;
         head_task_stop := C.dn_whnf_ne Σ Γ _
           (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different) |}).
Proof.
  intros A typed.
  pose (plan := template_certified_singleton_plan wfΣ translated d).
  pose proof (guard_progress := earlier _
    (template_stuck_guard_smaller Γ ci p c brs d nl nr left right different red)).
  apply (template_certified_singleton_stuck_progress wfΣ hInj hNorm hComparison
    guards compatible translated d plan left right different).
  exact (template_retained_singleton_guard Γ ci p c brs d guard_progress).
Qed.

(** An endpoint only invokes guards contained in its neutral certificate.
    Their bounds are local to that certificate, including underneath a
    relevant match, a projection, and a blocked recursive argument. *)
Definition template_endpoint_guard_budget bound : Type :=
  forall Γ A B s (task : template_type_task (Σ := Σ) Γ A B s),
    template_type_task_size task < bound -> template_task_progress (task_types Γ A B s task).

Lemma template_endpoint_guard_budget_weaken small large : small <= large ->
  template_endpoint_guard_budget large -> template_endpoint_guard_budget small.
Proof. intros bounded ready Γ A B s task smaller. apply ready. lia. Qed.

Definition template_ranked_neutral_endpoint_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whne Γ t => fun cert =>
      template_endpoint_guard_budget (S (S (csize cert))) ->
      forall T, typing Σ Γ t T ->
      template_neutral_endpoint_progress (declarations := declarations) universes Γ t
  | _ => fun _ => unit
  end cert.

Theorem template_ranked_neutral_endpoint j (cert : C.certified_derivation Σ j) :
  template_ranked_neutral_endpoint_statement j cert.
Proof.
 induction cert; cbn [template_ranked_neutral_endpoint_statement] in *; try exact tt.
 - intros ready T typed. clear ready. apply template_neutral_endpoint_spine. intro args.
   destruct (nth_error Γ i) as [decl|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   exact (template_assumption_spine_eventually (declarations := declarations) universes Γ i decl args selected empty).
 - intros ready T typed. apply template_neutral_endpoint_spine. intro args.
   exact (template_axiom_spine_eventually wfΣ translated universes Γ c u decl args d e).
 - intros ready T typed.
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   destruct (IHcert child_ready _ function) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   cbn [trans]. rw AstUtils.mkApps_app. exact (spine e (trans a :: args)).
 - intros ready U typed.
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   destruct (IHcert child_ready T t) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_relevant_case_spine_eventually wfΣ translated universes Γ ci p c brs mdecl idecl args
     d e cert bare).
 - intros ready T typed.
   pose (plan := template_certified_singleton_plan wfΣ translated d).
   pose (guard_task := ({| type_task_left := cert1; type_task_right := cert2 |} :
     template_type_task (Σ := Σ) (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort))).
   assert (smaller : template_type_task_size guard_task <
     S (S (S (csize cert1 + csize cert2)))).
   { change (csize cert1 + csize cert2 < S (S (S (csize cert1 + csize cert2)))). lia. }
   pose proof (compared := template_retained_singleton_guard Γ ci p c brs d
     (ready _ _ _ _ guard_task smaller)).
   pose proof (bare := template_certified_singleton_stuck_progress wfΣ hInj hNorm hComparison
     guards compatible translated d plan cert1 cert2 e compared).
   apply template_neutral_endpoint_spine. intro args.
   apply template_ordinary_spine_eventually; try reflexivity. exact bare.
 - intros ready T typed. clear ready. apply template_neutral_endpoint_spine. intro args. subst brs.
   exact (template_empty_case_spine_eventually wfΣ translated universes Γ ci p c mdecl idecl args d e e0).
 - intros ready T typed.
   destruct (annotated_projection_inversion typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   destruct (IHcert child_ready _ scrutinee) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_projection_spine_eventually (Σ := Σ) (declarations := declarations)
     universes Γ p u pars s c args cert bare).
 - intros ready T typed.
   change (template_neutral_endpoint_progress (declarations := declarations) universes Γ (mkApps (tFix mfix idx) [])).
   apply template_fix_endpoint_spine.
   change (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (tFix mfix idx)) = Some (trans (tFix mfix idx)))).
   exists 1. intros [|fuel] enough; [lia|reflexivity].
 - intros ready T typed. apply template_fix_endpoint_spine.
   exact (template_short_fix_eventually (declarations := declarations) universes Γ mfix idx args narg fn e e0).
 - intros ready T typed.
   change (template_endpoint_guard_budget (S (S (S (csize cert))))) in ready.
   destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   pose proof (relevance := template_fix_relevance_typed wfΣ hInj typed e selected argument sorted).
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   apply template_fix_endpoint_spine.
   destruct (relevance_of_sort annot.(aa_sdom)).
   + exact (template_stuck_fix_eventually universes Γ mfix idx args narg fn annot
       e selected cert relevance (IHcert child_ready _ argument).1).
   + exact (template_irrelevant_fix_eventually universes Γ mfix idx args narg fn annot
       e selected relevance).
 - intros ready T typed. apply template_fix_endpoint_spine.
   exact (template_typed_irrelevant_fix_progress wfΣ hInj universes Γ mfix idx args T narg fn a Targ
     typed e e0 t i).
Qed.

Theorem template_ranked_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
  (earlier : forall child, template_task_lt child
    (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
      head_task_stop := normal |}) -> template_task_progress child) :
  template_task_progress
    (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
      head_task_stop := normal |}).
Proof.
  intros A typed. unfold C.whnf in normal. depelim normal.
  all: try solve [exists 1; intros [|fuel] enough; [lia|reflexivity]].
  - assert (ready : template_endpoint_guard_budget (S (S (csize normal)))).
    { intros Δ X Y s task smaller. apply earlier. left.
      change (template_type_task_size task < S (S (csize normal))). exact smaller. }
    exact (template_ranked_neutral_endpoint _ normal ready _ typed).1.
  - exists 2. intros [|[|fuel]] enough; try lia.
    exact (template_whnf_inductive universes fuel Γ i u args).
  - exists 2. intros [|[|fuel]] enough; try lia.
    exact (template_whnf_constructor universes fuel Γ i k u args).
  - exists 2. intros [|[|fuel]] enough; try lia.
    apply template_whnf_cofix_spine.
Qed.
End Progress.
