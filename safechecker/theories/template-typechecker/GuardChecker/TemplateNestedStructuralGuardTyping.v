(* Distributed under the terms of the MIT license. *)
(** The nested test and the structural PCUIC instance have different
    acceptance criteria. Characterise exactly which part of the Template
    decision can be justified by this instance. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICFixObligation.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateCheckCompleteness TemplateRecovery
  TemplateDirectInductiveCorrectness TemplateConversionFoundations TemplateDirectCheckEliminations
  TemplateGuardSpecification TemplateRecursiveWellformed TemplateStaged.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard
  TemplateStructuralGuardTyping TemplateNestedStructuralGuard
  TemplateDirectListGuard TemplateDirectListGuardSoundness PCUICStructuralGuard
  PCUICGuardCorrectProofs PCUICFixShapeSkeletonCheck.
Import TemplateConversionContexts.
Local Existing Instance structural_guard_checker.
Set Default Goal Selector "!".

(** Inverting the typing rule through changes of type leaves the guard
    premise on the very same block. *)
Lemma structural_fix_typing_premises {cf : checker_flags}
    (Σ : global_env_ext) Γ defs n A :
  Σ ⨾ Γ ⊢ tFix defs n : A ->
  fix_guard Σ Γ defs /\
  ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ∥ /\
  ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ∥ /\
  ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ defs) ∥.
Proof.
  intro h. depind h; [|eauto..].
  split; [assumption|].
  split; [constructor; now apply All_def_type_of_c|].
  split; [constructor; now apply All_def_body_of_c|constructor; assumption].
Qed.

(** The original nested worker and its list-enabled variant, for
    comparison with the stricter direct dispatcher below. *)
Definition nested_guard_mode_view (list_steps : bool) : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix _ defs =>
      if is_cofix then false
      else template_fix_relevance_uniform defs &&
        (template_structural_fix_guard ds defs ||
         nested_structural_fix_guard_using list_steps ds defs) |}.

Definition nested_guard_mode (list_steps : bool) : TemplateGuardChecker :=
  guard_on_view (nested_guard_mode_view list_steps).

Lemma nested_guard_default :
  nested_guard_mode_view false = nested_structural_template_guard_view.
Proof. reflexivity. Qed.

Section Typed.
Variable list_steps : bool.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf structural_guard_checker}
  {Σ : global_env_ext} (wfΣ : wf Σ) (assumptions : direct_kernel_assumptions)
  (ds : template_staged_declarations) (Γ : context) (defs : mfixpoint)
  (translated : staged_declarations_translation Σ.1.(declarations) ds)
  (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) defs)
  (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs).
Local Abbreviation erased := (map template_erased_definition defs).
Local Abbreviation direct := (template_structural_fix_guard ds erased).

(** A failure of the direct check forces the annotated generator to
    fail too. This holds regardless of how the nested test decides. *)
Theorem no_direct_no_obligations :
  direct = false ->
  FixShape.fix_obligations Σ.1 defs = None.
Proof.
  intro failed.
  destruct (FixShape.fix_obligations Σ.1 defs) as [obs|] eqn:gen; [|reflexivity].
  exfalso.
  assert (guarded : fix_guard Σ Γ defs).
  { apply structural_guard_spec. exact (fix_obligations_skeleton _ _ _ gen). }
  pose proof (proj2 (template_structural_fix_guard_of_typed wfΣ assumptions
    ds Γ defs translated types bodies) guarded) as ok.
  congruence.
Qed.

Theorem nested_only_obligations_impossible :
  direct = false ->
  ~ ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ defs) ∥.
Proof.
  intros failed [typed].
  rewrite structural_obligations_spec in typed.
  change (All (on_obligation (typing Σ) Γ) (FixShape.fix_obligation_list Σ.1 defs)) in typed.
  unfold FixShape.fix_obligation_list in typed.
  rewrite (no_direct_no_obligations failed) in typed.
  inversion typed as [| ? ? [body _] _].
  exact (typing_annotation_mismatch body).
Qed.

(** The full decision does guarantee block well-formedness even when
    the nested alternative alone succeeded. *)
Theorem nested_structural_fix_guard_characterization univs udecl retro :
  @template_recursive_view_guard (nested_guard_mode_view list_steps) univs udecl retro ds
    false (trans_local Γ) erased = true ->
  wf_fixpoint Σ defs /\
  (fix_guard Σ Γ defs <-> direct = true) /\
  (direct = false ->
     nested_structural_fix_guard_using list_steps ds erased = true /\
     ~ ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ defs) ∥).
Proof.
  intro accepted.
  change ((template_fix_relevance_uniform erased &&
    (direct || nested_structural_fix_guard_using list_steps ds erased)) &&
    direct_wf_fixpoint ds erased = true) in accepted.
  apply Bool.andb_true_iff in accepted as [tested shape].
  split.
  - destruct (kernel_injectivity assumptions Σ wfΣ) as [inj].
    destruct (kernel_normalization assumptions Σ wfΣ) as [norm].
    exact (direct_wf_fixpoint_sound wfΣ inj norm translated types bodies shape).
  - split.
    + symmetry. exact (template_structural_fix_guard_of_typed wfΣ assumptions
        ds Γ defs translated types bodies).
    + intro failed. split.
      * apply Bool.andb_true_iff in tested as [_ test].
        now rewrite failed in test.
      * now apply nested_only_obligations_impossible.
Qed.
(** No change of the requested type or selected member can repair the
    failure of the direct check. *)
Corollary nested_only_untypable :
  direct = false ->
  forall n A, (Σ ⨾ Γ ⊢ tFix defs n : A) -> False.
Proof.
  intros failed n A typed.
  destruct (structural_fix_typing_premises _ _ _ _ _ typed)
    as [guarded [[sigs] [[terms] _]]].
  apply (template_structural_fix_guard_of_typed wfΣ assumptions
    ds Γ defs translated sigs terms) in guarded.
  congruence.
Qed.

(** A positive introduction rule when the annotated generator has
    actually produced minor premises and they have been checked.
    [generated] is a certificate on the original PCUIC terms. *)
Theorem nested_structural_fix_with_certificate univs udecl retro
    n decl obs :
  (use_cumulativity = false -> common_fix_result_sort Σ defs) ->
  wf_local Σ Γ ->
  nth_error defs n = Some decl ->
  @template_recursive_view_guard (nested_guard_mode_view list_steps) univs udecl retro ds
    false (trans_local Γ) erased = true ->
  FixShape.fix_obligations Σ.1 defs = Some obs ->
  All (on_obligation (typing Σ) Γ) obs ->
  Σ ⨾ Γ ⊢ tFix defs n : decl.(dtype).
Proof.
  intros sorts local member accepted generated checked.
  assert (shape : wf_fixpoint Σ defs).
  { exact (proj1 (nested_structural_fix_guard_characterization _ _ _ accepted)). }
  apply (type_Fix Σ Γ defs n decl).
  - now apply wf_local_c_of_wf_local.
  - apply structural_guard_spec. exact (fix_obligations_skeleton _ _ _ generated).
  - exact member.
  - exact (All_def_type_c_of types).
  - exact (All_def_body_c_of bodies).
  - exact (conj shape sorts).
  - rewrite structural_obligations_spec.
    change (All (on_obligation (typing Σ) Γ) (FixShape.fix_obligation_list Σ.1 defs)).
    unfold FixShape.fix_obligation_list. now rewrite generated.
Qed.
(** Among accepted blocks with well-typed definitions, checking the
    generated minor premises is both necessary and sufficient. *)
Theorem nested_structural_fix_typable_iff univs udecl retro n decl :
  (use_cumulativity = false -> common_fix_result_sort Σ defs) ->
  wf_local Σ Γ ->
  nth_error defs n = Some decl ->
  @template_recursive_view_guard (nested_guard_mode_view list_steps) univs udecl retro ds
    false (trans_local Γ) erased = true ->
  (∥ Σ ⨾ Γ ⊢ tFix defs n : decl.(dtype) ∥ <->
    exists obs, FixShape.fix_obligations Σ.1 defs = Some obs /\
      ∥ All (on_obligation (typing Σ) Γ) obs ∥).
Proof.
  intros sorts local member accepted. split.
  - intros [typed].
    destruct (structural_fix_typing_premises _ _ _ _ _ typed) as [_ [_ [_ [checked]]]].
    rewrite structural_obligations_spec in checked.
    change (All (on_obligation (typing Σ) Γ) (FixShape.fix_obligation_list Σ.1 defs)) in checked.
    unfold FixShape.fix_obligation_list in checked.
    destruct (FixShape.fix_obligations Σ.1 defs) as [obs|].
    + exists obs. exact (conj eq_refl (sq checked)).
    + inversion checked as [| ? ? [body _] _].
      destruct (typing_annotation_mismatch body).
  - intros [obs [generated [checked]]].
    exact (sq (nested_structural_fix_with_certificate _ _ _ _ _ _ sorts local member
      accepted generated checked)).
Qed.

(** The strict dispatcher still has the independent PCUIC shape guarantee.
    For the extra cases the call relation decreases, but this cannot supply
    the existing annotated minor obligations. *)
Theorem direct_list_fix_characterization univs udecl retro :
  @template_recursive_view_guard list_template_guard_view univs udecl retro ds
    false (trans_local Γ) erased = true ->
  wf_fixpoint Σ defs /\
  (fix_guard Σ Γ defs <-> direct = true) /\
  (direct = false ->
    (forall result, DirectListSoundness.certified result #|trans_local Γ| ds erased) /\
    FixShape.fix_obligations Σ.1 defs = None /\
    (forall n A, (Σ ⨾ Γ ⊢ tFix defs n : A) -> False)).
Proof.
  intro H. destruct (DirectListSoundness.recursive_guard_sound _ _ _ _ _ _ _ H)
    as (_ & U & shape & decision).
  split.
  - destruct (kernel_injectivity assumptions Σ wfΣ) as [inj].
    destruct (kernel_normalization assumptions Σ wfΣ) as [norm].
    exact (direct_wf_fixpoint_sound wfΣ inj norm translated types bodies shape).
  - split.
    + symmetry. exact (template_structural_fix_guard_of_typed wfΣ assumptions
        ds Γ defs translated types bodies).
    + intro failed. destruct decision as [original|(_ & cert & _)].
      * change (template_fix_relevance_uniform erased && direct &&
          direct_wf_fixpoint ds erased = true) in original.
        rewrite failed, Bool.andb_false_r in original. discriminate.
      * exact (conj cert (conj (no_direct_no_obligations failed)
          (nested_only_untypable failed))).
Qed.

End Typed.
