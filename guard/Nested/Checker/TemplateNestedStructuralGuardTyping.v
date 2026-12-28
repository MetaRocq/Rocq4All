(* Distributed under the terms of the MIT license. *)
(** The nested test and the structural PCUIC instance have different
    acceptance criteria. Characterise exactly which part of the Template
    decision can be justified by this instance. *)
From Equations Require Import Equations.
From MetaRocq.PCUIC.Conversion Require PCUICFixDomainTyping.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICFixObligation.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateCheckCompleteness TemplateRecovery
  TemplateDirectInductiveCorrectness TemplateConversionFoundations TemplateDirectCheckEliminations
  TemplateGuardSpecification TemplateGuardReadback TemplateRecursiveWellformed TemplateStaged.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard
  TemplateStructuralGuardTyping TemplateNestedStructuralGuard
  TemplateLeanGuard TemplateDirectListGuard TemplateDirectListGuardSoundness PCUICStructuralGuard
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
Definition nested_guard_mode (list_steps : bool) : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix _ defs =>
      if is_cofix then false
      else template_fix_relevance_uniform defs &&
        (template_structural_fix_guard ds defs ||
         nested_structural_fix_guard_using list_steps ds defs) |}.

Lemma nested_guard_default :
  nested_guard_mode false = nested_structural_template_guard.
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
  @template_recursive_guard (nested_guard_mode list_steps) univs udecl retro ds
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
  wf_local Σ Γ ->
  nth_error defs n = Some decl ->
  @template_recursive_guard (nested_guard_mode list_steps) univs udecl retro ds
    false (trans_local Γ) erased = true ->
  FixShape.fix_obligations Σ.1 defs = Some obs ->
  All (on_obligation (typing Σ) Γ) obs ->
  ∥ Σ ⨾ Γ ⊢ tFix defs n : decl.(dtype) ∥.
Proof.
  intros local member accepted generated checked.
  assert (shape : wf_fixpoint Σ defs).
  { exact (proj1 (nested_structural_fix_guard_characterization _ _ _ accepted)). }
  destruct (kernel_injectivity assumptions Σ wfΣ) as [inj].
  destruct (kernel_normalization assumptions Σ wfΣ) as [norm].
  assert (guarded : fix_guard Σ Γ defs).
  { apply structural_guard_spec. exact (fix_obligations_skeleton _ _ _ generated). }
  assert (obligations : All (on_obligation (typing Σ) Γ) (guard_obligations Σ defs)).
  { rewrite structural_obligations_spec.
    change (All (on_obligation (typing Σ) Γ) (FixShape.fix_obligation_list Σ.1 defs)).
    unfold FixShape.fix_obligation_list. now rewrite generated. }
  apply sq. apply (type_Fix Σ Γ defs n decl).
  - now apply wf_local_c_of_wf_local.
  - exact guarded.
  - exact member.
  - exact (All_def_type_c_of types).
  - exact (All_def_body_c_of bodies).
  - exact shape.
  - exact obligations.
  - exact (PCUICFixDomainTyping.domain_obligations_typed wfΣ norm inj Γ defs guarded
      obligations bodies).
Qed.
(** Among accepted blocks with well-typed definitions, checking the
    generated minor premises is both necessary and sufficient. *)
Theorem nested_structural_fix_typable_iff univs udecl retro n decl :
  wf_local Σ Γ ->
  nth_error defs n = Some decl ->
  @template_recursive_guard (nested_guard_mode list_steps) univs udecl retro ds
    false (trans_local Γ) erased = true ->
  (∥ Σ ⨾ Γ ⊢ tFix defs n : decl.(dtype) ∥ <->
    exists obs, FixShape.fix_obligations Σ.1 defs = Some obs /\
      ∥ All (on_obligation (typing Σ) Γ) obs ∥).
Proof.
  intros local member accepted. split.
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
    exact (nested_structural_fix_with_certificate _ _ _ _ _ _ local member
      accepted generated checked).
Qed.

(** The strict dispatcher still has the independent PCUIC shape guarantee.
    For the extra cases the call relation decreases, but this cannot supply
    the existing annotated minor obligations. *)
Theorem direct_list_fix_characterization univs udecl retro :
  @template_recursive_guard list_template_guard univs udecl retro ds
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

(** On the direct cast view, Lean first instantiates recursor rules.
    When this preserves the structural test, the only extra acceptance
    comes from the descent check. No guard acceptance is assumed. *)
Section Lean.
Variable source : TemplateBasicAst.mfixpoint Ast.term.
Hypothesis readback : template_guard_view Σ ds source = erased.
Local Abbreviation rules := (LeanGuard.block erased).
Local Abbreviation descent := (DirectList.guard #|trans_local Γ| ds rules).
Hypothesis stable : template_structural_fix_guard ds rules = direct.

Theorem lean_guard_view_iff :
  @template_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (template_guard_view Σ ds source) = true <->
  template_fix_relevance_uniform rules = true /\ (fix_guard Σ Γ defs \/ descent = true).
Proof.
  rewrite readback, <- (template_structural_fix_guard_of_typed wfΣ assumptions
    ds Γ defs translated types bodies), <- stable.
  cbn [template_guard lean_template_guard list_template_guard].
  unfold list_guard_route. cbn [negb andb].
  destruct (template_fix_relevance_uniform rules),
    (template_structural_fix_guard ds rules), descent,
    (DirectList.cases_only #|trans_local Γ| ds rules); intuition discriminate.
Qed.

Theorem lean_recursive_guard_view_iff :
  @template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (template_guard_view Σ ds source) = true <->
  (template_fix_relevance_uniform rules = true /\ (fix_guard Σ Γ defs \/ descent = true)) /\
  wf_fixpoint Σ defs.
Proof.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [inj].
  destruct (kernel_normalization assumptions Σ wfΣ) as [norm].
  unfold template_recursive_guard.
  rewrite Bool.andb_true_iff, lean_guard_view_iff, readback.
  rewrite (direct_wf_fixpoint_agrees wfΣ inj norm translated types bodies).
  reflexivity.
Qed.

(** The two guards agree on blocks with uniform relevance for which
    the descent check adds no new success. *)
Corollary lean_structural_guard_view_iff
    (uniform : template_fix_relevance_uniform rules = true)
    (no_extra : direct = false -> descent = false) :
  @template_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (template_guard_view Σ ds source) = true <->
  fix_guard Σ Γ defs.
Proof.
  rewrite lean_guard_view_iff, <- (template_structural_fix_guard_of_typed wfΣ assumptions
    ds Γ defs translated types bodies), uniform.
  destruct direct; [tauto|rewrite (no_extra eq_refl); intuition discriminate].
Qed.

(** On uniform blocks the extra path is also the only obstruction. *)
Theorem lean_structural_agreement_iff
    (uniform : template_fix_relevance_uniform rules = true) :
  (@template_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local Γ) (template_guard_view Σ ds source) = true <->
    fix_guard Σ Γ defs) <-> (direct = false -> descent = false).
Proof.
  split; [|exact (lean_structural_guard_view_iff uniform)].
  intros agree failed. destruct descent eqn:extra; [|reflexivity].
  assert (guarded : fix_guard Σ Γ defs).
  { apply agree, lean_guard_view_iff. exact (conj uniform (or_intror extra)). }
  apply (template_structural_fix_guard_of_typed wfΣ assumptions
    ds Γ defs translated types bodies) in guarded. congruence.
Qed.
End Lean.
End Typed.

(** Both policies reject cofixpoints, independently of reannotation. *)
Lemma lean_structural_cofix_view_iff (Σ : global_env_ext) ds Γ source defs :
  @template_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds true (trans_local Γ) (template_guard_view Σ ds source) = true <->
  @cofix_guard structural_guard_checker Σ Γ defs.
Proof.
  unfold cofix_guard. rewrite structural_guard_spec. reflexivity.
Qed.

(** Exact restriction for the Lean/structural pair. It allows rules to
    change the structural decision, provided the other path compensates.
    The second implication alone suffices for soundness. *)
Section LeanDomain.
Import TemplateGuardReadback.
Local Existing Instance lean_template_guard.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf structural_guard_checker}
  (assumptions : direct_kernel_assumptions).

Definition lean_structural_domain : block_restriction :=
  fun _ ds co Γ _ defs =>
    if co then True else
    let erased := map template_erased_definition defs in
    let rules := LeanGuard.block erased in
    let direct := template_structural_fix_guard ds erased in
    let after := template_structural_fix_guard ds rules in
    let uniform := template_fix_relevance_uniform rules in
    let descent := DirectList.guard #|trans_local Γ| ds rules in
    (direct = true -> uniform = true /\ (after = true \/ descent = true)) /\
    (uniform = true -> direct = false -> after = false /\ descent = false).

Lemma lean_structural_domain_iff (Σ : global_env_ext) ds co Γ source defs
    (well : wf Σ) (tr : staged_declarations_translation Σ.1.(declarations) ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) defs)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs)
    (same : template_guard_view Σ ds source = map template_erased_definition defs) :
  (template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds co
     (trans_local Γ) (template_guard_view Σ ds source) = true <->
     if co then cofix_guard Σ Γ defs else fix_guard Σ Γ defs) <->
  lean_structural_domain Σ ds co Γ source defs.
Proof.
  destruct co.
  - split; [intros _; exact I|intros _; apply lean_structural_cofix_view_iff].
  - rewrite same, <- (template_structural_fix_guard_of_typed well assumptions ds Γ defs tr types bodies).
    unfold lean_structural_domain. cbn [template_guard lean_template_guard list_template_guard].
    unfold list_guard_route. cbn [negb andb].
    set (erased := map template_erased_definition defs).
    set (rules := LeanGuard.block erased).
    destruct (template_fix_relevance_uniform rules),
      (template_structural_fix_guard ds erased), (template_structural_fix_guard ds rules),
      (DirectList.guard #|trans_local Γ| ds rules), (DirectList.cases_only #|trans_local Γ| ds rules);
      intuition discriminate.
Qed.

Theorem lean_structural_compatible_on :
  @guard_compatible_on cf structural_guard_checker pc pst gcc lean_template_guard
    lean_structural_domain.
Proof.
  intros Σ ds co Γ source out well inj norm cmp tr local [[[domain _] types] bodies] same _.
  exact (proj2 (lean_structural_domain_iff Σ ds co Γ source out well tr types bodies same) domain).
Qed.
End LeanDomain.
