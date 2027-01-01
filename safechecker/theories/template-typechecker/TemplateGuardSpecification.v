(* Distributed under the terms of the MIT license. *)
(** * The guard condition on Template recursive blocks

    The guard of PCUIC recursive blocks is a parameter of the development
    ([GuardChecker] in [PCUICGuard]), as [checker_flags]. The
    direct checker works on Template syntax, so this file declares a class of
    decidable guards on Template recursive blocks, seen in a staged Template
    environment. [TemplateGuardCorrespondence] relates acceptance to the
    PCUIC guard after the declarations and bodies have been checked.
    [TemplateGuardViewCorrespondence] supplies the simpler contract for guards
    on adapted syntax. [TemplateGuardCoincide] implies that contract through
    unconditional agreement on PCUIC erasures, and [guard_on_view] derives
    correspondence for guards receiving the original Template block.

    The correspondence concerns guard acceptance alone.
    The kernel's syntactic restrictions on recursive blocks ([wf_fixpoint],
    [wf_cofixpoint]: the recursive argument and the block recursed on) are
    decided independently of the guard by [TemplateRecursiveWellformed], and
    [template_recursive_guard] below conjoins the two; it is what the direct
    checker runs, and its soundness and completeness follow from the
    typed guard correspondence and the agreement of the restrictions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateStaged
  TemplateDirectInductive TemplateDirectCheckEliminations TemplateDirectCheckCompleteness
  TemplateRecursiveWellformed TemplateDirectUniverseLevels TemplateDirectCheck TemplateDirectConversionModel.
Set Default Goal Selector "!".

(* A guard checker on Template recursive blocks, a parameter as [checker_flags] *)
Class TemplateGuardChecker := { template_guard : direct_staged_guard }.

(** The original block is passed to the executable guard. Guards that use
    the checker's adapted syntax can be lifted by [guard_on_view]. *)
Definition staged_term_guard_view univs udecl ds :=
  @direct_cast_view (staged_completed_view ds)
    (TemplateDirectConversionModel.staged_direct_signatures ds)
    (TemplateDirectCheck.direct_instanceb
      (TemplateDirectUniverseLevels.direct_ext_levels univs udecl)
      (TemplateDirectUniverseLevels.direct_ext_constraints univs udecl)).

Definition template_guard_view (Σ : global_env_ext) ds
    (raw : TemplateBasicAst.mfixpoint Ast.term) :=
  map (TemplateBasicAst.map_def
    (staged_term_guard_view Σ.1.(universes) Σ.2 ds)
    (staged_term_guard_view Σ.1.(universes) Σ.2 ds)) raw.

Definition guard_on_view (guard : TemplateGuardChecker) : TemplateGuardChecker :=
  {| template_guard := fun univs udecl retro ds co Γ raw =>
      @template_guard guard univs udecl retro ds co Γ
        (map (TemplateBasicAst.map_def (staged_term_guard_view univs udecl ds)
          (staged_term_guard_view univs udecl ds)) raw) |}.

(** Fix and CoFix correspondence can be supplied independently. Each states
    the guard alone, under the same translation hypothesis. *)
Record TemplateFixGuardCoincide `{checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker} := {
  template_fix_guard_coincides (Σ : global_env_ext) ds Γ mfix :
    staged_declarations_translation Σ.1.(declarations) ds ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false
      (trans_local Γ) (map template_erased_definition mfix) = true <->
    fix_guard Σ Γ mfix
}.

Record TemplateCofixGuardCoincide `{checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker} := {
  template_cofix_guard_coincides (Σ : global_env_ext) ds Γ mfix :
    staged_declarations_translation Σ.1.(declarations) ds ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds true
      (trans_local Γ) (map template_erased_definition mfix) = true <->
    cofix_guard Σ Γ mfix
}.

(** The public correspondence packages evidence for both kinds. *)
Class TemplateGuardCoincide `{checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker} := {
  template_fix_guard_coincide : TemplateFixGuardCoincide;
  template_cofix_guard_coincide : TemplateCofixGuardCoincide
}.

(** The two kinds at once. *)
Lemma template_guard_coincides `{checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker}
    {tgco : TemplateGuardCoincide} (Σ : global_env_ext) ds is_cofix Γ mfix :
  staged_declarations_translation Σ.1.(declarations) ds ->
  template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds is_cofix
    (trans_local Γ) (map template_erased_definition mfix) = true <->
  if is_cofix then cofix_guard Σ Γ mfix else fix_guard Σ Γ mfix.
Proof.
  destruct is_cofix.
  - exact (@template_cofix_guard_coincides H gc pc pst tgc
      (@template_cofix_guard_coincide H gc pc pst tgc tgco) Σ ds Γ mfix).
  - exact (@template_fix_guard_coincides H gc pc pst tgc
      (@template_fix_guard_coincide H gc pc pst tgc tgco) Σ ds Γ mfix).
Qed.

(** A Template guard may validate the erased shape while PCUIC also inspects
    typing annotations. The checker supplies the typing premises before applying
    the rule for the entire recursive block. *)
Class TemplateGuardViewCorrespondence {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker} := {
  template_guard_view_acceptance_sound (Σ : global_env_ext) ds (is_cofix : bool) Γ mfix :
    wf Σ ->
    staged_declarations_translation Σ.1.(declarations) ds ->
    DeepTypeCtorInjStatement Σ ->
    TypingCertificates.DeepNormalizationIn Σ ->
    DeclarativeComparisonInjectivity Σ ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    (if is_cofix then wf_cofixpoint Σ mfix else wf_fixpoint Σ mfix) ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds is_cofix
      (trans_local Γ) (map template_erased_definition mfix) = true ->
    if is_cofix then cofix_guard Σ Γ mfix else fix_guard Σ Γ mfix;

  template_guard_view_acceptance_complete (Σ : global_env_ext) ds (is_cofix : bool) Γ mfix :
    wf Σ ->
    staged_declarations_translation Σ.1.(declarations) ds ->
    DeepTypeCtorInjStatement Σ ->
    TypingCertificates.DeepNormalizationIn Σ ->
    DeclarativeComparisonInjectivity Σ ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    (if is_cofix then wf_cofixpoint Σ mfix else wf_fixpoint Σ mfix) ->
    (if is_cofix then cofix_guard Σ Γ mfix else fix_guard Σ Γ mfix) ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds is_cofix
      (trans_local Γ) (map template_erased_definition mfix) = true
}.

(** Soundness relates an original Template block to a typed PCUIC block
    with precisely its adapted view. *)
Class TemplateGuardCorrespondence {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker} := {
  template_guard_acceptance_sound (Σ : global_env_ext) ds (is_cofix : bool) Γ raw mfix :
    wf Σ ->
    staged_declarations_translation Σ.1.(declarations) ds ->
    DeepTypeCtorInjStatement Σ ->
    TypingCertificates.DeepNormalizationIn Σ ->
    DeclarativeComparisonInjectivity Σ ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    (if is_cofix then wf_cofixpoint Σ mfix else wf_fixpoint Σ mfix) ->
    template_guard_view Σ ds raw = map template_erased_definition mfix ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds is_cofix
      (trans_local Γ) raw = true ->
    if is_cofix then cofix_guard Σ Γ mfix else fix_guard Σ Γ mfix;

  template_guard_acceptance_complete (Σ : global_env_ext) ds (is_cofix : bool) Γ mfix :
    wf Σ ->
    staged_declarations_translation Σ.1.(declarations) ds ->
    DeepTypeCtorInjStatement Σ ->
    TypingCertificates.DeepNormalizationIn Σ ->
    DeclarativeComparisonInjectivity Σ ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    template_guard_view Σ ds (map template_erased_definition mfix) =
      map template_erased_definition mfix ->
    (if is_cofix then wf_cofixpoint Σ mfix else wf_fixpoint Σ mfix) ->
    (if is_cofix then cofix_guard Σ Γ mfix else fix_guard Σ Γ mfix) ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds is_cofix
      (trans_local Γ) (map template_erased_definition mfix) = true
}.

Lemma guard_on_view_correspondence
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {tgc : TemplateGuardChecker}
    {tgco : TemplateGuardViewCorrespondence} :
  @TemplateGuardCorrespondence cf gc pc pst (guard_on_view tgc).
Proof.
  constructor.
  - intros Σ ds co Γ raw mfix well translated inj norm comparison local types bodies formed same accepted.
    change (@template_guard tgc Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds co (trans_local Γ) (template_guard_view Σ ds raw) = true) in accepted.
    rewrite same in accepted.
    exact (template_guard_view_acceptance_sound Σ ds co Γ mfix well translated inj norm
      comparison local types bodies formed accepted).
  - intros Σ ds co Γ mfix well translated inj norm comparison local types bodies same formed accepted.
    change (@template_guard tgc Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds co (trans_local Γ)
      (template_guard_view Σ ds (map template_erased_definition mfix)) = true).
    rewrite same.
    exact (template_guard_view_acceptance_complete Σ ds co Γ mfix well translated inj norm
      comparison local types bodies formed accepted).
Qed.
#[global] Existing Instance guard_on_view_correspondence.

Lemma template_guard_view_correspondence_of_coincidence
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {tgc : TemplateGuardChecker} {tgco : TemplateGuardCoincide} :
  TemplateGuardViewCorrespondence.
Proof.
  constructor; intros Σ ds is_cofix Γ mfix _ translated _ _ _ _ _ _ _ accepted.
  - exact (proj1 (template_guard_coincides Σ ds is_cofix Γ mfix translated) accepted).
  - exact (proj2 (template_guard_coincides Σ ds is_cofix Γ mfix translated) accepted).
Qed.

(** Unconditional coincidence supplies the typed contract on adapted syntax. *)
#[global] Existing Instance template_guard_view_correspondence_of_coincidence.

(* A guard with obligations vouches for their typing: an accepted block of
   fixpoints whose definitions are typed has typed obligations, the premise
   [type_Fix] adds to the guard. *)
Class TemplateGuardViewObligations `{checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker} := {
  template_guard_view_obligations (Σ : global_env_ext) ds Γ mfix :
    staged_declarations_translation Σ.1.(declarations) ds ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false
      (trans_local Γ) (map template_erased_definition mfix) = true ->
    ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ∥
}.

Class TemplateGuardObligations `{checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker} := {
  template_guard_obligations (Σ : global_env_ext) ds Γ raw mfix :
    staged_declarations_translation Σ.1.(declarations) ds ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    template_guard_view Σ ds raw = map template_erased_definition mfix ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false
      (trans_local Γ) raw = true ->
    ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ∥
}.

Lemma guard_on_view_obligations
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {tgc : TemplateGuardChecker}
    {tgob : TemplateGuardViewObligations} :
  @TemplateGuardObligations cf gc pc pst (guard_on_view tgc).
Proof.
  constructor. intros Σ ds Γ raw mfix translated local types bodies same accepted.
  change (@template_guard tgc Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false (trans_local Γ) (template_guard_view Σ ds raw) = true) in accepted.
  rewrite same in accepted.
  exact (template_guard_view_obligations Σ ds Γ mfix translated local types bodies accepted).
Qed.
#[global] Existing Instance guard_on_view_obligations.

Lemma template_guard_view_obligations_none {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker} :
  (forall Σ mfix, guard_obligations Σ mfix = []) -> TemplateGuardViewObligations.
Proof. intros h. constructor. intros. rewrite h. constructor. constructor. Qed.

(* A guard without obligations satisfies it whatever the Template guard. *)
Lemma template_guard_obligations_none {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {tgc : TemplateGuardChecker} :
  (forall Σ mfix, guard_obligations Σ mfix = []) -> TemplateGuardObligations.
Proof. intros h. constructor. intros. rewrite h. constructor. constructor. Qed.

(** The check the direct checker runs on a recursive block: the Template
    guard, and the kernel's syntactic restrictions decided on the Template
    block.  The guard checker is a parameter; the restrictions are not. *)
Definition template_recursive_view_guard {tgc : TemplateGuardChecker} : direct_staged_guard :=
  fun univs udecl retro ds co Γ defs =>
    template_guard univs udecl retro ds co Γ defs &&
    (if co then direct_wf_cofixpoint ds defs else direct_wf_fixpoint ds defs).

Definition template_recursive_guard {tgc : TemplateGuardChecker} : direct_staged_guard :=
  fun univs udecl retro ds is_cofix Γ mfix =>
    template_guard univs udecl retro ds is_cofix Γ mfix &&
    let viewed := map (TemplateBasicAst.map_def (staged_term_guard_view univs udecl ds)
      (staged_term_guard_view univs udecl ds)) mfix in
    if is_cofix then direct_wf_cofixpoint ds viewed else direct_wf_fixpoint ds viewed.

Section Consequences.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {tgc : TemplateGuardChecker} {tgco : TemplateGuardCorrespondence} {tgob : TemplateGuardObligations}
  (Σ : global_env_ext) ds (translated : staged_declarations_translation Σ.1.(declarations) ds)
  (wfΣ : wf Σ).

(** First recover the kernel shape checks with [TemplateRecursiveWellformed].
    Then apply typed correspondence and discharge any fixpoint obligations. *)
Lemma template_guard_sound (hInj : DeepTypeCtorInjStatement Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) :
  direct_recursive_guard_spec (Σ := Σ)
    (staged_term_guard_view Σ.1.(universes) Σ.2 ds)
    (template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  intros is_cofix Γ raw mfix wfΓ types bodies same accepted.
  apply Bool.andb_true_iff in accepted. destruct accepted as [accepted wellformed].
  change ((if is_cofix then direct_wf_cofixpoint ds (template_guard_view Σ ds raw)
    else direct_wf_fixpoint ds (template_guard_view Σ ds raw)) = true) in wellformed.
  change (template_guard_view Σ ds raw = map template_erased_definition mfix) in same.
  rewrite same in wellformed.
  destruct is_cofix.
  - pose proof (formed := direct_wf_cofixpoint_sound wfΣ hInj hNorm translated types wellformed).
    split; [|exact formed].
    exact (template_guard_acceptance_sound Σ ds true Γ raw mfix wfΣ translated
      hInj hNorm hComparison wfΓ types bodies formed same accepted).
  - pose proof (formed := direct_wf_fixpoint_sound wfΣ hInj hNorm translated types bodies wellformed).
    split.
    + exact (template_guard_acceptance_sound Σ ds false Γ raw mfix wfΣ translated
        hInj hNorm hComparison wfΓ types bodies formed same accepted).
    + split; [exact formed|].
      exact (template_guard_obligations Σ ds Γ raw mfix translated wfΓ types bodies same accepted).
Qed.

End Consequences.
