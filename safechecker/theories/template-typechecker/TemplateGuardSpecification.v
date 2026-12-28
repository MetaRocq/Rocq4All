(* Distributed under the terms of the MIT license. *)
(** * The guard condition on Template recursive blocks

    The guard of PCUIC recursive blocks is a parameter of the development
    ([GuardChecker] in [PCUICGuard]), as [checker_flags]. The
    direct checker works on Template syntax, so this file declares a class of
    decidable guards on Template recursive blocks, seen in a staged Template
    environment. [TemplateGuardCompatibility] compares that decision on
    the direct checker's cast view of the input with PCUIC acceptance of its bidirectional
    reannotation. [TemplateGuardCorrespondence] and [TemplateGuardCoincide]
    are separate contracts for clients starting from PCUIC erasure.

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
  TemplateRecursiveWellformed.
From MetaRocq.SafeChecker Require TemplateBidirectional TemplateDirectCheck TemplateDirectConversionModel.
Set Default Goal Selector "!".

(* A guard checker on Template recursive blocks, a parameter as [checker_flags] *)
Class TemplateGuardChecker := { template_guard : direct_staged_guard }.

(** The recursive guard sees the view produced by the two direct passes.
    The reference bidirectional judgment still checks the original input,
    including the type of every cast. *)
Definition template_guard_view (Σ : global_env_ext) ds
    (raw : TemplateBasicAst.mfixpoint Ast.term) :=
  let view := @direct_cast_view (staged_completed_view ds)
    (TemplateDirectConversionModel.staged_direct_signatures ds)
    (TemplateDirectCheck.direct_instanceb (global_ext_levels Σ) Σ) in
  map (TemplateBasicAst.map_def view view) raw.

(** Compare the guards before applying the outer Fix or CoFix rule.
    Parameterizing the input view also lets us express the stronger
    requirement of comparing against the unmodified source. *)
Definition TemplateGuardAgreement {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgc : TemplateGuardChecker}
    (view : global_env_ext -> template_staged_declarations ->
      TemplateBasicAst.mfixpoint Ast.term -> TemplateBasicAst.mfixpoint Ast.term) : Prop :=
  forall (Σ : global_env_ext) ds (co : bool) Γ raw out
      (well : wf Σ) (inj : DeepTypeCtorInjStatement Σ)
      (heads : DeclarativeNeutralInjectivity Σ)
      (norm : TypingCertificates.DeepNormalizationIn Σ)
      (cmp : DeclarativeComparisonInjectivity Σ),
    staged_declarations_translation Σ.1.(declarations) ds ->
    wf_local Σ Γ ->
    TemplateBidirectional.annotation_derivation well inj heads norm cmp
      (TemplateBidirectional.ej_mfix Γ (fix_context out) raw out) ->
    (template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds co
       (trans_local Γ) (view Σ ds raw) = true <->
     if co then cofix_guard Σ Γ out else fix_guard Σ Γ out).

Class TemplateGuardCompatibility {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgc : TemplateGuardChecker} : Prop := {
  template_guard_iff : TemplateGuardAgreement template_guard_view
}.

(** Different derivations for one input must agree on the verdict. *)
Lemma template_guard_reannotations_agree
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {tgc : TemplateGuardChecker} {compat : TemplateGuardCompatibility}
    (Σ : global_env_ext) ds (co : bool) Γ raw left right
    (well : wf Σ) (inj : DeepTypeCtorInjStatement Σ)
    (heads : DeclarativeNeutralInjectivity Σ)
    (norm : TypingCertificates.DeepNormalizationIn Σ)
    (cmp : DeclarativeComparisonInjectivity Σ)
    (tr : staged_declarations_translation Σ.1.(declarations) ds)
    (local : wf_local Σ Γ)
    (a : TemplateBidirectional.annotation_derivation well inj heads norm cmp
      (TemplateBidirectional.ej_mfix Γ (fix_context left) raw left))
    (b : TemplateBidirectional.annotation_derivation well inj heads norm cmp
      (TemplateBidirectional.ej_mfix Γ (fix_context right) raw right)) :
  (if co then cofix_guard Σ Γ left else fix_guard Σ Γ left) <->
  (if co then cofix_guard Σ Γ right else fix_guard Σ Γ right).
Proof.
  exact (iff_trans (iff_sym (template_guard_iff Σ ds co Γ raw left well inj heads norm cmp tr local a))
                   (template_guard_iff Σ ds co Γ raw right well inj heads norm cmp tr local b)).
Qed.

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
Class TemplateGuardCorrespondence {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker} := {
  template_guard_acceptance_sound (Σ : global_env_ext) ds (is_cofix : bool) Γ mfix :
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

  template_guard_acceptance_complete (Σ : global_env_ext) ds (is_cofix : bool) Γ mfix :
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

Lemma template_guard_correspondence_of_coincidence
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {tgc : TemplateGuardChecker} {tgco : TemplateGuardCoincide} :
  TemplateGuardCorrespondence.
Proof.
  constructor; intros Σ ds is_cofix Γ mfix _ translated _ _ _ _ _ _ _ accepted.
  - exact (proj1 (template_guard_coincides Σ ds is_cofix Γ mfix translated) accepted).
  - exact (proj2 (template_guard_coincides Σ ds is_cofix Γ mfix translated) accepted).
Qed.

(** Unconditionally coincident guards also satisfy typed correspondence. *)
#[global] Existing Instance template_guard_correspondence_of_coincidence.

(* A guard with obligations vouches for their typing: an accepted block of
   fixpoints whose definitions are typed has typed obligations, the premise
   [type_Fix] adds to the guard. *)
Class TemplateGuardObligations `{checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {tgc : TemplateGuardChecker} := {
  template_guard_obligations (Σ : global_env_ext) ds Γ mfix :
    staged_declarations_translation Σ.1.(declarations) ds ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false
      (trans_local Γ) (map template_erased_definition mfix) = true ->
    ∥ All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ∥
}.

(* A guard without obligations satisfies it whatever the Template guard. *)
Lemma template_guard_obligations_none {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {tgc : TemplateGuardChecker} :
  (forall Σ mfix, guard_obligations Σ mfix = []) -> TemplateGuardObligations.
Proof. intros h. constructor. intros. rewrite h. constructor. constructor. Qed.

(** The check the direct checker runs on a recursive block: the Template
    guard, and the kernel's syntactic restrictions decided on the Template
    block.  The guard checker is a parameter; the restrictions are not. *)
Definition template_recursive_guard {tgc : TemplateGuardChecker} : direct_staged_guard :=
  fun univs udecl retro ds is_cofix Γ mfix =>
    template_guard univs udecl retro ds is_cofix Γ mfix &&
    (if is_cofix then direct_wf_cofixpoint ds mfix else direct_wf_fixpoint ds mfix).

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
    (template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  apply (direct_recursive_keep_annotations wfΣ hInj hNorm).
  intros is_cofix Γ mfix wfΓ types bodies accepted.
  apply Bool.andb_true_iff in accepted. destruct accepted as [accepted wellformed].
  destruct is_cofix.
  - pose proof (formed := direct_wf_cofixpoint_sound wfΣ hInj hNorm translated types wellformed).
    split; [|exact formed].
    exact (template_guard_acceptance_sound Σ ds true Γ mfix wfΣ translated
      hInj hNorm hComparison wfΓ types bodies formed accepted).
  - pose proof (formed := direct_wf_fixpoint_sound wfΣ hInj hNorm translated types bodies wellformed).
    split.
    + exact (template_guard_acceptance_sound Σ ds false Γ mfix wfΣ translated
        hInj hNorm hComparison wfΓ types bodies formed accepted).
    + split; [exact formed|].
      exact (template_guard_obligations Σ ds Γ mfix translated wfΓ types bodies accepted).
Qed.

End Consequences.
