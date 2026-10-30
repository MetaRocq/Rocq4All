(* Distributed under the terms of the MIT license. *)
(** * Legacy part of [MetaRocq.SafeChecker.TemplateConversionFoundations]

    The definitions and proofs of [TemplateConversionFoundations] (as of e4636bf62, the base of
    lv-lazy-pr) that unified-roundtrip-port removed and that [lazy/] still uses,
    directly or through each other, and nothing else: every command below is the
    e4636bf62 text in its original order, inside its original modules and
    sections, adapted only to the guard checker being a class parameter
    ([{gc : GuardChecker}], [{gcc : GuardCheckerCorrect}]).  The trimmed module
    is re-exported, so [TemplateConversionFoundationsFuel] is a superset of [TemplateConversionFoundations];
    each reopened module first imports its trimmed namesake. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICInduction PCUICAstUtils.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion.
From Stdlib Require ssreflect ssrbool.
From MetaRocq.Common Require config.
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICCases PCUICContextSubst PCUICCtxInst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require PCUICFixArgumentRelevance.
From Stdlib Require Lia.
From MetaRocq.SafeChecker Require TemplateMetadataCompleteness.
From MetaRocq.PCUIC Require PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalComparisonInduction
  PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete TemplateSyntaxEquality.
From MetaRocq.PCUIC Require PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
  PCUICConversionChain PCUICAlphaAdmissible PCUICWfUniverses PCUICConversionBoundary
  PCUICSubstitution PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.SafeChecker Require TemplateAnnotationCompleteness TemplateElaborationCompleteness.
From Equations.Prop Require DepElim.
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require TemplateIndCheck TemplateBlockReadback.
From MetaRocq.PCUIC Require PCUICClosedTyp PCUICAnnotatedProjection PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound.
From Equations Require Equations.
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICUnivSubst PCUICEquality PCUICCaseInstantiation
  PCUICAnnotatedBeta PCUICWeakeningEnvTyp PCUICBranchInstantiation PCUICClosed PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require PCUICContextSelfInstantiation PCUICConstructorObserver
  PCUICAlphaCase.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require PCUICConversionCongruence.
From MetaRocq.SafeChecker Require Export TemplateConversionFoundations.
From MetaRocq.LazyLegacy Require TemplateMetadataCompletenessFuel TemplateConversionFuel.
From MetaRocq.Lazy Require StagedAgree.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Module TemplateConversionInference.
Import MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionInference.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import BasicAst Universes.
Import PCUICAst.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionTranslation
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionContexts
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Lemma template_apply_type_append head Γ A xs ys :
  template_apply_type head Γ A (xs ++ ys) =
  match template_apply_type head Γ A xs with
  | Some B => template_apply_type head Γ B ys
  | None => None
  end.
Proof.
  induction xs as [|a xs ih] in A |- *; [reflexivity|].
  cbn [app template_apply_type]. destruct (head Γ A) as [B|]; [|reflexivity].
  destruct B; try reflexivity. apply ih.
Qed.

Section Reader.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Local Abbreviation infer := (template_infer declarations universes).
Local Abbreviation head := (template_whnf declarations universes).
Local Abbreviation sort_of := (template_sort declarations universes).
(** Flattening preserves the intermediate inferred type. When the source
    already has an application spine its prefix is read at the same budget;
    all head exposures still use the smaller budget. *)
Lemma template_infer_append n Γ f args : args <> [] ->
  infer (S n) Γ (Ast.mkApps f args) =
  match (if Ast.isApp f then infer (S n) Γ f else infer n Γ f) with
  | Some A => template_apply_type (head n) Γ A args
  | None => None
  end.
Proof.
  intros nonempty. destruct args as [|a args]; [contradiction|].
  destruct f; try reflexivity.
  cbn [Ast.mkApps Ast.isApp].
  rw !template_infer_next /template_infer_step.
  cbn -[template_apply_type template_infer template_whnf].
  destruct (infer n Γ f); [apply template_apply_type_append|reflexivity].
Qed.
Lemma template_infer_trans_sort n Γ s :
  infer (S n) (trans_local Γ) (trans (tSort s)) = Some (trans (tSort (Sort.super s))).
Proof. reflexivity. Qed.
Lemma template_infer_trans_fix n Γ ds idx d :
  nth_error ds idx = Some d ->
  infer (S n) (trans_local Γ) (trans (tFix ds idx)) = Some (trans d.(dtype)).
Proof.
  intro selected. rw template_infer_next /template_infer_step /= nth_error_map selected. reflexivity.
Qed.
Lemma template_infer_trans_cofix n Γ ds idx d :
  nth_error ds idx = Some d ->
  infer (S n) (trans_local Γ) (trans (tCoFix ds idx)) = Some (trans d.(dtype)).
Proof.
  intro selected. rw template_infer_next /template_infer_step /= nth_error_map selected. reflexivity.
Qed.
End Reader.

End TemplateConversionInference.


Module TemplateConversionCorrectness.
Import MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionCorrectness.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import PCUICSafeConversionComplete TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  TemplateSyntaxEquality
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionTranslation.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Lemma template_syntax_equal_refl fuel t :
  TemplateSyntacticComparison.template_syntax_equal fuel t t = true.
Proof.
  pose proof (@ReflectEq.eqb_refl _ template_term_reflect t) as same.
  change (eqb_template_term t t = true) in same.
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal]; now rw same.
Qed.
End TemplateConversionCorrectness.


Module TemplateConversionVariables.
Import MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionVariables.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import PCUICSafeConversionComplete TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionTranslation
  TemplateSyntaxEquality.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Lemma template_infer_trans_rel declarations universes fuel Γ i d :
  nth_error Γ i = Some d ->
  template_infer declarations universes (S fuel) (trans_local Γ) (Ast.tRel i) =
    Some (trans (lift (S i) 0 d.(decl_type))).
Proof.
  intro found.
  change (option_map (fun d => Ast.lift (S i) 0 d.(TemplateBasicAst.decl_type))
    (nth_error (trans_local Γ) i) = Some (trans (lift (S i) 0 d.(decl_type)))).
  rw /trans_local nth_error_map found /= /trans_decl /= trans_lift. reflexivity.
Qed.
Lemma template_syntax_equal_rels fuel i j :
  TemplateSyntacticComparison.template_syntax_equal fuel (Ast.tRel i) (Ast.tRel j) = Nat.eqb i j.
Proof.
  assert (same_test : eqb i j = Nat.eqb i j).
  { destruct (ReflectEq.eqb_spec i j) as [same|different].
    - subst j. symmetry. apply Nat.eqb_refl.
    - symmetry. now apply Nat.eqb_neq. }
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal eqb_template_term template_surface_step];
    rw same_test; destruct (Nat.eqb i j); reflexivity.
Qed.
Local Opaque TemplateSyntacticComparison.template_syntax_equal.
Local Opaque template_compare_neutral.
End TemplateConversionVariables.


Module TemplateConversionInferenceSoundness.
Import MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionInferenceSoundness.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAlphaAdmissible PCUICWfUniverses
  PCUICConversionBoundary PCUICSubstitution PCUICAnnotatedTypingBoundary.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  TemplateAnnotationCompleteness TemplateElaborationCompleteness
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel.
Import ssreflect ssrbool Lia.
Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ReaderLeaves.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Local Abbreviation template_source_head_typing := (MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionInferenceSoundness.template_source_head_typing wfΣ).
Theorem template_rel_reader_sound declarations universes n {Γ i d A}
  (typed : typing Σ Γ (tRel i) A) (selected : nth_error Γ i = Some d) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tRel i)) =
    Some (trans (lift (S i) 0 d.(decl_type)))) *
  typing Σ Γ (tRel i) (lift (S i) 0 d.(decl_type)).
Proof.
  split; [now apply template_infer_trans_rel|].
  eapply template_source_head_typing; [exact typed|]. now constructor.
Qed.
Theorem template_sort_reader_sound declarations universes n {Γ s A}
  (typed : typing Σ Γ (tSort s) A) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tSort s)) =
    Some (trans (tSort (Sort.super s)))) *
  typing Σ Γ (tSort s) (tSort (Sort.super s)).
Proof.
  split; [apply template_infer_trans_sort|].
  eapply template_source_head_typing; [exact typed|constructor].
Qed.
Theorem template_fix_reader_sound declarations universes n {Γ ds idx d A}
  (typed : typing Σ Γ (tFix ds idx) A) (selected : nth_error ds idx = Some d) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tFix ds idx)) =
    Some (trans d.(dtype))) * typing Σ Γ (tFix ds idx) d.(dtype).
Proof.
  split; [now apply template_infer_trans_fix|].
  eapply template_source_head_typing; [exact typed|]. now constructor.
Qed.
Theorem template_cofix_reader_sound declarations universes n {Γ ds idx d A}
  (typed : typing Σ Γ (tCoFix ds idx) A) (selected : nth_error ds idx = Some d) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tCoFix ds idx)) =
    Some (trans d.(dtype))) * typing Σ Γ (tCoFix ds idx) d.(dtype).
Proof.
  split; [now apply template_infer_trans_cofix|].
  eapply template_source_head_typing; [exact typed|]. now constructor.
Qed.
(** At recursive heads, one reader step suffices for every typed source.
    The selected declaration is recovered from typing, not supplied as an
    extra successful-lookup assumption. No body normalization is required. *)
Theorem template_fix_reader_total declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tFix ds idx) A) :
  {d : def sort term & (nth_error ds idx = Some d) *
    (forall n, (template_infer declarations universes (S n) (trans_local Γ) (trans (tFix ds idx)) =
      Some (trans d.(dtype))) * typing Σ Γ (tFix ds idx) d.(dtype))}.
Proof.
  destruct (inversion_tFix typed) as [d [context [guard [selected rest]]]].
  exists d. split; [exact selected|]. intro n. exact (template_fix_reader_sound declarations universes n typed selected).
Qed.
Theorem template_cofix_reader_total declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tCoFix ds idx) A) :
  {d : def sort term & (nth_error ds idx = Some d) *
    (forall n, (template_infer declarations universes (S n) (trans_local Γ) (trans (tCoFix ds idx)) =
      Some (trans d.(dtype))) * typing Σ Γ (tCoFix ds idx) d.(dtype))}.
Proof.
  destruct (inversion_tCoFix typed) as [d [context [guard [selected rest]]]].
  exists d. split; [exact selected|]. intro n. exact (template_cofix_reader_sound declarations universes n typed selected).
Qed.
End ReaderLeaves.

End TemplateConversionInferenceSoundness.


Module TemplateConversionEnvironment.
Import MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionEnvironment.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAnnotatedTypingUnique.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionTranslation
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  TemplateMetadataCompleteness MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel.
Import ssreflect ssrbool Lia.
Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Constants.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation template_declared_constant := (StagedAgree.agree_declared_constant wfΣ translated).
Local Abbreviation template_source_head_typing := (MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionInferenceSoundness.template_source_head_typing wfΣ).
Lemma template_infer_trans_constant universes n Γ kn inst cb :
  declared_constant Σ kn cb ->
  template_infer declarations universes (S n) (trans_local Γ) (trans (tConst kn inst)) =
    Some (trans (subst_instance inst cb.(cst_type))).
Proof.
  intro declared. rw template_infer_next /template_infer_step /=
    (template_declared_constant _ _ declared).
  cbn. now rw trans_subst_instance.
Qed.
Theorem template_constant_reader_sound universes n {Γ kn inst cb A}
  (typed : typing Σ Γ (tConst kn inst) A) (declared : declared_constant Σ kn cb) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tConst kn inst)) =
    Some (trans (subst_instance inst cb.(cst_type)))) *
  typing Σ Γ (tConst kn inst) (subst_instance inst cb.(cst_type)).
Proof.
  split; [now apply template_infer_trans_constant|].
  eapply template_source_head_typing; [exact typed|]. now constructor.
Qed.
End Constants.


Section Inductives.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation template_declared_constructor := (StagedAgree.agree_declared_constructor wfΣ translated).
Local Abbreviation template_declared_inductive := (StagedAgree.agree_declared_inductive_found wfΣ translated).
(** The bare head has the full declaration type, rather than the saturated
    node's type. Applying its spine is a separate operation in the reader. *)
(** In a staged environment ([StagedAgree]) the pending block is unknown to
    the reader: the type of a declared inductive is read when the reader
    finds it ([found]). *)
Lemma template_infer_bare_found universes n Γ ind inst :
  template_infer declarations universes (S n) Γ (Ast.tInd ind inst) <> None ->
  template_inductive declarations ind <> None.
Proof.
  rw template_infer_next /template_infer_step /=. intros read none. apply read. now rw none.
Qed.
Lemma template_infer_step_ind_found head sort_of infer Γ ind inst :
  template_infer_step declarations head sort_of infer Γ (Ast.tInd ind inst) <> None ->
  template_inductive declarations ind <> None.
Proof. cbn. intros read none. apply read. now rw none. Qed.
Lemma template_infer_bare_inductive universes n Γ ind inst md id :
  declared_inductive Σ ind md id -> template_inductive declarations ind <> None ->
  template_infer declarations universes (S n) (trans_local Γ) (Ast.tInd ind inst) =
    Some (trans (subst_instance inst id.(ind_type))).
Proof.
  intros declared found. destruct (template_declared_inductive declared found) as [rmd [rid [[block body] lookup]]].
  rw template_infer_next /template_infer_step /= lookup /=.
  rw (template_translated_inductive_type _ _ _ _ _ _ body) trans_subst_instance. reflexivity.
Qed.
Lemma template_infer_spine_found universes n Γ ind inst args :
  template_infer declarations universes (S (S n)) (trans_local Γ) (trans (tInd ind inst args)) <> None ->
  template_inductive declarations ind <> None.
Proof.
  intros read. destruct args as [|a args].
  - exact (template_infer_bare_found universes (S n) _ ind inst read).
  - apply (template_infer_bare_found universes n (trans_local Γ) ind inst). intros none. apply read.
    change (template_infer declarations universes (S (S n)) (trans_local Γ)
      (Ast.mkApps (Ast.tInd ind inst) (map trans (a :: args))) = None).
    rw (template_infer_append declarations universes (S n) (trans_local Γ)
      (Ast.tInd ind inst) (map trans (a :: args)) ltac:(discriminate)).
    cbn [Ast.isApp]. now rw none.
Qed.
Lemma template_infer_inductive_spine universes n Γ ind inst args md id :
  declared_inductive Σ ind md id -> template_inductive declarations ind <> None ->
  template_infer declarations universes (S (S n)) (trans_local Γ) (trans (tInd ind inst args)) =
    template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
      (trans (subst_instance inst id.(ind_type))) (map trans args).
Proof.
  intros declared found. destruct args as [|a args].
  - cbn [trans map Ast.mkApps template_apply_type].
    exact (template_infer_bare_inductive universes (S n) Γ ind inst md id declared found).
  - change (template_infer declarations universes (S (S n)) (trans_local Γ)
      (Ast.mkApps (Ast.tInd ind inst) (map trans (a :: args))) =
      template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
        (trans (subst_instance inst id.(ind_type))) (map trans (a :: args))).
    rw (template_infer_append declarations universes (S n) (trans_local Γ)
      (Ast.tInd ind inst) (map trans (a :: args)) ltac:(discriminate)).
    cbn [Ast.isApp]. rw (template_infer_bare_inductive universes n Γ ind inst md id declared found).
    reflexivity.
Qed.
Lemma template_infer_bare_constructor universes n Γ ind k inst md id cd :
  declared_constructor Σ (ind, k) md id cd ->
  {rmd : Ast.Env.mutual_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (template_infer declarations universes (S n) (trans_local Γ) (Ast.tConstruct ind k inst) =
      Some (TemplateConversion.template_constructor_type ind inst rmd
        (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
          (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)))}.
Proof.
  intro declared. destruct (template_declared_constructor declared) as [rmd [block lookup]].
  exists rmd. split; [exact block|]. rw template_infer_next /template_infer_step /= lookup.
  reflexivity.
Qed.
Lemma template_infer_constructor_spine universes n Γ ind k inst args md id cd :
  declared_constructor Σ (ind, k) md id cd ->
  {rmd : Ast.Env.mutual_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (template_infer declarations universes (S (S n)) (trans_local Γ)
      (trans (tConstruct ind k inst args)) =
      template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
        (TemplateConversion.template_constructor_type ind inst rmd
          (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
            (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)) (map trans args))}.
Proof.
  intro declared. destruct (template_declared_constructor declared) as [rmd [block lookup]].
  exists rmd. split; [exact block|]. destruct args as [|a args].
  - cbn [trans map Ast.mkApps template_apply_type].
    rw template_infer_next /template_infer_step /= lookup. reflexivity.
  - change (template_infer declarations universes (S (S n)) (trans_local Γ)
      (Ast.mkApps (Ast.tConstruct ind k inst) (map trans (a :: args))) =
      template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
        (TemplateConversion.template_constructor_type ind inst rmd
          (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
            (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)) (map trans (a :: args))).
    rw (template_infer_append declarations universes (S n) (trans_local Γ)
      (Ast.tConstruct ind k inst) (map trans (a :: args)) ltac:(discriminate)).
    cbn [Ast.isApp]. rw template_infer_next /template_infer_step /= lookup. reflexivity.
Qed.
End Inductives.

End TemplateConversionEnvironment.


Module TemplateConversionBlock.
Import MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionBlock.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICInduction PCUICAstUtils.
Import PCUICUnivSubstitutionConv.
Import PCUICToTemplate.
Import TemplateSyntaxEquality TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionTranslation
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionContexts
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  TemplateIndCheck TemplateBlockReadback.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Section ConstructorReader.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Theorem template_infer_constructor_type universes n Γ ind k inst md id cd :
  declared_constructor Σ (ind,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  template_infer declarations universes (S n) (trans_local Γ) (Ast.tConstruct ind k inst) =
    Some (trans (subst_instance inst cd.(cstr_type))).
Proof.
  intros declared consistent.
  destruct (template_infer_bare_constructor wfΣ translated universes n Γ ind k inst md id cd declared)
    as [raw [block read]].
  rw (template_constructor_type_restored ind inst md raw cd block consistent) in read. exact read.
Qed.
Theorem template_infer_constructor_arguments universes n Γ ind k inst args md id cd :
  declared_constructor Σ (ind,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  template_infer declarations universes (S (S n)) (trans_local Γ) (trans (tConstruct ind k inst args)) =
    template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
      (trans (subst_instance inst cd.(cstr_type))) (map trans args).
Proof.
  intros declared consistent.
  destruct (template_infer_constructor_spine wfΣ translated universes n Γ ind k inst args md id cd declared)
    as [raw [block read]].
  rw (template_constructor_type_restored ind inst md raw cd block consistent) in read. exact read.
Qed.
End ConstructorReader.

End TemplateConversionBlock.


Module TemplateConversionComparison.
Import MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionComparison.
Arguments existT [A]%_type_scope P%_function_scope x _.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICAlphaAdmissible PCUICConversionBoundary PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction
  PCUICNormalComplete.
Import PCUICContextConversionTyp.
Import PCUICToTemplate.
Import TemplateConversion MetaRocq.LazyLegacy.TemplateConversionFuel
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionTranslation
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionContexts
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  TemplateSyntaxEquality TemplateMetadataCompleteness
  MetaRocq.LazyLegacy.TemplateMetadataCompletenessFuel TemplateAnnotationCompleteness
  PCUICConversionCongruence PCUICSafeConversionComplete.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
(** The second recursive call becomes justified only after the first has
    accepted. In dependent comparisons this acceptance transports its typing. *)
Lemma template_and_spec (P Q : Prop) first next
  (first_correct : forall b, first = Some b -> (b = true <-> P))
  (next_correct : P -> forall b, next tt = Some b -> (b = true <-> Q)) :
  forall answer, template_and first next = Some answer -> (answer = true <-> P /\ Q).
Proof.
  destruct first as [[|]|] eqn:computed; cbn [template_and].
  - pose proof (present := (proj1 (first_correct true eq_refl)) eq_refl).
    intros answer success. destruct (next_correct present answer success) as [forward backward].
    split; [intro accepted; exact (conj present (forward accepted))|].
    intros [_ accepted]. exact (backward accepted).
  - intros answer success. injection success as <-.
    split; [discriminate|]. intros [present _].
    exact ((proj2 (first_correct false eq_refl)) present).
  - intros answer impossible. discriminate.
Qed.
Lemma template_compare_list_map {X Y} (erase : X -> Y) compare xs ys :
  template_compare_list compare (map erase xs) (map erase ys) =
  template_compare_list (fun x y => compare (erase x) (erase y)) xs ys.
Proof.
  revert ys. induction xs as [|x xs ih]; intros [|y ys]; try reflexivity.
  cbn [map template_compare_list]. now rw ih.
Qed.
(** Specifications are needed only for entries at the same position. This
    retains the correspondence established by the preceding type pass. *)
Lemma template_compare_list_spec {X} (R : X -> X -> Type) compare xs ys
  (correct : forall k x y, nth_error xs k = Some x -> nth_error ys k = Some y ->
    forall b, compare x y = Some b -> (b = true <-> ∥ R x y ∥)) :
  forall answer, template_compare_list compare xs ys = Some answer ->
    (answer = true <-> ∥ All2 R xs ys ∥).
Proof.
  revert ys correct. induction xs as [|x xs ih]; intros [|y ys] correct answer;
    cbn [template_compare_list].
  - intro computed. injection computed as <-. split; [intros; apply sq; constructor|intros; reflexivity].
  - intro computed. injection computed as <-. split; [discriminate|]. intros [related]. inversion related.
  - intro computed. injection computed as <-. split; [discriminate|]. intros [related]. inversion related.
  - intro computed.
    pose proof (components := template_and_spec (∥ R x y ∥) (∥ All2 R xs ys ∥)
      _ _ (correct 0 x y eq_refl eq_refl)
      (fun _ => ih ys (fun k a b => correct (S k) a b)) answer computed).
    split.
    + intro accepted. destruct ((proj1 components) accepted) as [[head] [tail]].
      apply sq. now constructor.
    + intros [related]. inversion related; subst.
      apply (proj2 components). split; now apply sq.
Qed.
Lemma template_compare_list_accepts {X} (check : X -> X -> bool) compare xs ys
  (accepted : forall x y, check x y = true -> compare x y = Some true) :
  forallb2 check xs ys = true -> template_compare_list compare xs ys = Some true.
Proof.
  revert ys. induction xs as [|x xs ih]; intros [|y ys]; cbn [forallb2 template_compare_list];
    try discriminate; [reflexivity|].
  intro checked. apply andb_true_iff in checked as [head tail].
  rw (accepted x y head) /template_and. now apply ih.
Qed.
Definition template_definition_syntax fuel (d e : TemplateBasicAst.def Ast.term) :=
  TemplateSyntacticComparison.template_syntax_equal fuel d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) &&
  TemplateSyntacticComparison.template_syntax_equal fuel d.(TemplateBasicAst.dbody) e.(TemplateBasicAst.dbody) &&
  eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
  eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance).
Lemma template_definition_syntax_refl fuel ds :
  forallb2 (template_definition_syntax fuel) ds ds = true.
Proof.
  induction ds as [|d ds ih]; [reflexivity|].
  cbn [forallb2 template_definition_syntax].
  rw ih. unfold template_definition_syntax.
  now rw !template_syntax_equal_refl !ReflectEq.eqb_refl.
Qed.
Lemma template_compare_block_syntactic fuel later Γ ds es :
  forallb2 (template_definition_syntax fuel) ds es = true ->
  template_compare_recursive_block (template_compare_with fuel later) Γ ds es = Some true.
Proof.
  intro checked. unfold template_compare_recursive_block, template_compare_block, template_compare_types.
  assert (types : template_compare_list (fun d e =>
    if Nat.eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
      eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance)
    then template_compare_with fuel later Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
      d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) else Some false) ds es = Some true).
  { refine (template_compare_list_accepts (template_definition_syntax fuel) _ ds es _ checked).
    intros d e accepted. unfold template_definition_syntax in accepted.
    repeat rw andb_true_iff in accepted. destruct accepted as [[[type_agrees body_agrees] rarg] annots].
    apply ReflectEq.eqb_eq in rarg. rw rarg Nat.eqb_refl annots /=.
    unfold template_compare_with. now rw type_agrees. }
  rw types /template_and.
  refine (template_compare_list_accepts (template_definition_syntax fuel) _ ds es _ checked).
  intros d e accepted. unfold template_definition_syntax in accepted.
  repeat rw andb_true_iff in accepted. destruct accepted as [[[type_agrees body_agrees] rarg] annots].
  unfold template_compare_with. now rw body_agrees.
Qed.
Lemma template_recursive_syntax_components fuel is_cofix ds es k l :
  TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
    (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) = true ->
  k = l /\ forallb2 (template_definition_syntax fuel) ds es = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
    (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) =
    if eqb_template_term (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
      (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) then true else
      eqb k l && forallb2 (template_definition_syntax fuel) ds es).
  { destruct is_cofix; reflexivity. }
  rw step. destruct (eqb_template_term _ _) eqn:identical.
  - destruct is_cofix; apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical; injection identical as <- <-;
      intros; split; [reflexivity|apply template_definition_syntax_refl|reflexivity|apply template_definition_syntax_refl].
  - intro checked. apply andb_true_iff in checked as [indices fields].
    apply ReflectEq.eqb_eq in indices. exact (conj indices fields).
Qed.

Section RecursiveBlocks.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Definition template_recursive_types Γ (d e : def sort term) : Type :=
  cumulSpec0 typing Σ Γ Conv d.(dtype) e.(dtype) (tSort d.(dsort)) ×
  definition_metadata (Σ := Σ) d e.
(** Successful comparison of all declaration types transports the right
    recursive bodies into the left context, even when their annotations differ. *)
Theorem template_recursive_body_retyping {Γ ds es k d e}
  (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
  (types : ∥ All2 (template_recursive_types Γ) ds es ∥)
  (left_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
  (left_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
  (right_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥)
  (at_left : nth_error ds k = Some d) (at_right : nth_error es k = Some e) :
  ∥ typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ∥.
Proof.
  destruct types as [types].
  pose proof (entry := All2_nth_error k d e types at_left at_right).
  assert (contexts : ∥ cumul_ctx Σ (Γ ,,, fix_context ds) (Γ ,,, fix_context es) ∥).
  { apply (fix_contexts_conv (sq wfΣ) left_context). apply sq.
    eapply All2_impl; [exact types|]. intros a b [converted [rarg [annots sorts]]].
    exact (converted, ((cumul_typing wfΣ _ Conv _ _ _ converted).2, (annots, sorts))). }
  destruct left_types as [left_types], left_bodies as [left_bodies], right_bodies as [right_bodies].
  refine (def_body_moved (sq wfΣ) (sq entry.2) contexts left_context _
    (def_type_typing (sq (All_nth_error _ _ _ _ _ left_types at_left)))
    (def_body_typing (sq (All_nth_error _ _ _ _ _ left_bodies at_left))) (sq entry.1)
    (def_body_typing (sq (All_nth_error _ _ _ _ _ right_bodies at_right)))).
  rw !fix_context_length. symmetry. exact (All2_length types).
Qed.
Theorem template_compare_block_correct compare_type compare_body {Γ ds es answer}
  (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
  (left_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
  (right_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ∥)
  (left_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
  (right_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥)
  (types_correct : forall k d e, nth_error ds k = Some d -> nth_error es k = Some e -> forall b,
    compare_type (trans d.(dtype)) (trans e.(dtype)) = Some b ->
    template_verdict Σ Γ (tSort d.(dsort)) d.(dtype) e.(dtype) b)
  (bodies_correct : forall k d e, nth_error ds k = Some d -> nth_error es k = Some e ->
    ∥ typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ∥ -> forall b,
    compare_body (template_erased_definition d) (trans d.(dbody)) (trans e.(dbody)) = Some b ->
    template_verdict Σ (Γ ,,, fix_context ds) (lift0 #|fix_context ds| d.(dtype)) d.(dbody) e.(dbody) b) :
  template_compare_block compare_type compare_body
    (map template_erased_definition ds) (map template_erased_definition es) = Some answer ->
  (answer = true <->
    ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ ds es ∥).
Proof.
  unfold template_compare_block. rw !template_compare_list_map.
  cbn [template_erased_definition].
  assert (type_pass : forall b,
    template_compare_list (fun d e =>
      if Nat.eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)
      then compare_type (trans d.(dtype)) (trans e.(dtype)) else Some false) ds es = Some b ->
    (b = true <-> ∥ All2 (template_recursive_types Γ) ds es ∥)).
  { apply template_compare_list_spec. intros k d e at_left at_right b.
    destruct (Nat.eqb d.(rarg) e.(rarg) &&
      eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)) eqn:metadata.
    - apply andb_true_iff in metadata as [rarg annots].
      apply Nat.eqb_eq in rarg. apply ReflectEq.eqb_eq in annots.
      intro computed. split.
      + intro accepted.
        destruct ((proj1 (types_correct k d e at_left at_right b computed)) accepted) as [converted].
        destruct right_types as [right_types].
        destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ right_types at_right))) as [right_sorted].
        apply sq. split; [exact converted|].
        split; [exact rarg|]. split; [exact annots|].
        exact (sort_of_type_unique wfΣ hNorm hInj
          (cumul_typing wfΣ _ Conv _ _ _ converted).2 right_sorted).
      + intros [[converted meta]].
        exact ((proj2 (types_correct k d e at_left at_right b computed)) (sq converted)).
    - intro computed. injection computed as <-. split; [discriminate|].
      intros [[converted [rarg [annots sorts]]]].
      unfold eq_binder_annot in annots. rw rarg annots Nat.eqb_refl ReflectEq.eqb_refl in metadata.
      discriminate. }
  assert (body_pass : ∥ All2 (template_recursive_types Γ) ds es ∥ -> forall b,
    template_compare_list (fun d e => compare_body (template_erased_definition d) (trans d.(dbody)) (trans e.(dbody))) ds es = Some b ->
    (b = true <-> ∥ All2 (fun d e => cumulSpec0 typing Σ (Γ ,,, fix_context ds) Conv
      d.(dbody) e.(dbody) (lift0 #|fix_context ds| d.(dtype))) ds es ∥)).
  { intro accepted. apply template_compare_list_spec. intros k d e at_left at_right.
    exact (bodies_correct k d e at_left at_right
      (template_recursive_body_retyping left_context accepted left_types left_bodies right_bodies at_left at_right)). }
  intro computed.
  pose proof (components := template_and_spec _ _ _ _ type_pass body_pass answer computed).
  split.
  - intro accepted. destruct ((proj1 components) accepted) as [[types] [bodies]].
    apply sq. unfold cumul_mfixpoint.
    eapply All2_impl; [exact (All2_prod _ _ _ _ types bodies)|].
    intros d e [[converted [rarg [annots sorts]]] body].
    exact (converted, (body, (rarg, (annots, sorts)))).
  - intros [converted]. apply (proj2 components). split; apply sq.
    + eapply All2_impl; [exact converted|].
      intros d e [types [bodies [rarg [annots sorts]]]].
      exact (types, (rarg, (annots, sorts))).
    + eapply All2_impl; [exact converted|]. intros d e entry. exact entry.2.1.
Qed.
End RecursiveBlocks.

Lemma template_recursive_agreement_iff {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Γ} is_cofix ds es k l :
  ∥ declarative_neutral_agree Σ Γ (template_recursive_source is_cofix ds k)
      (template_recursive_source is_cofix es l) ∥ <->
  k = l /\ ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    (compare_sort Σ Conv) Γ ds es ∥.
Proof.
  destruct is_cofix; cbn [template_recursive_source]; split.
  - intros [agree]. destruct (declarative_neutral_cofix_left agree) as [es' [same blocks]].
    injection same as <- <-. split; [reflexivity|exact (sq blocks)].
  - intros [<- [blocks]]. apply sq. now constructor.
  - intros [agree]. destruct (declarative_neutral_fix_left agree) as [es' [same blocks]].
    injection same as <- <-. split; [reflexivity|exact (sq blocks)].
  - intros [<- [blocks]]. apply sq. now constructor.
Qed.

Section Certified.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥).
Theorem template_verdict_certified {Γ t u A s answer}
  (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
  (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
  template_verdict Σ Γ A t u answer <->
  answer = conversion_answer (isconv_term_view wfΣ hInj hHeads hNorm hComparison left right sorted).
Proof.
  unfold template_verdict.
  pose proof (isconv_term_view_iff wfΣ hInj hHeads hNorm hComparison left right sorted) as certified.
  split.
  - intros [forward backward].
    destruct answer; destruct (conversion_answer (isconv_term_view wfΣ hInj hHeads hNorm hComparison left right sorted));
      try reflexivity; exfalso.
    + pose proof (certified.2 (forward eq_refl)). discriminate.
    + pose proof (backward (certified.1 eq_refl)). discriminate.
  - intro equal. rw equal. split; [exact certified.1|exact certified.2].
Qed.
End Certified.

End TemplateConversionComparison.

Export MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionTranslation
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionContexts
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionInference
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInference
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionCorrectness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionCorrectness
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionVariables
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionVariables
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionInferenceSoundness
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionInferenceSoundness
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionEnvironment
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionEnvironment
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionBlock
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionBlock
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionHeadReduction
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionCase
  MetaRocq.SafeChecker.TemplateConversionFoundations.TemplateConversionComparison
  MetaRocq.LazyLegacy.TemplateConversionFoundationsFuel.TemplateConversionComparison.
