(* Distributed under the terms of the MIT license. *)
(** Guard comparison for one checked block, independent of the choice of
    Template and PCUIC guards. Both fixpoints and cofixpoints are covered. *)
From Stdlib Require Import ssreflect.
From MetaRocq.PCUIC.Conversion Require PCUICFixDomainTyping.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICLiftSubst PCUICContextInsertion PCUICAnnotationSkeleton.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateConversionFoundations TemplateRecursiveWellformed TemplateDirectCheckEliminations
  TemplateDirectInductiveCorrectness.
From MetaRocq.SafeChecker Require TemplateBidirectional PCUICSafeConversionComplete.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

(** A restriction on the outputs may be imposed locally. In particular
    this test detects any body that becomes independent of the recursive
    binders only after the annotation caches have been erased. It imposes
    no restriction on members with visible recursion. *)
Definition no_hidden_recursion (out : mfixpoint) :=
  forallb (fun d =>
    negb (avoids_binders #|out| 0 (annotation_skeleton d.(dbody))) ||
    avoids_binders #|out| 0 d.(dbody)) out.

Lemma no_hidden_recursion_spec out :
  no_hidden_recursion out = true <->
  forall d, In d out ->
    avoids_binders #|out| 0 (annotation_skeleton d.(dbody)) = true ->
    avoids_binders #|out| 0 d.(dbody) = true.
Proof.
  unfold no_hidden_recursion. rw forallb_forall. split.
  - intros all d hd free. specialize (all d hd). now rw free in all.
  - intros all d hd. destruct (avoids_binders _ _ _) eqn:free; [apply (all d hd free)|reflexivity].
Qed.

(** The expected type in [annotate_mfix_cons] is always independent of
    the block, because all signatures are lifted past its members. *)
Lemma expected_type_independent (out : mfixpoint) (d : def sort term) :
  avoids_binders #|out| 0 (lift0 #|fix_context out| d.(dtype)) = true.
Proof.
  unfold fix_context. rw List.length_rev mapi_length.
  apply avoids_binders_iff_lift. now exists d.(dtype).
Qed.

(** The type inferred by [annotate_App] (also [annotate_LetIn]) uses
    substitution. For a dependent result, the argument can occur in the
    recovered type. For a nondependent result, no condition on it is needed.
    [k] counts the local binders above the recursive block of length [n]. *)
Lemma inferred_substitution_independent n k B a :
  avoids_binders n (S k) B = true ->
  (avoids_binders n k a = true \/ avoids_binders 1 0 B = true) ->
  avoids_binders n k (subst0 [a] B) = true.
Proof.
  intros free.
  have argument : forall t, avoids_binders n k t = true ->
    avoids_binders n k (subst0 [t] B) = true.
  { intros t ht. apply avoids_binders_iff_lift in ht as [u ->].
    apply avoids_binders_iff_lift in free as [C ->].
    apply avoids_binders_iff_lift. exists (subst0 [u] C).
    symmetry. exact (distr_lift_subst_rec C [u] n 0 k). }
  intros [ha|hb]; [now apply argument|].
  specialize (argument (tSort Sort.type0) eq_refl).
  apply avoids_binders_iff_lift in hb as [C ->].
  rw (simpl_subst_k [a] C 0 1 eq_refl).
  now rw (simpl_subst_k [tSort Sort.type0] C 0 1 eq_refl) in argument.
Qed.

(** Every inferred body type has a representative free of the recursive
    binders, up to PCUIC conversion. This holds before applying any guard. *)
Section BodyTypes.
Import TemplateBidirectional.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (well : wf Σ) (inj : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ)
  (norm : TypingCertificates.DeepNormalizationIn Σ) (cmp : DeclarativeComparisonInjectivity Σ).
Local Abbreviation derives := (annotation_derivation well inj heads norm cmp).

Local Lemma member_checked Γ Ξ raw out i d :
  derives (ej_mfix Γ Ξ raw out) -> nth_error out i = Some d ->
  ∑ rd, (nth_error raw i = Some rd) *
    derives (ej_check (Γ ,,, Ξ) (TemplateBasicAst.dbody rd) d.(dbody)
      (lift0 #|Ξ| d.(dtype))).
Proof.
  revert raw out. induction i as [|i ih]; intros raw out trace at_i;
    inversion trace; subst; try discriminate.
  - injection at_i as <-. eexists. split; [reflexivity|assumption].
  - eapply ih; eassumption.
Qed.

Theorem recovered_body_type Γ raw out i d :
  derives (ej_mfix Γ (fix_context out) raw out) -> nth_error out i = Some d ->
  let Δ := Γ ,,, fix_context out in
  let expected := lift0 #|fix_context out| d.(dtype) in
  ∑ rd inferred s,
    (nth_error raw i = Some rd) *
    derives (ej_infer Δ (TemplateBasicAst.dbody rd) d.(dbody) inferred) *
    (avoids_binders #|out| 0 expected = true) *
    ∥ Σ ⨾ Δ ⊢ inferred ≡ expected : tSort s ∥.
Proof.
  intros trace at_i Δ expected.
  destruct (member_checked _ _ _ _ _ _ trace at_i) as [rd [src check]].
  inversion check; subst.
  exists rd, inferred, s. split.
  - split; [split; assumption|apply expected_type_independent].
  - eapply (PCUICSafeConversionComplete.isconv_term_view_iff _ _ _ _ _ _ _ _).1.
    eassumption.
Qed.
End BodyTypes.

Section Decisions.
Context {gc : GuardChecker} {tgc : TemplateGuardChecker}
  (Σ : global_env_ext) (ds : template_staged_declarations) (co : bool) (Γ : context).
Local Abbreviation accepts := (template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
  ds co (trans_local Γ)).
Local Abbreviation guarded out := (if co then cofix_guard Σ Γ out else fix_guard Σ Γ out).

(** [related] may restrict the bidirectional judgment, for instance to
    well-shaped outputs with no hidden recursion. The same guard input
    can arise from different casted sources. Only inhabited inputs count. *)
Theorem guard_agreement_on_iff
    (related : TemplateBasicAst.mfixpoint Ast.term -> mfixpoint -> Prop) :
  (forall source out, related source out ->
     (accepts (template_guard_view Σ ds source) = true <-> guarded out)) <->
  ((forall source out, related source out ->
      (accepts (template_guard_view Σ ds source) = true <->
       exists other chosen, related other chosen /\
         template_guard_view Σ ds other = template_guard_view Σ ds source /\ guarded chosen)) /\
   (forall source source' out out', related source out -> related source' out' ->
      template_guard_view Σ ds source = template_guard_view Σ ds source' ->
      guarded out -> guarded out')).
Proof.
  split.
  - intro agree. split.
    + intros source out rel. split.
      * intro yes. exists source, out. split; [exact rel|]. split; [reflexivity|now apply (agree _ _ rel)].
      * intros [other [chosen [rc [same gd]]]]. rw -same. now apply (agree _ _ rc).
    + intros source source' out out' a b same gd.
      apply (agree _ _ b). rw -same. now apply (agree _ _ a).
  - intros [one stable] source out rel. rw (one _ _ rel). split.
    + intros [other [chosen [rc [same gd]]]]. exact (stable _ _ _ _ rc rel same gd).
    + intro gd. exists source, out. auto.
Qed.
End Decisions.

Section Checked.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {tgc : TemplateGuardChecker}
  (Σ : global_env_ext) ds (co : bool) Γ out
  (well : wf Σ) (staged : staged_declarations_translation Σ.1.(declarations) ds)
  (inj : DeepTypeCtorInjStatement Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
  (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) out)
  (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
Local Abbreviation accepts := (template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
  ds co (trans_local Γ)).
Local Abbreviation guarded := (if co then cofix_guard Σ Γ out else fix_guard Σ Γ out).
Local Abbreviation shape := (if co then wf_cofixpoint Σ out else wf_fixpoint Σ out).
Local Abbreviation erased := (map template_erased_definition out).

(** Exact reduction for arbitrary guards. A failed shape test hides any
    difference between the guard decisions. No obligations or agreement
    on other blocks are required. *)
Theorem recursive_guard_agreement_iff source
    (same : template_guard_view Σ ds source = erased) :
  ((template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds co
      (trans_local Γ) (template_guard_view Σ ds source) = true <-> guarded /\ shape)
   <-> (shape -> (accepts (template_guard_view Σ ds source) = true <-> guarded))).
Proof.
  have shape_iff :
    (if co then direct_wf_cofixpoint ds erased else direct_wf_fixpoint ds erased) = true <-> shape.
  { destruct co.
    - split; [exact (direct_wf_cofixpoint_sound well inj norm staged types)|
              exact (direct_wf_cofixpoint_complete well staged types)].
    - split; [exact (direct_wf_fixpoint_sound well inj norm staged types bodies)|
              exact (direct_wf_fixpoint_complete well staged types)]. }
  unfold template_recursive_guard. rw same Bool.andb_true_iff shape_iff. tauto.
Qed.

Context {correspondence : TemplateGuardCorrespondence}
  (cmp : DeclarativeComparisonInjectivity Σ) (local : wf_local Σ Γ).

Lemma guard_readback_iff (formed : shape) :
  accepts erased = true <-> guarded.
Proof.
  split.
  - exact (template_guard_acceptance_sound Σ ds co Γ out well staged inj norm cmp
      local types bodies formed).
  - exact (template_guard_acceptance_complete Σ ds co Γ out well staged inj norm cmp
      local types bodies formed).
Qed.

(** Even when readback changes syntax, preserving the Template verdict
    suffices, and is necessary. *)
Theorem guard_source_iff raw (formed : shape) :
  (accepts raw = true <-> guarded) <-> accepts raw = accepts erased.
Proof.
  rw -(guard_readback_iff formed).
  destruct (accepts raw), (accepts erased); intuition discriminate.
Qed.

Corollary recursive_guard_view_iff source (same : template_guard_view Σ ds source = erased) :
  template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds co
    (trans_local Γ) (template_guard_view Σ ds source) = true <-> guarded /\ shape.
Proof.
  apply (recursive_guard_agreement_iff _ same). intro formed.
  rw same. exact (guard_readback_iff formed).
Qed.
End Checked.

(** The soundness direction needs just one admissible output per accepted
    input. A client chooses the restriction, for example [no_hidden_recursion]
    or a condition on only the caches inspected by its guard. *)
Section Recovery.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {tgc : TemplateGuardChecker}.

Definition block_restriction := global_env_ext -> template_staged_declarations ->
  bool -> context -> TemplateBasicAst.mfixpoint Ast.term -> mfixpoint -> Prop.

Definition checked_reannotation (allow : block_restriction)
    (Σ : global_env_ext) ds co Γ source out (well : wf Σ)
    (inj : DeepTypeCtorInjStatement Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
    (cmp : DeclarativeComparisonInjectivity Σ) : Type :=
  (allow Σ ds co Γ source out *
   TemplateBidirectional.annotation_derivation well inj (comparison_neutral_injectivity cmp) norm cmp
     (TemplateBidirectional.ej_mfix Γ (fix_context out) source out) *
   All (on_def_type (lift_typing1 (typing Σ)) Γ) out *
   All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out)%type.

Definition guard_comparison_on (compare : Prop -> Prop -> Prop) (allow : block_restriction) : Prop :=
  forall (Σ : global_env_ext) ds co Γ source out well inj norm cmp,
    staged_declarations_translation Σ.1.(declarations) ds ->
    wf_local Σ Γ ->
    checked_reannotation allow Σ ds co Γ source out well inj norm cmp ->
    template_guard_view Σ ds source = map template_erased_definition out ->
    (if co then wf_cofixpoint Σ out else wf_fixpoint Σ out) ->
    compare (template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds co
       (trans_local Γ) (template_guard_view Σ ds source) = true)
      (if co then cofix_guard Σ Γ out else fix_guard Σ Γ out).

Definition guard_compatible_on := guard_comparison_on iff.
Definition guard_sound_on := guard_comparison_on (fun p q => p -> q).

Lemma compatible_sound_on allow : guard_compatible_on allow -> guard_sound_on allow.
Proof.
  intros agree Σ ds co Γ source out well inj norm cmp tr local checked same formed.
  exact (proj1 (agree Σ ds co Γ source out well inj norm cmp tr local checked same formed)).
Qed.

(** The old correspondence and bidirectional compatibility each suffice
    separately. Neither is required to hold outside the chosen domain. *)
Lemma correspondence_compatible_on {corr : TemplateGuardCorrespondence} allow :
  guard_compatible_on allow.
Proof.
  intros Σ ds co Γ source out well inj norm cmp tr local [[[_ _] types] bodies] same formed.
  rw same. exact (guard_readback_iff Σ ds co Γ out well tr inj norm types bodies cmp local formed).
Qed.

Lemma bidirectional_compatible_on {compat : TemplateGuardCompatibility} allow :
  guard_compatible_on allow.
Proof.
  intros Σ ds co Γ source out well inj norm cmp tr local [[[_ trace] _] _] _ _.
  exact (template_guard_iff Σ ds co Γ source out well inj
    (comparison_neutral_injectivity cmp) norm cmp tr local trace).
Qed.

Definition recover_on (allow : block_restriction) : Prop :=
  forall (Σ : global_env_ext) ds (well : wf Σ)
    (inj : DeepTypeCtorInjStatement Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
    (cmp : DeclarativeComparisonInjectivity Σ),
    staged_declarations_translation Σ.1.(declarations) ds ->
    forall Γ co raw initial,
    map template_erased_definition initial = raw ->
    wf_local Σ Γ ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) initial ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context initial) Γ) initial ->
    template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds co
      (trans_local Γ) raw = true ->
    ∥ ∑ source : TemplateBasicAst.mfixpoint Ast.term, ∑ out : mfixpoint, ProofProduct
        (template_guard_view Σ ds source = raw /\ map template_erased_definition out = raw)
        (checked_reannotation allow Σ ds co Γ source out well inj norm cmp *
         (if co return Type then unit else All (on_obligation (typing Σ) Γ) (guard_obligations Σ out))) ∥.

Lemma guard_blocks_on allow (agree : guard_sound_on allow)
    (recover : recover_on allow) (assumptions : direct_kernel_assumptions) :
    direct_kernel_blocks.
Proof.
  intros Σ ds well tr Γ co raw initial erased local types bodies accepted.
  destruct (kernel_injectivity assumptions Σ well) as [inj].
  destruct (kernel_normalization assumptions Σ well) as [norm].
  destruct (kernel_comparison assumptions Σ well) as [cmp].
  destruct (recover Σ ds well inj norm cmp tr Γ co raw initial erased local types bodies accepted)
    as [[source [out [[view same] [checked obs]]]]].
  pose proof (ok := agree Σ ds co Γ source out well inj norm cmp tr local checked
    (eq_trans view (eq_sym same))).
  destruct checked as [[[_ _] sigs] defs].
  apply Bool.andb_true_iff in accepted as [yes formed].
  rw -view in yes. rw -same in formed.
  apply sq. exists out. split; [now rw erased|].
  intros n d sel. destruct co.
  - pose proof (shape := direct_wf_cofixpoint_sound well inj norm tr sigs formed).
    exact (type_CoFix Σ Γ out n d local (ok shape yes) sel (All_def_type_c_of sigs)
      (All_def_body_c_of defs) shape).
  - pose proof (shape := direct_wf_fixpoint_sound well inj norm tr sigs defs formed).
    exact (type_Fix Σ Γ out n d local (ok shape yes) sel (All_def_type_c_of sigs)
      (All_def_body_c_of defs) shape obs
      (PCUICFixDomainTyping.domain_obligations_typed well norm inj Γ out (ok shape yes) obs
         defs)).
Qed.
End Recovery.

From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
Lemma certify_kernel_on {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop {cf : checker_flags} {gcc : GuardCheckerCorrect} allow :
  guard_sound_on allow -> recover_on allow -> sprop = use_sprop ->
  direct_kernel_assumptions -> direct_kernel_environment_certificate sprop.
Proof.
  intros agree recover flags assumptions.
  exact (certify_direct_blocks sprop (guard_blocks_on allow agree recover assumptions) flags assumptions).
Qed.
