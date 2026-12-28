(* Distributed under the terms of the MIT license. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker.SyntacticPositivity Require Import TemplateSyntacticPositivity.
From MetaRocq.PCUIC.SyntacticPositivity Require PCUICSyntacticPositivity.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICAlphaAdmissible.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalValueInjectivity.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateBlockReadback
  TemplateCheckCompleteness TemplateRecovery TemplateDirectCheck TemplateDirectInductiveCorrectness.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
From MetaRocq.PCUIC Require Import PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.

From MetaRocq.SafeChecker Require Import TemplatePositivitySpecification.

From MetaRocq.PCUIC Require Import PCUICLiftSubst PCUICAnnotationSkeleton
  PCUICAnnotatedTerm PCUICSubstCongr PCUICWeakeningTyp
  PCUICCumulativitySpec PCUICWfUniverses PCUICTelescopeWf PCUICGlobalEnv PCUICConversionChain
  PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICContextSubst PCUICCtxInst
  PCUICAbstractUniverseIdentity PCUICUnivSubstitutionConv PCUICWeakeningEnv PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalSound PCUICNormalSound
  PCUICChainCollapse PCUICArityRaise PCUICProductChains PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityUniformParameters
  PCUICSyntacticPositivityUniformParametersLemmas.
From Equations.Prop Require Import DepElim.

From Partial Require Import Util Partial PFix.

(** Expose one step of the Template argument check through casts and applications. *)
Lemma template_positive_argument_unfold kn ninds t :
  positive_argument kn ninds t =
  if template_no_ind_occ kn t then true else
  match t with
  | Ast.tCast value _ ty => template_no_ind_occ kn ty && positive_argument kn ninds value
  | Ast.tProd _ A B => template_no_ind_occ kn A && positive_argument kn ninds B
  | Ast.tLetIn _ value A body => template_no_ind_occ kn value && template_no_ind_occ kn A &&
      positive_argument kn ninds body
  | _ => let '(head, args) := AstUtils.decompose_app t in
      match head with
      | Ast.tInd ind _ => eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) &&
          forallb (template_no_ind_occ kn) args
      | _ => false
      end
  end.
Proof. destruct t; reflexivity. Qed.

(** Expose one step of the PCUIC argument check after inspecting its annotation skeleton. *)
Lemma pcuic_positive_argument_unfold kn ninds t :
  PCUICSyntacticPositivity.positive_argument kn ninds t =
  if no_ind_occ kn t then true else
  match t with
  | tUp _ _ A | tUpA _ _ A => PCUICSyntacticPositivity.positive_argument kn ninds A
  | tProd _ _ _ A B => no_ind_occ kn A &&
      PCUICSyntacticPositivity.positive_argument kn ninds B
  | tLetIn _ _ value A body _ => no_ind_occ kn value &&
      no_ind_occ kn A && PCUICSyntacticPositivity.positive_argument kn ninds body
  | tInd ind _ args => eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) &&
      forallb (no_ind_occ kn) args
  | _ => false
  end.
Proof. destruct t; reflexivity. Qed.

Section TypedCoincidence.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Variable Σ : PCUICEnvironment.global_env_ext.
Hypothesis wfΣ : wf Σ.
Hypothesis injectivity : DeepTypeCtorInjStatement Σ.
Hypothesis heads : DeclarativeNeutralInjectivity Σ.
Hypothesis normalization : TypingCertificates.DeepNormalizationIn Σ.

(** A typed function's translation cannot have an inductive head. *)
Lemma typed_function_head Γ t na sA sB A B :
  typing Σ Γ t (tProd na sA sB A B) ->
  ordinary_template_head (application_head (trans t)).
Proof.
  intro typed.
  exact (typed_function_ordinary_head wfΣ injectivity heads normalization
    typed _ _ _ _ _ typed).
Qed.

(** Strict positivity of a typed field is invariant under annotation erasure. *)
Lemma positive_argument_trans kn ninds Γ t T :
  typing Σ Γ t T ->
  positive_argument kn ninds (trans t) = PCUICSyntacticPositivity.positive_argument kn ninds t.
Proof.
  induction t using term_forall_list_ind in Γ, T |- *; intro typed;
    rw template_positive_argument_unfold pcuic_positive_argument_unfold no_ind_occ_trans;
    match goal with |- (if ?b then _ else _) = _ => destruct b eqn:absent end;
    try reflexivity; cbn [trans AstUtils.decompose_app]; rw ?no_ind_occ_trans;
    try reflexivity.
  - f_equal. exact (IHt2 _ _ (inversion_tProd typed).2).
  - destruct (inversion_tLetIn typed) as [r [_ [_ body]]].
    f_equal. exact (IHt3 _ _ body).
  - pose proof (head := typed_function_head _ _ _ _ _ _ _
      (inversion_tApp (wfΣ := wfΣ) typed).2.2.1).
    destruct (trans t3); cbn [Ast.mkApps AstUtils.decompose_app application_head ordinary_template_head] in *;
      try discriminate; try reflexivity.
    match goal with f : Ast.term |- _ => destruct f; cbn in *; try discriminate; reflexivity end.
  - assert (arguments : forallb (template_no_ind_occ kn) (map trans args) =
        forallb (no_ind_occ kn) args).
    { rw forallb_map. apply forallb_ext. intro x. apply no_ind_occ_trans. }
    destruct args; cbn [map Ast.mkApps AstUtils.decompose_app] in *;
      try reflexivity. now rw arguments.
  - destruct args; reflexivity.
  - destruct p as [tag []]; reflexivity.
  - pose proof (IHt _ _ (inversion_tUp typed).1) as agreement.
    rw template_positive_argument_unfold no_ind_occ_trans in agreement.
    cbn [no_ind_occ] in absent. now rw absent in agreement.
  - destruct (inversion_tUpA typed) as [na [sa [sb [a [b [s [st [su [_ [family _]]]]]]]]]].
    pose proof (IHt2 _ _ family) as agreement.
    rw template_positive_argument_unfold no_ind_occ_trans in agreement.
    cbn [no_ind_occ] in absent. now rw absent in agreement.
Qed.

(** Constructor agreement preserves rejection as well as acceptance. *)
Lemma positive_constructor_trans kn ninds component Γ t T :
  typing Σ Γ t T ->
  TemplateSyntacticPositivity.positive_constructor kn ninds component (trans t) =
    PCUICSyntacticPositivity.positive_constructor kn ninds component t.
Proof.
  induction t using term_forall_list_ind in Γ, T |- *; intro typed;
    cbn [trans TemplateSyntacticPositivity.positive_constructor PCUICSyntacticPositivity.positive_constructor
      AstUtils.decompose_app]; rw ?no_ind_occ_trans; try reflexivity.
  - destruct (inversion_tProd typed) as [[_ [sa [domain _]]] body].
    rw (positive_argument_trans _ _ _ _ _ domain) (IHt2 _ _ body). reflexivity.
  - destruct (inversion_tLetIn typed) as [r [_ [_ body]]].
    rw (IHt3 _ _ body). reflexivity.
  - pose proof (head := typed_function_head _ _ _ _ _ _ _
      (inversion_tApp (wfΣ := wfΣ) typed).2.2.1).
    destruct (trans t3); cbn [Ast.mkApps AstUtils.decompose_app application_head ordinary_template_head] in *;
      try discriminate; try reflexivity.
    match goal with f : Ast.term |- _ => destruct f; cbn in *; try discriminate; reflexivity end.
  - assert (arguments : forallb (template_no_ind_occ kn) (map trans args) =
        forallb (no_ind_occ kn) args).
    { rw forallb_map. apply forallb_ext. intro x. apply no_ind_occ_trans. }
    destruct args; cbn [map Ast.mkApps AstUtils.decompose_app] in *;
      try reflexivity.
    cbn [TemplateSyntacticPositivity.positive_constructor AstUtils.decompose_app]. now rw arguments.
  - destruct args; reflexivity.
  - destruct p as [tag []]; reflexivity.
  - exact (IHt _ _ (inversion_tUp typed).1).
  - destruct (inversion_tUpA typed) as [na [sa [sb [a [b [s [st [su [_ [family _]]]]]]]]]].
    exact (IHt2 _ _ family).
Qed.
End TypedCoincidence.

Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.

Import PCUICEnvironment.

(** Typed candidate constructors agree in both directions. No assumption says
    that the candidate passes either positivity checker. *)
Lemma template_syntactic_constructor_coincides
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
  forall Σ kn mib template_mib i component j ctor,
    let checking_Σ := arities_env Σ kn mib in
    trans_minductive_body kn mib = Some template_mib ->
    nth_error mib.(ind_bodies) i = Some component ->
    nth_error component.(ind_ctors) j = Some ctor ->
    wf checking_Σ ->
    DeepTypeCtorInjStatement checking_Σ ->
    DeclarativeNeutralInjectivity checking_Σ ->
    TypingCertificates.DeepNormalizationIn checking_Σ ->
    welltyped checking_Σ [] ctor.(cstr_type) ->
    check_constructor kn template_mib i
      (trans_constructor_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
        (abstract_ind_instance mib) ctor) = true <->
    syntactic_positivity_checker Σ kn mib i ctor.(cstr_type) = true.
Proof.
  intros Σ kn mib raw i component j ctor.
  cbn zeta. intros erased selected constructed wfΣ injectivity heads normalization [T typed].
  unfold check_constructor,
    syntactic_positivity_checker.
  cbn zeta.
  change (TemplateSyntacticPositivity.positive_constructor kn #|raw.(Ast.Env.ind_bodies)| i
    (Ast.subst (TemplateConversionBlock.template_block_values kn
      (Instance.of_level_instance (abstract_instance raw.(Ast.Env.ind_universes))) raw.(Ast.Env.ind_bodies)) 0
      (trans_constructor_body kn #|mib.(PCUICEnvironment.ind_bodies)|
        #|mib.(PCUICEnvironment.ind_params)|
        (PCUICAst.abstract_ind_instance mib) ctor).(Ast.Env.cstr_type)) = true <->
      PCUICSyntacticPositivity.positive_constructor kn #|mib.(PCUICEnvironment.ind_bodies)|
        i ctor.(PCUICEnvironment.cstr_type) = true).
  rw TemplateConversionBlock.template_subst_block.
  rw (TemplateConversionBlock.template_translated_block_length _ _ _ erased).
  rw (direct_translated_universes _ _ _ erased).
  cbn [trans_constructor_body].
  rw (name_abstract_trans kn #|mib.(PCUICEnvironment.ind_bodies)|
    (PCUICAst.abstract_ind_instance mib) ctor.(PCUICEnvironment.cstr_type) 0).
  rw (positive_constructor_trans _ wfΣ injectivity heads normalization _ _ _ _ _ _ typed).
  reflexivity.
Qed.

(** Erasure preserves whether a context contains only assumptions. *)
Lemma assumption_contextb_trans ctx :
  assumption_contextb (trans_local ctx) = is_assumption_context ctx.
Proof.
  induction ctx as [|[na [value|] A s] ctx ih]; cbn; auto.
Qed.

(** The arity environment already contains the signatures of all members.
    Read each constructor's typing derivation from its checked body. *)
Local Lemma template_syntactic_positivity_shape
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) kn mib raw
    (erased : trans_minductive_body kn mib = Some raw)
    (typed_bodies : Alli (on_ind_body (lift_typing typing) Σ kn mib) 0 mib.(ind_bodies)) :
  let checking_Σ := arities_env Σ kn mib in
  wf checking_Σ ->
  DeepTypeCtorInjStatement checking_Σ ->
  DeclarativeNeutralInjectivity checking_Σ ->
  TypingCertificates.DeepNormalizationIn checking_Σ ->
  check_syntactic_positivity kn raw =
  PCUICSyntacticPositivity.check_syntactic_positivity_shape kn mib.
Proof.
  cbn zeta. intros wfΣ injectivity heads normalization.
  assert (params : raw.(Ast.Env.ind_params) = trans_local mib.(ind_params)).
  { unfold trans_minductive_body in erased.
    destruct (map_option_out _) eqn:translated_bodies; [now inversion erased|discriminate]. }
  have related := direct_translated_bodies kn mib raw erased.
  assert (index_checks : forallb (fun body => assumption_contextb body.(Ast.Env.ind_indices))
      raw.(Ast.Env.ind_bodies) = forallb (fun body => is_assumption_context body.(ind_indices))
        mib.(ind_bodies)).
  { clear -related. induction related as [|p t ps ts [head] tail ih]; cbn; auto.
    now rw (template_translated_indices _ _ _ _ _ _ head) assumption_contextb_trans ih. }
  assert (constructors : forall i body rawbody,
      nth_error mib.(ind_bodies) i = Some body ->
      trans_one_ind_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
        (abstract_ind_instance mib) body = Some rawbody ->
      forallb (check_constructor kn raw i) rawbody.(Ast.Env.ind_ctors) =
      forallb (fun ctor => PCUICSyntacticPositivity.positive_constructor kn
        #|mib.(ind_bodies)| i ctor.(cstr_type)) body.(ind_ctors)).
  { intros i body rawbody selected translated.
    rw (template_translated_inductive_constructors _ _ _ _ _ _ translated) forallb_map.
    apply eq_true_iff_eq.
    split; intro accepted; apply forallb_forall; intros ctor member;
      pose proof (proj1 (forallb_forall _ _) accepted ctor member) as verdict.
    all: destruct (In_nth_error _ _ member) as [j found];
      pose proof (Alli_nth_error _ _ _ _ _ _ typed_bodies selected) as valid;
      destruct (All2_nth_error_Some j ctor (onConstructors valid) found) as [sorts [_ checked]];
      destruct (on_ctype checked) as [_ [r [typed _]]];
      pose proof (template_syntactic_constructor_coincides Σ kn mib raw i body j ctor
        erased selected found wfΣ injectivity heads normalization (iswelltyped typed)) as agrees;
      tauto. }
  assert (checks : forall i bodies raws,
      (forall j body, nth_error bodies j = Some body -> nth_error mib.(ind_bodies) (i+j) = Some body) ->
      All2 (fun body rawbody => Box (trans_one_ind_body kn #|mib.(ind_bodies)| #|mib.(ind_params)|
        (abstract_ind_instance mib) body = Some rawbody)) bodies raws ->
      alli (fun j body => forallb (check_constructor kn raw j) body.(Ast.Env.ind_ctors)) i raws =
      alli (check_inductive_body (fun j ctor => PCUICSyntacticPositivity.positive_constructor kn
        #|mib.(ind_bodies)| j ctor.(cstr_type))) i bodies).
  { intros i bodies raws lookup pair.
    induction pair as [|p t ps ts [head] tail ih] in i, lookup |- *; cbn; auto.
    assert (selected : nth_error mib.(ind_bodies) i = Some p).
    { replace i with (i + 0) by lia. now apply lookup. }
    unfold check_inductive_body at 1.
    rw (constructors i p t selected head).
    f_equal. apply ih. intros j body found.
    replace (S i + j) with (i + S j) by lia. now apply lookup. }
  unfold check_syntactic_positivity, PCUICSyntacticPositivity.check_syntactic_positivity_shape,
    check_mutual_inductive_body.
  rw params assumption_contextb_trans index_checks.
  rw (checks 0 _ _ (fun _ _ found => found) related).
  reflexivity.
Qed.

Import ComputationalSoundness.

Section TypedTrivialLifts.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (norm : TypingCertificates.DeepNormalizationIn Σ)
  (inj : DeepTypeCtorInjStatement Σ).

Local Lemma arity_up_final_sort T s s' :
  PCUICAst.arity_concl T = Some s ->
  PCUICAst.arity_concl (PCUICAst.arity_up T s') = Some s'.
Proof. induction T; cbn; try discriminate; auto. Qed.

(** Conversion chains preserve the terminal sort of syntactic arities. *)
Local Lemma chain_arity_final_sort Γ T U s s' r :
  PCUICAst.arity_concl T = Some s ->
  PCUICAst.arity_concl U = Some s' ->
  Σ ⨾ Γ ⊢ T : tSort r ->
  Chain Σ Γ T U -> eq_sort Σ s s'.
Proof.
  induction T in U, Γ, r, s, s' |- *; destruct U;
    cbn [PCUICAst.arity_concl]; try discriminate.
  - intros [= <-] [= <-] source chain.
    eapply (chain_sorts_collapse wfΣ norm inj).
    + exact (typing_wf_local source).
    + exact (conv_boundary_Sort_wf source).
    + exact chain.
  - intros _ _ source chain.
    destruct (chain_target_sorted_any wfΣ chain _ source) as [r' target].
    exfalso. eapply (PCUICChainCollapse.chain_prod_sort_absurd wfΣ norm inj target).
    exact (chain_sym chain).
  - intros _ _ source chain.
    exfalso. exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ norm inj source chain).
  - intros concl concl' source chain.
    eapply IHT2; [exact concl|exact concl'|exact (inversion_Prod_codom source)|].
    exact (chain_product_codomains wfΣ norm inj source chain).
Qed.

(** The sort used by arity raising agrees with the sort assigned by typing
    when the terminal universe stays equal under the constraints. *)
Local Lemma trivial_arity_sorting Γ T s s' r :
  PCUICAst.arity_concl T = Some s ->
  eq_sort Σ s s' ->
  Σ ⨾ Γ ⊢ T : tSort r ->
  eq_sort Σ r (PCUICAst.arity_up_sort T s') ×
  (trivial_arity_lift Σ T s' = true).
Proof.
  induction T in Γ, r, s, s' |- *; cbn [PCUICAst.arity_concl PCUICAst.arity_up_sort
    trivial_arity_lift]; try discriminate.
  - intros [= <-] equal typed.
    split; [|exact (proj2 (syntactic_eq_sort_spec _ _ _) equal)].
    etransitivity.
    + exact (sort_of_type_compare wfΣ norm inj typed
        (type_Sort _ _ _ (typing_wf_local typed) (conv_boundary_Sort_wf typed))).
    + exact (compare_sort_super' equal).
  - intros concl equal typed.
    pose proof (inversion_Prod_dom typed) as domain.
    pose proof (inversion_Prod_codom typed) as codomain.
    destruct (IHT2 _ _ _ _ concl equal codomain) as [codomain_eq trivial].
    rw (proj2 (syntactic_eq_sort_spec _ _ _) codomain_eq) /= trivial.
    split; [|reflexivity].
    eapply eq_sort_trans.
    + exact (sort_of_type_compare wfΣ norm inj typed (type_Prod _ _ _ _ _ _ _ domain codomain)).
    + apply compare_sort_product'; [reflexivity|exact codomain_eq].
Qed.

(** Each lift raises the terminal sort of the variable's arity. If its
    overall terminal sort stays equal, all the individual lifts are trivial. *)
Local Lemma uniform_lift_stack Γ k arg A A' U T b s r r' :
  Σ ⨾ Γ ⊢ tRel k : A' ->
  Chain Σ Γ A' U ->
  PCUICAst.arity_concl U = Some b ->
  Σ ⨾ Γ ⊢ U : tSort r' ->
  annotation_skeleton arg = tRel k ->
  Σ ⨾ Γ ⊢ arg : A ->
  Chain Σ Γ A T ->
  PCUICAst.arity_concl T = Some s ->
  Σ ⨾ Γ ⊢ T : tSort r ->
  leq_sort (global_ext_constraints Σ) b s ×
  (eq_sort Σ b s -> trivial_parameter_lifts Σ arg = true).
Proof.
  intros ref ref_chain u_final u_typed.
  induction arg in A, T, s, r |- *; simpl; try discriminate.
  - intros [= <-] typed chain t_final t_typed.
    split; [apply eq_leq_sort|reflexivity].
    eapply (chain_arity_final_sort _ _ _ _ _ _ u_final t_final u_typed).
    exact (chain_trans (chain_sym ref_chain) (chain_trans (typing_unique wfΣ _ _ _ _ ref typed) chain)).
  - intros reference typed chain t_final t_typed.
    destruct (inversion_tUp typed) as [inner [wtarget order]].
    pose proof (type_Up _ _ _ _ _ (typing_tUp_cumulative typed) inner wtarget order) as raised.
    pose proof (type_Sort _ _ _ (typing_wf_local typed) wtarget) as lifted_type.
    pose proof (chain_arity_final_sort Γ (tSort s') T s' s _ eq_refl t_final lifted_type
      (chain_trans (typing_unique wfΣ _ _ _ _ raised typed) chain)) as end_eq.
    pose proof (type_Sort _ _ _ (typing_wf_local typed) (typing_wf_sort wfΣ inner)) as source_type.
    destruct (IHarg (tSort s0) (tSort s0) s0 _ reference inner (chain_nil _ _ _) eq_refl source_type) as [lo ih].
    split.
    + etransitivity; [exact lo|]. etransitivity; [exact order|now apply eq_leq_sort].
    + intro same.
      assert (reverse_order : leq_sort (global_ext_constraints Σ) s' s0).
      { etransitivity; [apply eq_leq_sort; exact end_eq|].
        etransitivity; [apply eq_leq_sort; symmetry; exact same|exact lo]. }
      assert (lift_eq : eq_sort Σ s0 s').
      { now apply leq_sort_antisym. }
      rw (proj2 (syntactic_eq_sort_spec _ _ _) lift_eq) /=.
      apply ih. apply leq_sort_antisym; [exact lo|].
      etransitivity; [apply eq_leq_sort; exact lift_eq|].
      etransitivity; [apply eq_leq_sort; exact end_eq|apply eq_leq_sort; symmetry; exact same].
  - intros reference typed chain t_final t_typed.
    destruct (inversion_tUpA_parts typed)
      as (na & sA & sB & D & B & low & u & v & e & inner & source & concl & wtarget & order & target).
    subst arg1.
    pose proof (typing_tUpA_relevant typed) as relevant.
    pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ (typing_tUpA_cumulative typed) inner source concl relevant wtarget order target) as raised.
    pose proof (arity_up_final_sort (tProd na sA sB D B) low s' concl) as target_final.
    pose proof (chain_arity_final_sort _ _ _ _ _ _ target_final t_final target
      (chain_trans (typing_unique wfΣ _ _ _ _ raised typed) chain)) as end_eq.
    destruct (IHarg2 _ _ _ _ reference inner (chain_nil _ _ _) concl source) as [lo ih].
    split.
    + etransitivity; [exact lo|]. etransitivity; [exact order|now apply eq_leq_sort].
    + intro same.
      assert (reverse_order : leq_sort (global_ext_constraints Σ) s' low).
      { etransitivity; [apply eq_leq_sort; exact end_eq|].
        etransitivity; [apply eq_leq_sort; symmetry; exact same|exact lo]. }
      assert (lift_eq : eq_sort Σ low s') by now apply leq_sort_antisym.
      rw (trivial_arity_sorting Γ (tProd na sA sB D B) low s' u concl lift_eq source).2 /=.
      apply ih. apply leq_sort_antisym; [exact lo|].
      etransitivity; [apply eq_leq_sort; exact lift_eq|].
      etransitivity; [apply eq_leq_sort; exact end_eq|apply eq_leq_sort; symmetry; exact same].
Qed.

(** The checked argument and the corresponding declaration variable have
    related types, so explicit lifts erased by uniformity leave sorts equal. *)
Local Lemma typed_uniform_parameter_lifts Γ arg k A A' :
  annotation_skeleton arg = tRel k ->
  Σ ⨾ Γ ⊢ arg : A ->
  Σ ⨾ Γ ⊢ tRel k : A' ->
  Chain Σ Γ A A' ->
  trivial_parameter_lifts Σ arg = true.
Proof.
  intros reference typed ref chain.
  destruct arg; try discriminate; [reflexivity| |].
  - destruct (inversion_tUp typed) as [inner [ws order]].
    pose proof (type_Up _ _ _ _ _ (typing_tUp_cumulative typed) inner ws order) as raised.
    pose proof (type_Sort _ _ _ (typing_wf_local typed) ws) as hT.
    pose proof (typing_unique wfΣ _ _ _ _ typed raised) as tc.
    destruct (uniform_lift_stack _ _ _ _ _ _ _ _ _ _ _ ref
      (chain_trans (chain_sym chain) tc) eq_refl hT reference typed tc eq_refl hT)
      as [_ done].
    now apply done.
  - destruct (inversion_tUpA_parts typed)
      as (na & sA & sB & D & B & low & u & v & e & inner & source & concl & ws & order & target).
    subst arg1.
    pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ (typing_tUpA_cumulative typed) inner source concl
      (typing_tUpA_relevant typed) ws order target) as raised.
    pose proof (arity_up_final_sort (tProd na sA sB D B) low s' concl) as hconcl.
    pose proof (typing_unique wfΣ _ _ _ _ typed raised) as tc.
    destruct (uniform_lift_stack _ _ _ _ _ _ _ _ _ _ _ ref
      (chain_trans (chain_sym chain) tc) hconcl target reference typed tc hconcl target)
      as [_ done].
    now apply done.
Qed.
End TypedTrivialLifts.

(** Identical telescopes satisfy the telescope relation. *)
Local Lemma related_telescope_identity
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ :
  wf_local Σ Γ -> wf_local Σ Δ -> tel_rel (Σ := Σ) Γ Γ (List.rev Δ) (List.rev Δ).
Proof.
  intros local telescope.
  assert (ambient : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev Δ))).
  { rewrite List.rev_involutive. change (wf_local Σ (Γ ,,, Δ)).
    exact (PCUICWeakeningTyp.weaken_wf_local Γ local telescope). }
  pose proof (tel_rel_conv_subslet wfΣ (normal_ctx_move_refl local) (List.rev Δ)
    [] [] [] ambient (conv_subslet_nil Γ)) as related.
  now rewrite !subst_telescope_empty in related.
Qed.

Section UniformTypedSpine.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (norm : TypingCertificates.DeepNormalizationIn Σ)
  (inj : DeepTypeCtorInjStatement Σ).

(** The recursive occurrence and the source parameters traverse related
    telescopes. Every argument pair has the same variable skeleton. *)
Local Lemma uniform_telescope_argument_lifts Γ Δ Δ' args args' :
  tel_rel (Σ := Σ) Γ Γ Δ Δ' ->
  ctx_inst (typing Σ) Γ args Δ ->
  ctx_inst (typing Σ) Γ args' Δ' ->
  All2 (fun a a' => (∑ i, (annotation_skeleton a = tRel i) × (a' = tRel i))) args args' ->
  forallb (trivial_parameter_lifts Σ) args = true.
Proof.
  intro related.
  induction related as [|na s A Δ na' s' A' Δ' chain rest ih|na s b A Δ na' s' b' A' Δ' rest ih]
    in args, args' |- *; intros left right agreement.
  - depelim left. reflexivity.
  - depelim left. depelim right. depelim agreement.
    destruct s0 as [index [view ->]].
    pose proof (typed_uniform_parameter_lifts wfΣ norm inj Γ i index A A' view t0 t1 chain) as trivial.
    pose proof (trivial_parameter_lifts_conversion wfΣ Γ i index A trivial view t0) as converted.
    cbn [forallb]. apply andb_true_iff. split.
    + exact trivial.
    + eapply ih; eassumption.
  - depelim left. depelim right. eapply ih; eassumption.
Qed.
(** Apply the spine lemma to the uniform prefix of a recursive occurrence.
    Canonical arguments come from the surrounding uniform-parameter context. *)
Local Lemma uniform_recursive_prefix_lifts base uniform suffix prefix args :
  let Γ := base ,,, uniform ,,, prefix in
  let n := context_assumptions uniform in
  let canonical := to_extended_list_k uniform #|prefix| in
  wf_local Σ Γ -> wf_local Σ (uniform ,,, suffix) ->
  ctx_inst (typing Σ) Γ args (List.rev (uniform ,,, suffix)) ->
  All2 (fun a a' => (∑ i, (annotation_skeleton a = tRel i) × (a' = tRel i)))
    (firstn n args) canonical ->
  forallb (trivial_parameter_lifts Σ) (firstn n args) = true.
Proof.
  intros Γ n canonical local telescope source agreement.
  pose proof (All_local_env_app_inv telescope).1 as uniform_local.
  assert (split_tel : List.rev (uniform ,,, suffix) = List.rev uniform ++ List.rev suffix).
  { unfold app_context. apply List.rev_app_distr. }
  rewrite split_tel in source.
  generalize (ctx_inst_app_inv source).
  rewrite context_assumptions_rev. intros [left tail].
  pose proof (ctx_inst_closed_prefix wfΣ base uniform prefix
    uniform_local local) as right.
  change (ctx_inst (typing Σ) Γ canonical (List.rev uniform)) in right.
  pose proof (related_telescope_identity wfΣ Γ uniform local uniform_local)
    as related.
  exact (uniform_telescope_argument_lifts Γ _ _ _ _ related left right agreement).
Qed.
(** At a recursive head, the uniform-prefix recognizer identifies exactly
    the variables of the surrounding uniform-parameter context. *)
Local Lemma uniform_recursive_head_lifts uniform nonuniform older suffix args npars :
  let Γ := uniform ,,, nonuniform ,,, older in
  let n := context_assumptions uniform in
  wf_local Σ Γ -> wf_local Σ (uniform ,,, suffix) ->
  ctx_inst (typing Σ) Γ args (List.rev (uniform ,,, suffix)) ->
  n <= uniform_prefix
    (repeat None #|older| ++ parameter_references (List.rev (nonuniform ++ uniform)) 0 [])
    0 npars args ->
  forallb (trivial_parameter_lifts Σ) (firstn n args) = true.
Proof.
  intros Γ n local telescope source bound.
  pose proof bound as matched.
  rw parameter_references_partition in matched.
  change (n <= uniform_prefix
    (repeat None #|older| ++ parameter_references (List.rev nonuniform)
      (context_assumptions uniform) [] ++ repeat None 0 ++
      parameter_references (List.rev uniform) 0 []) 0 npars args) in matched.
  pose proof (uniform_prefix_split_inserted uniform nonuniform args npars
    #|older| 0 matched) as agreement.
  cbn [Nat.add] in agreement.
  assert (ambient : [] ,,, uniform ,,, (nonuniform ,,, older) = Γ).
  { unfold Γ, app_context. now rw app_nil_r app_assoc. }
  eapply (uniform_recursive_prefix_lifts [] uniform suffix (nonuniform ,,, older) args).
  - now rw ambient.
  - exact telescope.
  - now rw ambient.
  - apply uniform_skeleton_agreement.
    rw -context_arguments_extended.
    unfold app_context. rw length_app. exact agreement.
Qed.

(** Reduce the field traversal to its direct recursive head. The callback
    sees the original parameters and all binders introduced along the field. *)
Local Lemma uniform_field_lifts_of_heads params kn ninds npars u count refs
    (heads : forall older ind args T,
      typing Σ (params ,,, older) (tInd ind u args) T ->
      eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds) ->
      count <= uniform_prefix (repeat None #|older| ++ refs) 0 npars args ->
      forallb (trivial_parameter_lifts Σ) (firstn count args) = true) :
  forall ty older T,
    typing Σ (params ,,, older) ty T ->
    count <= uniform_field kn ninds npars (repeat None #|older| ++ refs) ty ->
    check_uniform_field_lifts Σ kn ninds u count ty = true.
Proof.
  intros ty older T. induction ty using term_forall_list_ind in older, T |- *;
    intros typed bound; cbn [check_uniform_field_lifts]; try reflexivity.
  - eapply IHty2 with (older := vass n sA ty1 :: older).
    + exact (inversion_tProd typed).2.
    + exact bound.
  - destruct (inversion_tLetIn typed) as [r [_ [_ body]]].
    eapply IHty3 with (older := vdef n sB ty1 ty2 :: older).
    + exact body.
    + exact bound.
  - match type of typed with
    | typing _ _ (tInd ?ind ?instance ?args) ?result =>
      destruct (eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? ninds)) eqn:recursive;
        cbn; [|reflexivity];
      destruct (eqb instance u) eqn:equal_instance; cbn; [|reflexivity];
      apply eqb_eq in equal_instance; subst;
      apply (heads older ind args result typed recursive);
      cbn [uniform_field] in bound; now rw recursive in bound
    end.
  - eapply IHty; [exact (inversion_tUp typed).1|exact bound].
  - destruct (inversion_tUpA typed) as [na [sa [sb [a [b [s [st [su [_ [family _]]]]]]]]]].
    eapply IHty2; [exact family|exact bound].
Qed.

(** Typed fields of the stored block satisfy the extra universe check.
    Parameters are split once, and the block's own instance fixes their
    stored telescope. No constructor is regenerated for this argument. *)
Local Lemma typed_recursive_field_lifts kn mib uniform nonuniform u
    (own : declared_minductive Σ kn mib)
    (fixed : subst_instance u mib.(ind_params) = mib.(ind_params))
    (partition : mib.(ind_params) = nonuniform ++ uniform) :
  forall ty older T,
    typing Σ (mib.(ind_params) ,,, older) ty T ->
    context_assumptions uniform <= uniform_field kn #|mib.(ind_bodies)| mib.(ind_npars)
      (repeat None #|older| ++ parameter_references (List.rev mib.(ind_params)) 0 []) ty ->
    check_uniform_field_lifts Σ kn #|mib.(ind_bodies)| u (context_assumptions uniform) ty = true.
Proof.
  intros ty older T typed bound.
  eapply (uniform_field_lifts_of_heads mib.(ind_params) kn #|mib.(ind_bodies)|
    mib.(ind_npars) u (context_assumptions uniform)
    (parameter_references (List.rev mib.(ind_params)) 0 []));
    [|exact typed|exact bound].
  intros prefix ind args result head recursive checked.
  pose proof (andb_prop _ _ recursive) as [same_name selected].
  apply eqb_eq in same_name.
  destruct (inversion_tInd head) as [md [component [local [declared [instance source]]]]].
  assert (same_block : md = mib).
  { pose proof (declared_minductive_to_gen (wfΣ := wfΣ) (proj1 declared)) as found.
    pose proof (declared_minductive_to_gen (wfΣ := wfΣ) own) as lookup.
    change (lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl md)) in found.
    rw -same_name lookup in found. now injection found. }
  subst md.
  assert (empty : wf_local Σ []) by constructor.
  pose proof (conv_boundary_ind_telescope (wfΣ := wfΣ) empty declared instance).1 as telescope.
  rw app_context_nil_l in telescope.
  unfold ind_telescope in source, telescope.
  rw subst_instance_app_ctx fixed partition in source, telescope.
  eapply (uniform_recursive_head_lifts uniform nonuniform prefix
    (nonuniform ,,, subst_instance u component.(ind_indices)) args mib.(ind_npars)).
  - change (wf_local Σ (mib.(ind_params) ,,, prefix)) in local.
    rw partition in local. exact local.
  - unfold app_context in *. now rw -app_assoc.
  - unfold app_context in *. now rw -app_assoc.
  - rw -partition. exact checked.
Qed.

End UniformTypedSpine.

(** Constructor assumptions are typed after the older fields in their telescope. *)
Local Lemma typed_constructor_assumption
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    (Σ : global_env_ext) Γ recent field older sorts :
  sorts_local_ctx (lift_typing typing) Σ Γ (recent ++ field :: older) sorts ->
  field.(decl_body) = None ->
  typing Σ (Γ ,,, older) field.(decl_type) (tSort field.(decl_sort)).
Proof.
  induction recent as [|[na [value|] ty s] recent ih] in sorts |- *.
  - destruct field as [na [value|] ty sd]; [discriminate|].
    destruct sorts; [contradiction|].
    cbn. intros [_ [[_ [su [typed [agree]]]] _]] _.
    cbn in agree. destruct agree as [<- _]. exact typed.
  - cbn. intros [rest _]. now apply (ih sorts).
  - destruct sorts; [contradiction|].
    cbn. intros [rest _]. now apply (ih sorts).
Qed.

(** Lift the check for one typed field to the constructor contexts of a block. *)
Local Lemma check_typed_block_uniform_lifts
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    (Σ : global_env_ext) kn mib :
  Alli (on_ind_body (lift_typing typing) Σ kn mib) 0 mib.(ind_bodies) ->
  (forall older ty s,
    typing (arities_env Σ kn mib) (mib.(ind_params) ,,, older) ty (tSort s) ->
    count_uniform_parameters kn mib <=
      uniform_field kn #|mib.(ind_bodies)| mib.(ind_npars)
        (repeat None #|older| ++ parameter_references (List.rev mib.(ind_params)) 0 []) ty ->
    check_uniform_field_lifts Σ kn #|mib.(ind_bodies)|
      (abstract_ind_instance mib) (count_uniform_parameters kn mib) ty = true) ->
  check_uniform_parameter_lifts Σ kn mib = true.
Proof.
  intros typed_bodies check_field.
  unfold check_uniform_parameter_lifts. cbn zeta.
  apply forallb_forall. intros body member_body.
  apply forallb_forall. intros ctor member_ctor.
  apply forallb_forall. intros field member_field.
  destruct field.(decl_body) eqn:assumption_field; [reflexivity|].
  destruct (In_nth_error _ _ member_body) as [i selected_body].
  destruct (In_nth_error _ _ member_ctor) as [j selected_ctor].
  pose proof (Alli_nth_error _ _ _ _ _ _ typed_bodies selected_body) as on_body.
  destruct (All2_nth_error_Some j ctor (onConstructors on_body) selected_ctor)
    as [sorts [_ checked]].
  destruct (in_split _ _ member_field) as [recent [older fields]].
  apply (check_field older _ field.(decl_sort)).
  - pose proof (on_cargs checked) as typed_fields.
    rw fields in typed_fields.
    exact (typed_constructor_assumption _ _ recent field older _ typed_fields assumption_field).
  - pose proof (count_uniform_parameters_constructor kn mib body ctor member_body member_ctor) as bound.
    rw fields rev_app_distr in bound. cbn [rev] in bound.
    rw -List.app_assoc in bound. cbn [app] in bound.
    pose proof (uniform_fields_selected_bound kn #|mib.(ind_bodies)| mib.(ind_npars)
      (parameter_references (List.rev mib.(ind_params)) 0 []) (List.rev older)
      field (List.rev recent) (count_uniform_parameters kn mib) assumption_field bound) as selected.
    now rw List.length_rev in selected.
Qed.

(** Typing the fields under the temporary arities identifies abstract
    universe substitution on the parameter telescope. *)
Local Lemma template_uniform_params_abstract
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) kn mib older ty s :
  wf (arities_env Σ kn mib) ->
  mib.(ind_universes) = Σ.2 ->
  typing (arities_env Σ kn mib) (mib.(ind_params) ,,, older) ty (tSort s) ->
  mib.(ind_params)@[abstract_ind_instance mib] = mib.(ind_params).
Proof.
  intros wf_arities universes typed.
  assert (instance_same :
    declaration_instance (arities_env Σ kn mib) = abstract_ind_instance mib).
  { unfold declaration_instance, abstract_ind_instance, arities_env. cbn.
    now rw universes. }
  assert (lookup : lookup_env (arities_env Σ kn mib) kn = Some (InductiveDecl (arities_decl mib))).
  { cbn. now rw eqb_refl. }
  rw -instance_same. apply abstract_typed_context_identity.
  - split; [exact wf_arities|].
    pose proof (weaken_lookup_on_global_env' (arities_env Σ kn mib).1 kn
      _ wf_arities lookup) as declared_universes.
    cbn in declared_universes. cbn. now rw -universes.
  - exact (All_local_env_app_inv (typing_wf_local typed)).1.
Qed.

(** Temporary arities extend declarations only. The lift test compares
    sorts in the same universe constraints as the original positivity check. *)
Local Lemma check_uniform_field_lifts_arities_env Σ kn mib ninds u count ty :
  check_uniform_field_lifts (arities_env Σ kn mib) kn ninds u count ty =
  check_uniform_field_lifts Σ kn ninds u count ty.
Proof.
  assert (arity : forall T s',
    trivial_arity_lift (arities_env Σ kn mib) T s' = trivial_arity_lift Σ T s').
  { intro T. induction T using term_forall_list_ind; intros target_sort; cbn [trivial_arity_lift];
      try reflexivity. now rw IHT2. }
  assert (argument : forall arg,
    trivial_parameter_lifts (arities_env Σ kn mib) arg = trivial_parameter_lifts Σ arg).
  { intro arg. induction arg using term_forall_list_ind; cbn [trivial_parameter_lifts];
      try reflexivity.
    - now rw IHarg.
    - now rw IHarg2 arity. }
  induction ty using term_forall_list_ind; cbn [check_uniform_field_lifts]; auto.
  destruct (_ && _ && _); [|reflexivity].
  induction (firstn count args) as [|a rest ih]; cbn; auto. now rw argument ih.
Qed.

(** Split the original parameter telescope once for the recursive field check. *)
Local Lemma typed_recursive_field_uniform_lifts
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) kn mib older ty s :
  mib.(ind_universes) = Σ.2 ->
  wf (arities_env Σ kn mib) ->
  DeepTypeCtorInjStatement (arities_env Σ kn mib) ->
  TypingCertificates.DeepNormalizationIn (arities_env Σ kn mib) ->
  typing (arities_env Σ kn mib) (mib.(ind_params) ,,, older) ty (tSort s) ->
  count_uniform_parameters kn mib <=
    uniform_field kn #|mib.(ind_bodies)| mib.(ind_npars)
      (repeat None #|older| ++ parameter_references (List.rev mib.(ind_params)) 0 []) ty ->
  check_uniform_field_lifts Σ kn #|mib.(ind_bodies)| (abstract_ind_instance mib)
    (count_uniform_parameters kn mib) ty = true.
Proof.
  intros universes wf_arities injective normalize typed bound.
  assert (own : declared_minductive (arities_env Σ kn mib) kn (arities_decl mib)).
  { left. reflexivity. }
  pose proof (onNpars (on_declared_minductive wf_arities own)) as npars.
  change (context_assumptions mib.(ind_params) = mib.(ind_npars)) in npars.
  pose proof (template_uniform_params_abstract Σ kn mib older ty s wf_arities universes typed)
    as fixed.
  destruct (PCUICSyntacticPositivityUniformParameters.get_params_sep
    (count_uniform_parameters kn mib) mib (abstract_ind_instance mib))
    as [uniform nonuniform] eqn:split.
  pose proof (get_params_sep_partition _ _ _ _ _ split) as partition.
  rw fixed in partition.
  pose proof (get_params_sep_counts _ _ _ _ _ npars (count_uniform_parameters_bound kn mib) split)
    as [count _].
  pose proof (typed_recursive_field_lifts wf_arities normalize injective kn (arities_decl mib)
    uniform nonuniform (abstract_ind_instance mib) own fixed partition ty older (tSort s) typed)
    as lifts.
  cbn [arities_decl ind_bodies ind_npars ind_params] in lifts.
  rw !length_map count in lifts.
  rw -(check_uniform_field_lifts_arities_env Σ kn mib).
  exact (lifts bound).
Qed.

(** A checked Template block and its typed PCUIC declaration give the same
    positivity verdict. The annotations discarded by translation are validated
    using the typing derivations in the arity environment. *)
Theorem template_syntactic_positivity_coincides
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) kn mib raw
    (erased : trans_minductive_body kn mib = Some raw)
    (typed_bodies : Alli (on_ind_body (lift_typing typing) Σ kn mib) 0 mib.(ind_bodies)) :
  let checking_Σ := arities_env Σ kn mib in
  mib.(ind_universes) = Σ.2 ->
  wf checking_Σ ->
  DeepTypeCtorInjStatement checking_Σ ->
  DeclarativeNeutralInjectivity checking_Σ ->
  TypingCertificates.DeepNormalizationIn checking_Σ ->
  reflectT (positive_inductive Σ kn mib) (check_syntactic_positivity kn raw).
Proof.
  cbn zeta. intros universes wf_arities injectivity heads normalization.
  rw (template_syntactic_positivity_shape Σ kn mib raw erased typed_bodies
    wf_arities injectivity heads normalization).
  change (reflectT (Box (PCUICSyntacticPositivity.check_syntactic_positivity Σ kn mib = true))
    (PCUICSyntacticPositivity.check_syntactic_positivity_shape kn mib)).
  unfold PCUICSyntacticPositivity.check_syntactic_positivity.
  destruct (PCUICSyntacticPositivity.check_syntactic_positivity_shape kn mib) eqn:shape.
  - constructor. apply box. cbn.
    apply (check_typed_block_uniform_lifts Σ kn mib typed_bodies).
    intros older ty s typed bound.
    exact (typed_recursive_field_uniform_lifts Σ kn mib older ty s
      universes wf_arities injectivity normalization typed bound).
  - constructor. intros [impossible]. discriminate.
Qed.

(** * SafeChecker soundness and completeness *)
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** The kernel asks for positivity after typing and assembling the block.
    Syntactic positivity needs only this completed Template declaration. *)
Definition template_syntactic_positivity_check : template_positivity_check :=
  fun _ _ kn mib => p_ret (TemplateSyntacticPositivity.check_syntactic_positivity kn mib).


(** Both directions use the same verdict. Only the arity environment
    needs the conversion and normalization assumptions of the checker. *)
Local Lemma syntactic_positivity_checked_block
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) kn mib checked :
  mib.(ind_universes) = Σ.2 ->
  wf (arities_env Σ kn mib) ->
  direct_kernel_assumptions ->
  Alli (on_ind_body (lift_typing typing) Σ kn mib) 0 mib.(ind_bodies) ->
  trans_minductive_body kn mib = Some checked ->
  ∥ reflectT (positive_inductive Σ kn mib)
      (TemplateSyntacticPositivity.check_syntactic_positivity kn checked) ∥.
Proof.
  intros universes wf_arities kernel bodies erased.
  destruct (kernel_injectivity kernel _ wf_arities) as [injectivity].
  destruct (kernel_comparison kernel _ wf_arities) as [comparison].
  destruct (kernel_normalization kernel _ wf_arities) as [normalization].
  apply sq.
  exact (template_syntactic_positivity_coincides Σ kn mib checked erased bodies
    universes wf_arities injectivity (comparison_neutral_injectivity comparison) normalization).
Qed.

(** An accepting Template verdict yields the PCUIC positivity certificate under the checker
    assumptions. *)
Lemma template_syntactic_positivity_sound
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
  template_positivity_sound template_syntactic_positivity_check.
Proof.
  intros Σ kn mib declarations checked _ _ kernel _ universes wf_arities bodies
    _ erased execution.
  destruct execution as [defined execution].
  pose proof (execution defined) as verdict.
  cbn in verdict.
  symmetry in verdict.
  destruct (syntactic_positivity_checked_block Σ kn mib checked
    universes wf_arities kernel bodies erased) as [agreement].
  apply sq. destruct agreement as [positive|negative]; [exact positive|discriminate].
Qed.

(** The completeness theorem uses the positivity certificate stored on a
    completed PCUIC declaration. Pending arity signatures are handled separately. *)
Definition syntactic_positivity_condition {cf : checker_flags} : template_positivity_condition :=
  fun Σ _ kn mib => positive_inductive Σ kn mib.

(** The stored PCUIC positivity certificate forces any returned Template verdict to accept. *)
Lemma template_syntactic_positivity_complete
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
  template_positivity_complete template_syntactic_positivity_check syntactic_positivity_condition.
Proof.
  intros Σ kn mib declarations checked result _ _ kernel _ universes wf_arities bodies
    _ erased positive execution.
  destruct execution as [defined execution].
  pose proof (execution defined) as verdict.
  cbn in verdict.
  symmetry in verdict.
  destruct (syntactic_positivity_checked_block Σ kn mib checked
    universes wf_arities kernel bodies erased) as [agreement].
  destruct agreement as [accepted|negative]; [exact verdict|contradiction].
Qed.
