(** * Completeness of the untyped checker on global heads

    The left operand is a saturated inductive type or constructor node.
    [Untyped.neutral_step] compares the two heads by name and universe
    instance and the arguments as values ([Untyped.all_conv]); the argument
    certificates come from the [nj_args] certificate of the node, and the
    completeness direction gets the pairwise conversions from the
    injectivity of inductive types ([property1_ind_left]) or from the equal
    argument forms of two convertible constructor nodes
    ([deep_args_sound_pairwise]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICWfUniverses PCUICGuardSpecification
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst
  PCUICContextSubst PCUICGlobalEnv PCUICSigmaCalculus PCUICRenameDef PCUICEquality PCUICIrrelevantFields
  PCUICAlphaCase.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars PCUICLiftSubst PCUICCases.
From MetaRocq.PCUIC Require Import PCUICAstUtils.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalRenaming
  PCUICNormalCertificateRename PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComparisonSteps
  PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalReductionComplete PCUICWeakeningConv PCUICRenameConv.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp PCUICSubstCongr PCUICWeakeningTyp
  PCUICRenameTyp PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality TemplateConversion TemplateConversionPartial
  TemplateConversionFoundations TemplateConversionSimulations TemplateConversionAgreements
  TemplateCaseContextTransport
  PCUICConversionCongruence PartialFixpoint PartialFixpointGraph TemplateElaborationCompleteness.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedConversionStepSoundness UntypedCaseSoundness UntypedCaseAssembly UntypedRecordSoundness
  UntypedLocalSoundness UntypedNeutralSoundness UntypedCompleteness UntypedCompletenessSteps
  UntypedHeadCompleteness UntypedRecordCompleteness UntypedNeutralCompleteness UntypedFixCompleteness
  UntypedCaseCompleteness.

From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".

Module C := TypingCertificates.

Section Global.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation body := (Untyped.step declarations universes).
Local Abbreviation exec := (orec_returns body).

(** ** Typing shapes of the saturated nodes *)

Lemma ind_sorted {Γ ind ui args T} : typing Σ Γ (tInd ind ui args) T -> ∑ s, typing Σ Γ (tInd ind ui args) (tSort s).
Proof. intro h. depind h; [eexists; econstructor; eassumption|eauto]. Qed.

Lemma construct_at_ind {Γ i k u args T} :
  typing Σ Γ (tConstruct i k u args) T -> ∑ v params, typing Σ Γ (tConstruct i k u args) (tInd i v params).
Proof. intro h. depind h; [do 2 eexists; eapply type_Construct; eassumption|eauto]. Qed.

Lemma ind_not_product Γ t i u args na sA sB A B :
  typing Σ Γ t (tInd i u args) -> typing Σ Γ t (tProd na sA sB A B) -> False.
Proof.
  intros hI hP.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hI) as [r hI'].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hP) as [r' hP'].
  destruct (property1_ind_left hInj _ Conv _ _ _ _ _ _ _ (C.dn_whnf_ind _ _ _ _ _) (C.dn_whnf_prod _ _ _ _ _ _ _) hI' hP'
    (ComputationalSoundness.typing_types_comparison wfΣ hI hP hI')) as (? & ? & ? & ? & shape & _).
  discriminate shape.
Qed.

(** ** Template shapes of the translated nodes *)

Lemma trans_ind_shape ind ui args : trans (tInd ind ui args) = T.mkApps (T.tInd ind ui) (map trans args).
Proof. reflexivity. Qed.

Lemma trans_construct_shape i k u args : trans (tConstruct i k u args) = T.mkApps (T.tConstruct i k u) (map trans args).
Proof. reflexivity. Qed.

Lemma template_mkApps_ind_inv ind ui args : forall f ys, T.mkApps (T.tInd ind ui) (map trans args) = T.tApp f ys ->
  (f = T.tInd ind ui) /\ (ys = map trans args) /\ (args <> []).
Proof. destruct args; cbn; intros f ys e; [discriminate e|injection e as <- <-; repeat split; discriminate]. Qed.

Lemma template_mkApps_construct_inv i k u args : forall f ys,
  T.mkApps (T.tConstruct i k u) (map trans args) = T.tApp f ys ->
  (f = T.tConstruct i k u) /\ (ys = map trans args) /\ (args <> []).
Proof. destruct args; cbn; intros f ys e; [discriminate e|injection e as <- <-; repeat split; discriminate]. Qed.

Lemma normal_form_eqb_construct_inv i k u a m :
  normal_form_eqb Σ (nfConstruct i k u a) m = true ->
  ∑ u' a', (m = nfConstruct i k u' a') × (normal_form_eqb Σ u u' = true) × (normal_form_eqb Σ a a' = true).
Proof.
  destruct m; cbn; try discriminate. intro e.
  repeat match type of e with (?x && ?y)%bool = true => apply andb_true_iff in e as [e ?]; try rename e into e' end.
  all: repeat match goal with h : (_ && _)%bool = true |- _ => apply andb_true_iff in h as [? ?] end.
  match goal with h : eqb i _ = true |- _ => apply ReflectEq.eqb_eq in h; subst end.
  match goal with h : eqb k _ = true |- _ => apply ReflectEq.eqb_eq in h; subst end.
  eexists _, _. split; [reflexivity|split; assumption].
Qed.

(** ** Inductive nodes *)

Lemma ind_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc Σ declarations child)
  Γ ind ui args Y TX TY mdecl idecl :
  declared_inductive Σ ind mdecl idecl ->
  typing Σ Γ (tInd ind ui args) TX -> typing Σ Γ Y TY -> C.whnf Σ Γ Y ->
  All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_size m < bound) args ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tInd ind ui args)) (trans Y)) (Some answer) /\
    ((∑ ui' args', (Y = tInd ind ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
       cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) Γ args args'
         (List.rev (ind_telescope mdecl idecl ui))) -> answer = true).
Proof.
  intros declared typedX typedY normalY certs.
  pose proof (plainY := whnf_trans_plain _ _ normalY).
  destruct (inversion_tInd (wfΣ := wfΣ) typedX) as [mdecl' [idecl' [wfΓ [declared' [consistent walkL]]]]].
  destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
  (* The completeness premise forces the shape of the translated right operand. *)
  assert (shapeY : (∑ ui' args', (Y = tInd ind ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
      cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) Γ args args' (List.rev (ind_telescope mdecl idecl ui))) ->
    ∑ ui' args', (Y = tInd ind ui' args') × (trans Y = T.mkApps (T.tInd ind ui') (map trans args')) × (#|args| = #|args'|) ×
      cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
      All2 (fun x y => ∑ A, cumulSpec0 typing Σ (Γ ,,, []) Conv (lift0 #|@nil context_decl| x) (lift0 #|@nil context_decl| y) A)
        args args').
  { intros (ui' & args' & -> & inst & walk). exists ui', args'. split; [reflexivity|]. split; [reflexivity|].
    pose proof (pairs := cumul_ctx_inst_pairs _ _ _ _ _ walk).
    split; [exact (All2_length pairs)|split; [exact inst|]].
    eapply All2_impl; [exact pairs|]. intros x y [A c]. exists A. cbn [List.length]. rewrite !lift0_id. exact c. }
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  rewrite trans_ind_shape.
  destruct args as [|a args]; cbn [map T.mkApps].
  - (* A bare inductive. *)
    destruct (trans Y) eqn:eY; cbv beta iota.
    all: try (cbn in plainY; discriminate plainY).
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeY premise) as (ui' & args' & _ & e & len & _); exfalso;
      destruct args'; [cbn in e; congruence|cbn in len; discriminate len]).
    match type of eY with _ = T.tInd ?a ?b => rename a into ind'; rename b into ui' end.
    destruct (eqb_spec ind ind') as [<-|neq]; cbv beta iota.
    + destruct (universes.(template_instance_compare) ui ui') as [[|]|] eqn:inst.
      * exists true. split; [unfold Untyped.pure; apply returns_ret|reflexivity].
      * exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & cmp & _). exfalso.
        destruct args'; [|cbn in len; discriminate len]. cbn in e.
        assert (e' : ui' = ui2) by congruence. subst ui2.
        rewrite (instance_complete _ _ cmp) in inst. discriminate inst.
      * rewrite template_constraint_instance_eqb in inst. discriminate inst.
    + exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & _). exfalso.
      destruct args'; [|cbn in len; discriminate len]. cbn in e. apply neq. congruence.
  - (* An applied inductive. *)
    destruct (trans Y) eqn:eY; cbv beta iota.
    all: try (cbn in plainY; discriminate plainY).
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeY premise) as (ui' & args' & _ & e & len & _); exfalso;
      destruct args'; [cbn in len; discriminate len|cbn in e; congruence]).
    match type of eY with _ = T.tApp ?h ?l => rename h into g; rename l into ys end.
    assert (shapeG : (∑ ui' args', (Y = tInd ind ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
        cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) Γ (a :: args) args' (List.rev (ind_telescope mdecl idecl ui))) ->
      ∑ ui' args', (Y = tInd ind ui' args') × (g = T.tInd ind ui') × (ys = map trans args') × (#|a :: args| = #|args'|) ×
        cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
        All2 (fun x y => ∑ A, cumulSpec0 typing Σ (Γ ,,, []) Conv (lift0 #|@nil context_decl| x) (lift0 #|@nil context_decl| y) A)
          (a :: args) args').
    { intro premise. destruct (shapeY premise) as (ui' & args' & eYind & e & len & cmp & pairs).
      assert (eY' : T.mkApps (T.tInd ind ui') (map trans args') = T.tApp g ys) by congruence.
      destruct (template_mkApps_ind_inv _ _ _ _ _ eY') as [-> [-> _]].
      exists ui', args'. repeat split; assumption. }
    destruct (Nat.eqb_spec #|trans a :: map trans args| #|ys|) as [len|len]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui' & args' & _ & _ & -> & len' & _).
        cbn in len, len'. rewrite !length_map in len. exact (False_ind _ (len len')). }
    destruct g; cbn [Untyped.global_heads]; cbv beta iota.
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeG premise) as (ui' & args' & _ & e & _); discriminate e).
    match goal with |- context [eqb ind ?b] => rename b into ind' end.
    match goal with |- context [template_instance_compare _ ui ?b] => rename b into ui' end.
    destruct (eqb_spec ind ind') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _). injection e as e _. exact (False_ind _ (neq (eq_sym e))). }
    destruct (universes.(template_instance_compare) ui ui') as [[|]|] eqn:inst; cbv beta iota.
    3:{ rewrite template_constraint_instance_eqb in inst. discriminate inst. }
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _ & _ & cmp & _). injection e as <-.
        rewrite (instance_complete _ _ cmp) in inst. discriminate inst. }
    (* Same inductive and instance: the arguments are compared as values. *)
    apply template_constraint_instance_accepts in inst.
    destruct (template_trans_inductive_inv wfΣ hInj typedY ltac:(rewrite eY; reflexivity)) as [args' [-> eargs]].
    destruct (inversion_tInd (wfΣ := wfΣ) typedY) as [mdecl2 [idecl2 [_ [declared2 [consistent' walkR]]]]].
    destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared2)
      (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
    pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
    pose proof (walkR' := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
      (cmp_instance_sym _ _ inst) wfΓ (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) walkR).
    destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent) as [hw _].
    assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope mdecl idecl ui))))
      by (rewrite List.rev_involutive; exact hw).
    destruct (telescope_walk wfΣ hInj hNorm hComparison bound ih Γ [] wfΓ (List.rev (ind_telescope mdecl idecl ui))
      [] [] [] (a :: args) args' hw' (conv_subslet2_nil Γ)
      ltac:(rewrite subst_telescope_empty; exact walkL) ltac:(rewrite subst_telescope_empty; exact walkR') certs)
      as [answer [walk correct]].
    exists answer. rewrite <- eargs. split; [exact walk|].
    intro premise. destruct (shapeG premise) as (ui2 & args2 & e & _ & _ & _ & _ & pairs).
    injection e as _ <-. exact (correct pairs).
Qed.

(** ** Constructor nodes *)

Lemma construct_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc Σ declarations child)
  Γ i k ui args Y TX TY :
  typing Σ Γ (tConstruct i k ui args) TX -> typing Σ Γ Y TY -> C.whnf Σ Γ Y ->
  All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_size m < bound) args ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tConstruct i k ui args)) (trans Y)) (Some answer) /\
    ((∑ ui' args', (Y = tConstruct i k ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
       All2 (fun x y => ∑ A, cumulSpec0 typing Σ Γ Conv x y A) args args') -> answer = true).
Proof.
  intros typedX typedY normalY certs.
  pose proof (plainY := whnf_trans_plain _ _ normalY).
  destruct (inversion_tConstruct (wfΣ := wfΣ) typedX) as [mdecl [idecl [cdecl [wfΓ [declared [consistent walkL]]]]]].
  assert (shapeY : (∑ ui' args', (Y = tConstruct i k ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
      All2 (fun x y => ∑ A, cumulSpec0 typing Σ Γ Conv x y A) args args') ->
    ∑ ui' args', (Y = tConstruct i k ui' args') × (trans Y = T.mkApps (T.tConstruct i k ui') (map trans args')) ×
      (#|args| = #|args'|) × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
      All2 (fun x y => ∑ A, cumulSpec0 typing Σ (Γ ,,, []) Conv (lift0 #|@nil context_decl| x) (lift0 #|@nil context_decl| y) A)
        args args').
  { intros (ui' & args' & -> & inst & pairs). exists ui', args'. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (All2_length pairs)|split; [exact inst|]].
    eapply All2_impl; [exact pairs|]. intros x y [A c]. exists A. cbn [List.length]. rewrite !lift0_id. exact c. }
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  rewrite trans_construct_shape.
  destruct args as [|a args]; cbn [map T.mkApps].
  - (* A bare constructor. *)
    destruct (trans Y) eqn:eY; cbv beta iota.
    all: try (cbn in plainY; discriminate plainY).
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeY premise) as (ui' & args' & _ & e & len & _); exfalso;
      destruct args'; [cbn in e; congruence|cbn in len; discriminate len]).
    match type of eY with _ = T.tConstruct ?a ?b ?c => rename a into ind'; rename b into k'; rename c into ui' end.
    destruct (eqb_spec i ind') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & _). exfalso.
        destruct args'; [|cbn in len; discriminate len]. cbn in e. apply neq. congruence. }
    destruct (Nat.eqb_spec k k') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & _). exfalso.
        destruct args'; [|cbn in len; discriminate len]. cbn in e. apply neq. congruence. }
    destruct (universes.(template_instance_compare) ui ui') as [[|]|] eqn:inst.
    + exists true. split; [unfold Untyped.pure; apply returns_ret|reflexivity].
    + exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & cmp & _). exfalso.
      destruct args'; [|cbn in len; discriminate len]. cbn in e.
      assert (e' : ui' = ui2) by congruence. subst ui2.
      rewrite (instance_complete _ _ cmp) in inst. discriminate inst.
    + rewrite template_constraint_instance_eqb in inst. discriminate inst.
  - (* An applied constructor. *)
    destruct (trans Y) eqn:eY; cbv beta iota.
    all: try (cbn in plainY; discriminate plainY).
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeY premise) as (ui' & args' & _ & e & len & _); exfalso;
      destruct args'; [cbn in len; discriminate len|cbn in e; congruence]).
    match type of eY with _ = T.tApp ?h ?l => rename h into g; rename l into ys end.
    assert (shapeG : (∑ ui' args', (Y = tConstruct i k ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
        All2 (fun x y => ∑ A, cumulSpec0 typing Σ Γ Conv x y A) (a :: args) args') ->
      ∑ ui' args', (Y = tConstruct i k ui' args') × (g = T.tConstruct i k ui') × (ys = map trans args') ×
        (#|a :: args| = #|args'|) × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
        All2 (fun x y => ∑ A, cumulSpec0 typing Σ (Γ ,,, []) Conv (lift0 #|@nil context_decl| x) (lift0 #|@nil context_decl| y) A)
          (a :: args) args').
    { intro premise. destruct (shapeY premise) as (ui' & args' & eYc & e & len & cmp & pairs).
      assert (eY' : T.mkApps (T.tConstruct i k ui') (map trans args') = T.tApp g ys) by congruence.
      destruct (template_mkApps_construct_inv _ _ _ _ _ _ eY') as [-> [-> _]].
      exists ui', args'. repeat split; assumption. }
    destruct (Nat.eqb_spec #|trans a :: map trans args| #|ys|) as [len|len]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui' & args' & _ & _ & -> & len' & _).
        cbn in len, len'. rewrite !length_map in len. exact (False_ind _ (len len')). }
    destruct g; cbn [Untyped.global_heads]; cbv beta iota.
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeG premise) as (ui' & args' & _ & e & _); discriminate e).
    match goal with |- context [eqb i ?b] => rename b into ind' end.
    match goal with |- context [Nat.eqb k ?b] => rename b into k' end.
    match goal with |- context [template_instance_compare _ ui ?b] => rename b into ui' end.
    destruct (eqb_spec i ind') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _). exfalso. apply neq. congruence. }
    destruct (Nat.eqb_spec k k') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _). exfalso. apply neq. congruence. }
    destruct (universes.(template_instance_compare) ui ui') as [[|]|] eqn:inst; cbv beta iota.
    3:{ rewrite template_constraint_instance_eqb in inst. discriminate inst. }
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _ & _ & cmp & _).
        assert (e' : ui' = ui2) by congruence. subst ui2.
        rewrite (instance_complete _ _ cmp) in inst. discriminate inst. }
    apply template_constraint_instance_accepts in inst.
    destruct (template_trans_constructor_inv wfΣ hInj typedY ltac:(rewrite eY; reflexivity)) as [args' [-> eargs]].
    destruct (inversion_tConstruct (wfΣ := wfΣ) typedY) as [mdecl2 [idecl2 [cdecl2 [_ [declared2 [consistent' walkR]]]]]].
    destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) declared2)
      (declared_constructor_to_gen (wfΣ := wfΣ) declared)) as [<- [<- ->]].
    pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 (proj1 declared))).
    unfold cstr_telescope in walkR. rewrite <- subst_instance_app_ctx in walkR.
    pose proof (walkR' := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
      (cmp_instance_sym _ _ inst) wfΓ (conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) declared) walkR).
    rewrite subst_instance_app_ctx in walkR'.
    pose proof (hw := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared consistent).
    assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (cstr_telescope i mdecl cdecl ui))))
      by (rewrite List.rev_involutive; exact hw).
    destruct (telescope_walk wfΣ hInj hNorm hComparison bound ih Γ [] wfΓ (List.rev (cstr_telescope i mdecl cdecl ui))
      [] [] [] (a :: args) args' hw' (conv_subslet2_nil Γ)
      ltac:(rewrite subst_telescope_empty; exact walkL) ltac:(rewrite subst_telescope_empty; exact walkR') certs)
      as [answer [walk correct]].
    exists answer. rewrite <- eargs. split; [exact walk|].
    intro premise. destruct (shapeG premise) as (ui2 & args2 & e & _ & _ & _ & _ & pairs).
    injection e as _ <-. exact (correct pairs).
Qed.

End Global.
