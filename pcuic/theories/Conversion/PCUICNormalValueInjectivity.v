(* Distributed under the terms of the MIT license. *)
(** Information about canonical values obtained from declarative conversion.
    Result-type agreement determines the inductive and universe instance of
    a constructor and compares its parameters and result indices. It does
    not determine the constructor tag or its fields. Coinductive and
    non-record scrutinees retain their elimination restrictions through
    arbitrary declarative conversion. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality
  PCUICCumulativitySpec PCUICGlobalEnv PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICConversionChain
  PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICWfUniverses PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComplete PCUICNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ValueInjectivity.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (injective : Property1 Σ).

(** Conversion at any assigned type connects the principal types of the
    endpoints. The conversion derivation is unrestricted, including
    transitivity, symmetry, and changes of type. *)
Lemma converted_types_agree {Γ t u T A B s s'} :
  cumulSpec0 typing Σ Γ Conv t u T ->
  typing Σ Γ t A -> typing Σ Γ u B ->
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  whnf Σ Γ A -> whnf Σ Γ B ->
  deep_type_ctor_agree Σ Γ Conv A B.
Proof.
  intros converted left right sortedLeft sortedRight normalLeft normalRight.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [leftAtT rightAtT].
  pose proof (chain_trans
    (typing_unique wfΣ Γ t A T left leftAtT)
    (typing_unique wfΣ Γ u T B rightAtT right)) as types.
  exact (injective Γ Conv A B s s' s normalLeft normalRight sortedLeft sortedRight
    (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
      wfΣ types sortedLeft)).
Qed.

(** A positive comparison type stays separate from the types at which
    function eta and record eta are admissible, even after changes of type. *)
Lemma positive_type_whnf {Γ A} :
  declarative_positive_type Σ Γ A -> whnf Σ Γ A.
Proof.
  intro positive. destruct positive.
  - apply dn_whnf_sort.
  - apply dn_whnf_ind.
  - now apply dn_whnf_ne.
Qed.

Lemma positive_type_not_product {Γ t A na sa sb X Y} :
  declarative_positive_type Σ Γ A ->
  typing Σ Γ t A -> typing Σ Γ t (tProd na sa sb X Y) -> False.
Proof.
  intros positive atPositive atProduct.
  destruct (annotated_typing_boundary atPositive) as [s sortedPositive].
  destruct (annotated_typing_boundary atProduct) as [r sortedProduct].
  pose proof (converted_types_agree (@cumul_Refl cf typing Σ Γ Conv t A atPositive)
    atProduct atPositive sortedProduct sortedPositive
    (dn_whnf_prod Σ Γ na sa sb X Y) (positive_type_whnf positive)) as agreement.
  destruct (deep_product_agreement_left agreement)
    as [na' [sa' [sb' [X' [Y' [same rest]]]]]].
  destruct positive as [s0|i u args md id declared noeta relevant|
    A0 s0 neutral sorted relevant].
  - discriminate same.
  - discriminate same.
  - rw same in neutral. now eapply deep_whne_not_product.
Qed.

Lemma positive_type_not_eta_record {Γ t A i u args md id} :
  declarative_positive_type Σ Γ A ->
  declared_inductive Σ i md id -> eta_record id = true ->
  typing Σ Γ t A -> typing Σ Γ t (tInd i u args) -> False.
Proof.
  intros positive declared eta atPositive atRecord.
  destruct (annotated_typing_boundary atPositive) as [s sortedPositive].
  destruct (annotated_typing_boundary atRecord) as [r sortedRecord].
  pose proof (converted_types_agree (@cumul_Refl cf typing Σ Γ Conv t A atPositive)
    atRecord atPositive sortedRecord sortedPositive
    (dn_whnf_ind Σ Γ i u args) (positive_type_whnf positive)) as agreement.
  destruct (deep_ind_agreement_left agreement)
    as [v [params [md0 [id0 [same rest]]]]].
  destruct positive as [s0|j v' params' md' id' declared' noeta relevant|
    A0 s0 neutral sorted relevant].
  - discriminate same.
  - injection same as sameInd sameInstance sameArgs. subst j.
    unshelve eapply declared_inductive_to_gen in declared; tea.
    unshelve eapply declared_inductive_to_gen in declared'; tea.
    destruct (declared_inductive_inj declared declared') as [sameMd sameId].
    congruence.
  - rw same in neutral. now eapply deep_whne_not_ind.
Qed.

Lemma positive_type_relevant {Γ A s} :
  declarative_positive_type Σ Γ A -> typing Σ Γ A (tSort s) ->
  is_relevant typing Σ Γ A.
Proof.
  intros positive sorted.
  destruct positive as [s0|i u args md id declared noeta relevant|
    A0 s0 neutral sorted0 relevant].
  - destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal sorted)
      as [T [principal [atPrincipal path]]].
    pose proof (head_type_unique wfΣ principal (head_Sort Σ Γ s0)) as same.
    rw same in atPrincipal.
    exists (Sort.super s0). split; [exact atPrincipal|].
    apply relevance_super.
  - destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal sorted)
      as [T [principal [atPrincipal path]]].
    pose proof (head_type_unique wfΣ principal
      (head_Ind Σ Γ i u args md id declared)) as same.
    rw same in atPrincipal.
    exists (id.(ind_sort)@[u]). exact (atPrincipal, relevant).
  - exists s0. exact (sorted0, relevant).
Qed.

Lemma positive_type_not_irrelevant (normalizes : DeepNormalizationIn Σ)
    {Γ t A B} :
  declarative_positive_type Σ Γ A ->
  typing Σ Γ t A -> typing Σ Γ t B ->
  is_irrelevant typing Σ Γ B -> False.
Proof.
  intros positive atPositive atIrrelevant irrelevant.
  destruct (annotated_typing_boundary atPositive) as [s sorted].
  exact (term_relevance_unique wfΣ normalizes injective atPositive atIrrelevant
    (positive_type_relevant positive sorted) irrelevant).
Qed.

(** A declared primitive projection belongs to an eta record. *)
Lemma declared_projection_eta_record {p md id cd pd} :
  declared_projection Σ p md id cd pd -> eta_record id = true.
Proof.
  intro declared.
  destruct (on_declared_projection declared) as [[_ ctors] [[[_ projections] _] _]].
  pose proof (on_projs_noidx _ _ _ _ _ _ projections) as noIndices.
  pose proof (on_projs_all _ _ _ _ _ _ projections) as allFields.
  destruct id.(ind_indices) eqn:indices; cbn in noIndices; [|discriminate].
  unfold eta_record. rw ctors indices allFields. apply Nat.eqb_refl.
Qed.

Lemma positive_term_not_projection_scrutinee {Γ c A p u pars s T} :
  declarative_positive_type Σ Γ A -> typing Σ Γ c A ->
  typing Σ Γ (tProj p u pars s c) T -> False.
Proof.
  intros positive typed projected.
  destruct (annotated_projection_inversion projected)
    as [md [id [cd [pd [declared [instance [scrutinee rest]]]]]]].
  exact (positive_type_not_eta_record positive
    (declared_constructor_inductive' (declared_projection_constructor' declared))
    (declared_projection_eta_record declared) typed scrutinee).
Qed.

(** This exclusion does not require the family to be relevant: it follows
    from its non-record declaration and uniqueness of the scrutinee's type. *)
Lemma nonrecord_term_not_projection_scrutinee {Γ c i u args md id p v pars s T} :
  declared_inductive Σ i md id -> eta_record id = false ->
  typing Σ Γ c (tInd i u args) -> typing Σ Γ (tProj p v pars s c) T -> False.
Proof.
  intros declared nonrecord typed projected.
  destruct (annotated_projection_inversion projected)
    as [md' [id' [cd' [pd' [declared' [instance [scrutinee rest]]]]]]].
  destruct (annotated_typing_boundary typed) as [r sorted].
  destruct (annotated_typing_boundary scrutinee) as [r' sorted'].
  pose proof (converted_types_agree
    (@cumul_Refl cf typing Σ Γ Conv c (tInd i u args) typed)
    typed scrutinee sorted sorted'
    (dn_whnf_ind Σ Γ i u args) (dn_whnf_ind Σ Γ p.(proj_ind) v pars)) as agreement.
  destruct (deep_ind_agreement_left agreement)
    as [v' [pars' [md0 [id0 [same rest0]]]]].
  injection same as sameInd sameInstance sameArgs.
  pose proof (declared_constructor_inductive' (declared_projection_constructor' declared'))
    as declaredInd'.
  pose proof (declared_projection_eta_record declared') as eta.
  cbn in declaredInd'. rw sameInd in declaredInd'.
  unshelve eapply declared_inductive_to_gen in declared; tea.
  unshelve eapply declared_inductive_to_gen in declaredInd'; tea.
  destruct (declared_inductive_inj declared declaredInd') as [sameMd sameId].
  congruence.
Qed.

Lemma converted_nonrecord_term_not_projection_scrutinee
    {Γ c c' i u args md id p v pars s T U} :
  declared_inductive Σ i md id -> eta_record id = false ->
  typing Σ Γ c (tInd i u args) ->
  cumulSpec0 typing Σ Γ Conv c c' U ->
  typing Σ Γ (tProj p v pars s c') T -> False.
Proof.
  intros declared nonrecord typed converted projected.
  pose proof (conversion_retype wfΣ converted typed) as atInductive.
  exact (nonrecord_term_not_projection_scrutinee declared nonrecord
    (cumul_typing wfΣ _ _ _ _ _ atInductive).2 projected).
Qed.

(** [not_cofinite] rules out a case even when its scrutinee was assigned
    the coinductive type by conversion. *)
Lemma cofinite_term_not_case_scrutinee {Γ c i u args md id ci p brs T} :
  declared_inductive Σ i md id -> md.(ind_finite) = CoFinite ->
  typing Σ Γ c (tInd i u args) -> typing Σ Γ (tCase ci p c brs) T -> False.
Proof.
  intros declared cofinite typed eliminated.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts eliminated)
    as [ps [md' [id' [declared' [predicate [scrutinee [sides branches]]]]]]].
  destruct (annotated_typing_boundary typed) as [r sorted].
  destruct (annotated_typing_boundary scrutinee) as [r' sorted'].
  pose proof (converted_types_agree
    (@cumul_Refl cf typing Σ Γ Conv c (tInd i u args) typed)
    typed scrutinee sorted sorted'
    (dn_whnf_ind Σ Γ i u args)
    (dn_whnf_ind Σ Γ ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) as agreement.
  destruct (deep_ind_agreement_left agreement)
    as [v [params [md0 [id0 [same rest]]]]].
  injection same as sameInd sameInstance sameArgs.
  rw sameInd in declared'.
  assert (notCoFinite : isCoFinite md'.(ind_finite) = false)
    by (destruct sides; assumption).
  unshelve eapply declared_inductive_to_gen in declared; tea.
  unshelve eapply declared_inductive_to_gen in declared'; tea.
  destruct (declared_inductive_inj declared declared') as [sameMd sameId].
  rw sameMd cofinite in notCoFinite. discriminate notCoFinite.
Qed.

Lemma converted_cofinite_term_not_case_scrutinee
    {Γ c c' i u args md id ci p brs T U} :
  declared_inductive Σ i md id -> md.(ind_finite) = CoFinite ->
  typing Σ Γ c (tInd i u args) ->
  cumulSpec0 typing Σ Γ Conv c c' U ->
  typing Σ Γ (tCase ci p c' brs) T -> False.
Proof.
  intros declared cofinite typed converted eliminated.
  pose proof (conversion_retype wfΣ converted typed) as atInductive.
  exact (cofinite_term_not_case_scrutinee declared cofinite
    (cumul_typing wfΣ _ _ _ _ _ atInductive).2 eliminated).
Qed.

(** Preserve the declaration and the typing at the constructor's own type
    when stripping trailing changes of type. *)
Lemma constructor_principal_type {Γ i k u args T} :
  typing Σ Γ (tConstruct i k u args) T ->
  ∑ md id cd,
    declared_constructor Σ (i, k) md id cd ×
    typing Σ Γ (tConstruct i k u args) (cstr_node_type i md cd u args) ×
    Chain Σ Γ (cstr_node_type i md cd u args) T.
Proof.
  intro typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal typed)
    as [A [principal [atPrincipal path]]].
  dependent destruction principal.
  exists mdecl, idecl, cdecl. exact (d, (atPrincipal, path)).
Qed.

(** The arguments below belong to the result inductive: constructor fields
    occur only through the indices computed from them. *)
Definition constructor_result_arguments i md cd u args :=
  List.firstn (context_assumptions md.(ind_params)) args ++
    cstr_node_indices i md cd u args.

Theorem converted_constructor_results {Γ i i' k k' u u' args args' T} :
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (tConstruct i' k' u' args') T ->
  ∑ md id cd cd',
    (i = i') ×
    declared_constructor Σ (i, k) md id cd ×
    declared_constructor Σ (i', k') md id cd' ×
    cmp_universe_instance (compare_universe Σ Conv) u u' ×
    cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ (constructor_result_arguments i md cd u args)
      (constructor_result_arguments i' md cd' u' args')
      (List.rev (ind_telescope md id u)).
Proof.
  intro converted.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [left right].
  destruct (constructor_principal_type left)
    as [md [id [cd [declared [leftPrincipal leftPath]]]]].
  destruct (constructor_principal_type right)
    as [md' [id' [cd' [declared' [rightPrincipal rightPath]]]]].
  destruct (annotated_typing_boundary leftPrincipal) as [s sortedLeft].
  destruct (annotated_typing_boundary rightPrincipal) as [s' sortedRight].
  pose proof (converted_types_agree converted leftPrincipal rightPrincipal
    sortedLeft sortedRight
    (dn_whnf_ind Σ Γ i u (constructor_result_arguments i md cd u args))
    (dn_whnf_ind Σ Γ i' u' (constructor_result_arguments i' md' cd' u' args')))
    as agreement.
  destruct (deep_ind_agreement_left agreement)
    as [v [resultArgs [md0 [id0 [same [declared0 [instance [instance' [instances arguments]]]]]]]]].
  unfold cstr_node_type in same.
  injection same as sameInd sameInstance sameArgs.
  subst i' v resultArgs.
  pose proof (declared_constructor_inductive' declared) as declaredInd.
  pose proof (declared_constructor_inductive' declared') as declaredInd'.
  unshelve eapply declared_inductive_to_gen in declaredInd; tea.
  unshelve eapply declared_inductive_to_gen in declaredInd'; tea.
  unshelve eapply declared_inductive_to_gen in declared0; tea.
  destruct (declared_inductive_inj declaredInd declaredInd') as [<- <-].
  destruct (declared_inductive_inj declaredInd declared0) as [<- <-].
  exists md0, id0, cd, cd'.
  exact (eq_refl, (declared, (declared', (instances, arguments)))).
Qed.

Corollary converted_constructor_inductives {Γ i i' k k' u u' args args' T} :
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (tConstruct i' k' u' args') T -> i = i'.
Proof.
  intro converted.
  destruct (converted_constructor_results converted)
    as [md [id [cd [cd' [same rest]]]]].
  exact same.
Qed.

Corollary converted_constructor_instances {Γ i i' k k' u u' args args' T} :
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (tConstruct i' k' u' args') T ->
  cmp_universe_instance (compare_universe Σ Conv) u u'.
Proof.
  intro converted.
  destruct (converted_constructor_results converted)
    as [md [id [cd [cd' [same [declared [declared' [instances arguments]]]]]]]].
  exact instances.
Qed.

(** A cofixpoint application can inhabit only a coinductive family. This
    remains true when its applications and assigned type use conversions. *)
Theorem cofix_inductive_type_cofinite {Γ defs idx spine i u args md id} :
  declared_inductive Σ i md id ->
  typing Σ Γ (mkApps (tCoFix defs idx) spine) (tInd i u args) ->
  md.(ind_finite) = CoFinite.
Proof.
  intros declared typed.
  destruct (annotated_mkApps_head typed) as [U headTyped].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_CoFix_decl headTyped)
    as [decl [lookup checked]].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal headTyped)
    as [A [principal [atPrincipal path]]].
  pose proof (head_type_unique wfΣ principal
    (head_CoFix Σ Γ defs idx decl lookup)) as same.
  rw same in atPrincipal.
  destruct (annotated_typing_boundary atPrincipal) as [r sorted].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.wf_cofixpoint_arity
    checked lookup) as [kn [n [mib [arity [lookupBlock finite]]]]].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.mkApps_arity_concl
    wfΣ injective spine Γ (tCoFix defs idx) _ decl.(dtype) n r
    typed atPrincipal sorted arity) as [m [B [s [arityB [sortedB converted]]]]].
  destruct (annotated_typing_boundary typed) as [s' sortedInd].
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.arity_concl_ind_head
    wfΣ injective m Γ B i u args s s' s arityB sortedB sortedInd converted) as sameBlock.
  pose proof (proj1 declared) as declaredBlock.
  unshelve eapply declared_minductive_to_gen in declaredBlock; tea.
  unfold declared_minductive_gen in declaredBlock.
  rw sameBlock lookupBlock in declaredBlock.
  injection declaredBlock as sameBody. now subst mib.
Qed.

(** No convertible scrutinee of a cofixpoint can make case elimination
    well typed. A non-record cofixpoint also has no projection eliminator. *)
Corollary converted_cofix_not_case_scrutinee
    {Γ defs idx spine c i u args md id ci p brs T U} :
  declared_inductive Σ i md id ->
  typing Σ Γ (mkApps (tCoFix defs idx) spine) (tInd i u args) ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tCoFix defs idx) spine) c U ->
  typing Σ Γ (tCase ci p c brs) T -> False.
Proof.
  intros declared typed converted eliminated.
  exact (converted_cofinite_term_not_case_scrutinee declared
    (cofix_inductive_type_cofinite declared typed) typed converted eliminated).
Qed.

Corollary converted_nonrecord_cofix_not_projection_scrutinee
    {Γ defs idx spine c i u args md id p v pars s T U} :
  declared_inductive Σ i md id -> eta_record id = false ->
  typing Σ Γ (mkApps (tCoFix defs idx) spine) (tInd i u args) ->
  cumulSpec0 typing Σ Γ Conv (mkApps (tCoFix defs idx) spine) c U ->
  typing Σ Γ (tProj p v pars s c) T -> False.
Proof.
  intros declared nonrecord typed converted projected.
  exact (converted_nonrecord_term_not_projection_scrutinee
    declared nonrecord typed converted projected).
Qed.

Theorem converted_constructor_cofix_cofinite
    {Γ i k u args defs idx spine T md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (mkApps (tCoFix defs idx) spine) T ->
  md.(ind_finite) = CoFinite.
Proof.
  intros declared converted.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal typed)
    as [A [principal [atPrincipal path]]].
  pose proof (head_type_unique wfΣ principal
    (head_Construct Σ Γ i k u args md id cd declared)) as same.
  rw same in atPrincipal.
  assert (atConstructor : cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (mkApps (tCoFix defs idx) spine)
    (cstr_node_type i md cd u args)).
  { exact (conversion_retype wfΣ converted atPrincipal). }
  exact (cofix_inductive_type_cofinite (declared_constructor_inductive' declared)
    (cumul_typing wfΣ _ _ _ _ _ atConstructor).2).
Qed.

Corollary finite_constructor_not_cofix
    {Γ i k u args defs idx spine T md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  isCoFinite md.(ind_finite) = false ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (mkApps (tCoFix defs idx) spine) T -> False.
Proof.
  intros declared finite converted.
  rw (converted_constructor_cofix_cofinite declared converted) in finite.
  discriminate finite.
Qed.

End ValueInjectivity.
