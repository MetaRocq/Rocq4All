(* Distributed under the terms of the MIT license. *)
(** Joint completeness induction and type comparison steps. Certificate
    induction handles changes of assigned type; normal-form size handles
    recursive children. Context conversion transports declarative agreement. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICContextConversionTyp
  PCUICAstUtils.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalSound PCUICNormalComplete PCUICNormalInjectivity
  PCUICNormalRenaming PCUICNormalFormEquality PCUICNormalComparisonSteps
  PCUICNormalStructuralComplete.
From Stdlib Require Import ssreflect ssrbool Lia Arith.Wf_nat.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ComparisonInduction.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ).

Lemma type_comparison_below_mono {k l} :
  k <= l -> type_comparison_below Σ l -> type_comparison_below Σ k.
Proof.
  intros smaller complete n size Γ Δ A B m s s' R bridge left right converted.
  eapply complete; [lia|exact bridge|exact left|exact right|exact converted].
Qed.

Lemma term_comparison_below_mono {k l} :
  k <= l -> term_comparison_below Σ l -> term_comparison_below Σ k.
Proof.
  intros smaller complete n size Γ Δ t u A B m nA mA s s' T bridge left right converted.
  eapply complete; [lia|exact bridge|exact left|exact right|exact converted].
Qed.

(** A certified type has a canonical type head or a neutral head. In the
    inductive case the universe instance is the encoding of an instance. *)
Definition certified_type_shape_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ =>
      canonical_type_head n + (neutral_nf n = true)
  | _ => unit
  end.

Lemma certified_type_shape {j} (h : certified_derivation Σ j) :
  certified_type_shape_property j.
Proof.
  induction h; cbn [certified_type_shape_property] in *; try exact tt.
  - exact IHh2.
  - left. constructor.
  - left. constructor.
  - left. constructor.
  - right. exact (normal_derivation_neutral_nf Σ _ h2).
Qed.

(** Canonical type heads compare using the strictly smaller domain,
    codomain, or inductive arguments. *)
Theorem canonical_type_comparison_step {bound Γ Δ A B n m s s' R} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  canonical_type_head n -> normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms shape bridge left right converted smaller.
  destruct shape.
  - eapply (structural_type_comparison_complete wfΣ injective).
    + constructor.
    + exact bridge.
    + exact left.
    + exact right.
    + exact converted.
  - eapply (type_product_declarative_comparison_step wfΣ injective);
      eassumption.
  - eapply (type_ind_declarative_comparison_step wfΣ injective);
      eassumption.
Qed.

Lemma deep_type_whnf_whne_certificate {Γ A n s} :
  whne Σ Γ A -> deep_type_whnf Σ Γ A n s ->
  ∑ s' U, deep_neutral Σ Γ A n (tSort s') U.
Proof.
  intros neutral cert. unfold deep_type_whnf in cert. depelim cert.
  - exfalso. exact (deep_whne_not_sort Σ _ _ neutral).
  - exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ neutral).
  - exfalso. exact (deep_whne_not_ind Σ _ _ _ _ neutral).
  - do 2 eexists. eassumption.
Qed.

(** In a common context, head injectivity also closes the neutral type
    case. This lemma does not require transport of neutral certificates. *)
Theorem common_context_type_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ) {bound Γ A B n m s s' R} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound) ->
  deep_type Σ Γ A n s -> deep_type Σ Γ B m s' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms neutrals left right converted smaller.
  pose proof (normal_ctx_bridge_refl
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ left))) as bridge.
  destruct (certified_type_shape left) as [canonical|neutralForm].
  - eapply canonical_type_comparison_step; eassumption.
  - destruct (deep_type_reduction_certificate Σ Γ A n s left)
      as [A0 [redLeft headLeft]].
    destruct (deep_type_reduction_certificate Σ Γ B m s' right)
      as [B0 [redRight headRight]].
    pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted)
      as headConverted.
    destruct (deep_type_whnf_neutral_inv Γ A0 n s neutralForm headLeft)
      as [sn [U [leftNeutral sortEq]]].
    pose proof (normal_derivation_neutral_whne wfΣ leftNeutral) as leftWhne.
    pose proof (injective Γ Conv A0 B0 s s' s
      (deep_type_red_whnf redLeft) (deep_type_red_whnf redRight)
      (normal_derivation_type_sorting Σ _ headLeft)
      (normal_derivation_type_sorting Σ _ headRight) headConverted) as agreement.
    depelim agreement.
    + exfalso. exact (deep_whne_not_sort Σ _ _ leftWhne).
    + exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ leftWhne).
    + exfalso. exact (deep_whne_not_ind Σ _ _ _ _ leftWhne).
    + destruct (deep_type_whnf_whne_certificate w0 headRight)
        as [sm [V rightNeutral]].
      eapply neutrals.
      * lia.
      * exact bridge.
      * exact leftNeutral.
      * exact rightNeutral.
      * exact (declarative_neutral_injectivity heads Γ A0 B0 (tSort s)
          (dpt_sort Σ Γ s) leftWhne w0 headConverted).
Qed.

(** Context conversion preserves whether a variable is an assumption.
    Convertible definition bodies need not be equal. *)
Lemma normal_ctx_bridge_assumption {Γ Δ i} :
  normal_ctx_bridge Σ Γ Δ ->
  option_map decl_body (nth_error Γ i) = Some None ->
  option_map decl_body (nth_error Δ i) = Some None.
Proof.
  intros [Ξ [[converted wfΓ] [data wfΞ]]] variable.
  destruct (nth_error Γ i) as [d|] eqn:lookup; cbn in variable;
    try discriminate.
  destruct (All2_fold_nth converted lookup) as [d' [lookup' [_ decls]]].
  depelim decls; cbn in variable; try discriminate.
  destruct (All2_nth_error_Some _ _ (normal_ctx_data_eq_sym data) lookup')
    as [d'' [lookup'' [types bodies]]].
  rw lookup''. cbn. rw -bodies. reflexivity.
Qed.

(** Declarative comparisons transport under the same telescope extension;
    their typing boundaries supply its well formedness. *)
Lemma normal_ctx_bridge_cumul_app {Γ Δ Θ pb t u T} :
  normal_ctx_bridge Σ Γ Δ ->
  cumulSpec0 typing Σ (Δ ,,, Θ) pb t u T ->
  cumulSpec0 typing Σ (Γ ,,, Θ) pb t u T.
Proof.
  intros [Ξ [[converted wfΓ] [data wfΞ]]] comparison.
  pose proof (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ comparison).1)
    as wfRight.
  pose proof (wf_local_data_eq_app wfΣ Θ data wfΞ wfRight) as wfMiddle.
  assert (extendedData : normal_ctx_data_eq (Δ ,,, Θ) (Ξ ,,, Θ)).
  { unfold app_context. apply All2_app;
      [apply normal_ctx_data_eq_refl|exact data]. }
  pose proof (normal_ctx_data_eq_cumul wfΣ extendedData wfMiddle comparison)
    as middleComparison.
  destruct (context_cumulativity_wf_local
    (conv_ctx_cumul_ctx converted) wfΓ wfMiddle) as [wfLeft extended].
  exact (context_cumulativity_cumulSpec0 extended wfLeft middleComparison).
Qed.

Lemma normal_ctx_bridge_declarative_agreement {Γ Δ t u} :
  normal_ctx_bridge Σ Γ Δ -> declarative_neutral_agree Σ Δ t u ->
  declarative_neutral_agree Σ Γ t u.
Proof.
  intros bridge agreement.
  induction agreement as [i|c u u' instances|
    na na' sa sa' sb sb' A A' B B' f g a b binders domainSort codomainSort
      domains codomains functions arguments headAgreement IH|
    ci p p' c c' brs brs' typs indices md id declared sorts predicate scrutinee branches|
    p u u' args args' s s' c c' md id cd pd declared sorts instances parameters
      scrutinees headAgreement IH|
    defs defs' idx blocks|defs defs' idx blocks].
  - constructor.
  - constructor. assumption.
  - eapply dna_app; try eassumption.
    + exact (normal_ctx_bridge_cumul wfΣ bridge domains).
    + change (cumulSpec0 typing Σ (Γ ,,, [vass na sa A]) Conv B B' (tSort sb)).
      exact (normal_ctx_bridge_cumul_app (Θ := [vass na sa A]) bridge codomains).
    + exact (normal_ctx_bridge_cumul wfΣ bridge functions).
    + exact (normal_ctx_bridge_cumul wfΣ bridge arguments).
  - eapply dna_case; try eassumption.
    + destruct predicate as [parameters [instances [contexts returns]]].
      split.
      * eapply cumul_ctx_inst_impl; [exact parameters|].
        intros x y T comparison. exact (normal_ctx_bridge_cumul wfΣ bridge comparison).
      * exact (instances, (contexts, normal_ctx_bridge_cumul_app bridge returns)).
    + exact (normal_ctx_bridge_cumul wfΣ bridge scrutinee).
    + eapply All3_impl; [exact branches|].
      intros br br' T [contexts bodies].
      exact (contexts, normal_ctx_bridge_cumul_app bridge bodies).
  - eapply dna_proj; try eassumption.
    + eapply cumul_ctx_inst_impl; [exact parameters|].
      intros x y T comparison. exact (normal_ctx_bridge_cumul wfΣ bridge comparison).
    + exact (normal_ctx_bridge_cumul wfΣ bridge scrutinees).
  - apply dna_fix. eapply All2_impl; [exact blocks|].
    intros d d' [types [bodies rest]].
    exact (normal_ctx_bridge_cumul wfΣ bridge types,
      (normal_ctx_bridge_cumul_app bridge bodies, rest)).
  - apply dna_cofix. eapply All2_impl; [exact blocks|].
    intros d d' [types [bodies rest]].
    exact (normal_ctx_bridge_cumul wfΣ bridge types,
      (normal_ctx_bridge_cumul_app bridge bodies, rest)).
Qed.

(** These neutral spines have no reduction guards. Their domains, arguments,
    and projection parameters may have arbitrary normal forms. *)
Inductive unguarded_neutral_form : normal_form -> Type :=
| unf_rel i : unguarded_neutral_form (nfRel i)
| unf_const c u : unguarded_neutral_form (nfConst c (normal_instance u))
| unf_app r sa sb nf nA nB na :
    unguarded_neutral_form nf ->
    unguarded_neutral_form (nfApp r sa sb nf nA nB na)
| unf_proj p u pars s nc :
    unguarded_neutral_form nc ->
    unguarded_neutral_form (nfProj p u pars s nc).
Derive Signature for unguarded_neutral_form.

Lemma unguarded_neutral_not_fix {n} :
  unguarded_neutral_form n ->
  forall Γ t A s, deep_neutral Σ Γ t n A s -> isFixApp t = false.
Proof.
  intro shape. induction shape;
    intros Γ t A sort cert.
  - pose proof (normal_derivation_neutral_atom Σ _ cert (tRel i) eq_refl) as <-.
    reflexivity.
  - assert (atom : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u)).
    { cbn [normal_atom]. now rw read_normal_instance_encode. }
    pose proof (normal_derivation_neutral_atom Σ _ cert _ atom) as <-.
    reflexivity.
  - destruct (normal_derivation_neutral_app_inv cert)
      as (na0 & X & Y & f & a & S0 & Tf & node & relevance & binder
        & function & headCert & domain & codomain & argument).
    subst t. unfold isFixApp, PCUICAstUtils.head, decompose_app.
    cbn [decompose_app_rec]. rw fst_decompose_app_rec.
    eapply IHshape. exact headCert.
  - destruct (normal_derivation_neutral_proj_inv cert)
      as (u0 & params & c & md & id & cd & pd & sr & nI & nfield & Tc & src
        & node & instance & declared & npars & recordType & parameters
        & scrutineeType & scrutinee & fieldType & fieldSort).
    subst t. reflexivity.
Qed.

Lemma unguarded_neutral_whne_bridge {n} :
  unguarded_neutral_form n ->
  forall Γ Δ t A s, normal_ctx_bridge Σ Γ Δ ->
    deep_neutral Σ Γ t n A s -> whne Σ Δ t.
Proof.
  intro shape. induction shape; intros Γ Δ t A sort bridge cert.
  - pose proof (normal_derivation_neutral_atom Σ _ cert (tRel i) eq_refl) as <-.
    pose proof (normal_derivation_neutral_whne wfΣ cert) as opaque.
    unfold whne in opaque. depelim opaque.
    { apply dn_whne_rel. exact (normal_ctx_bridge_assumption bridge e). }
    all: match goal with H : _ = mkApps _ _ |- _ =>
      destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
    end.
  - assert (atom : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u)).
    { cbn [normal_atom]. now rw read_normal_instance_encode. }
    pose proof (normal_derivation_neutral_atom Σ _ cert _ atom) as <-.
    pose proof (normal_derivation_neutral_whne wfΣ cert) as opaque.
    unfold whne in opaque. depelim opaque.
    { eapply dn_whne_const; eassumption. }
    all: match goal with H : _ = mkApps _ _ |- _ =>
      destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
    end.
  - destruct (normal_derivation_neutral_app_inv cert)
      as (na0 & X & Y & f & a & S0 & Tf & node & relevance & binder
        & function & headCert & domain & codomain & argument).
    subst t. eapply dn_whne_app.
    + eapply IHshape; [exact bridge|exact headCert].
    + exact (unguarded_neutral_not_fix shape _ _ _ _ headCert).
  - destruct (normal_derivation_neutral_proj_inv cert)
      as (u0 & params & c & md & id & cd & pd & sr & nI & nfield & Tc & src
        & node & instance & declared & npars & recordType & parameters
        & scrutineeType & scrutinee & fieldType & fieldSort).
    subst t. apply dn_whne_proj.
    eapply IHshape; [exact bridge|exact scrutinee].
Qed.

(** These spines retain opacity in the target context. Head injectivity
    there supplies agreement, which transports back to the source context. *)
Theorem unguarded_type_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ) {bound Γ Δ A B n m s s' R} :
  neutral_comparison_below Σ (S bound) -> unguarded_neutral_form n ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros neutrals shape bridge left right converted smaller.
  assert (neutralForm : neutral_nf n = true) by (destruct shape; reflexivity).
  destruct (deep_type_reduction_certificate Σ Γ A n s left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B m s' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted)
    as headConverted.
  destruct (deep_type_whnf_neutral_inv Γ A0 n s neutralForm headLeft)
    as [sn [U [leftNeutral sortEq]]].
  pose proof (unguarded_neutral_whne_bridge shape _ _ _ _ _ bridge leftNeutral)
    as leftWhneΔ.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  pose proof (normal_ctx_bridge_cumul_reverse wfΣ bridge wfΔ headConverted)
    as headConvertedΔ.
  pose proof (injective Δ Conv A0 B0 s s' s
    (dn_whnf_ne Σ Δ A0 leftWhneΔ) (deep_type_red_whnf redRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ
      (normal_derivation_type_sorting Σ _ headLeft))
    (normal_derivation_type_sorting Σ _ headRight) headConvertedΔ) as agreement.
  depelim agreement.
  - exfalso. exact (deep_whne_not_sort Σ _ _ leftWhneΔ).
  - exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ leftWhneΔ).
  - exfalso. exact (deep_whne_not_ind Σ _ _ _ _ leftWhneΔ).
  - pose proof (declarative_neutral_injectivity heads Δ A0 B0 (tSort s)
      (dpt_sort Σ Δ s) leftWhneΔ w0 headConvertedΔ) as agreementΔ.
    destruct (deep_type_whnf_whne_certificate w0 headRight)
      as [sm [V rightNeutral]].
    eapply neutrals.
    + lia.
    + exact bridge.
    + exact leftNeutral.
    + exact rightNeutral.
    + exact (normal_ctx_bridge_declarative_agreement bridge agreementΔ).
Qed.

Definition neutral_comparison_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t n A s =>
      forall bound,
        type_comparison_below Σ bound -> term_comparison_below Σ bound ->
        neutral_comparison_below Σ bound ->
        forall Δ u m B s', normal_ctx_bridge Σ Γ Δ ->
          declarative_neutral_agree Σ Γ t u -> deep_neutral Σ Δ u m B s' ->
          nf_size n <= bound -> normal_form_eqb Σ n m = true
  | _ => unit
  end.

(** A change of inferred type retains its term form and uses the certificate
    induction hypothesis at the same size. Other neutral nodes use their
    component comparison steps. *)
Theorem certified_neutral_comparison_step {j}
    (h : certified_derivation Σ j) : neutral_comparison_step_property j.
Proof.
  induction h; cbn [neutral_comparison_step_property] in *; try exact tt.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    pose proof (declarative_neutral_rel_left agreement) as ->.
    rw (normal_derivation_neutral_rel_form _ right).
    apply normal_form_eqb_refl.
  - intros bound types terms neutrals Δ v m B s' bridge agreement right smaller.
    destruct (declarative_neutral_const_left agreement) as [u' [-> instances]].
    rw (normal_derivation_neutral_const_form _ right).
    cbn [normal_form_eqb]. rw eqb_refl.
    now apply normal_instance_eqb_spec.
  - intros bound types terms neutrals Δ u m B' s' bridge agreement right smaller.
    eapply (neutral_app_declarative_comparison_step wfΣ);
      try eassumption.
    eapply dn_neutral_app; eassumption.
  - intros bound types terms neutrals Δ v m B s' bridge agreement right smaller.
    eapply (neutral_proj_declarative_comparison_step wfΣ);
      try eassumption.
    eapply dn_neutral_proj; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption.
    eapply dn_neutral_case; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption.
    + exact (ic_declared d).
    + eapply dn_neutral_case_irrel; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption.
    eapply dn_neutral_case_empty; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_fix_declarative_comparison_step wfΣ);
      try eassumption.
    eapply dn_neutral_fix; eassumption.
  - exact IHh1.
Qed.

(** Recursive neutral comparison follows from type and term comparison at
    smaller sizes. No independent neutral comparison hypothesis is needed. *)
Theorem neutral_comparison_below_of_type_term bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ bound.
Proof.
  induction bound as [bound IH] using lt_wf_rect.
  intros types terms n smaller Γ Δ t u A B m s s' bridge left right agreement.
  pose proof (type_comparison_below_mono (k := nf_size n) (l := bound) ltac:(lia) types)
    as childTypes.
  pose proof (term_comparison_below_mono (k := nf_size n) (l := bound) ltac:(lia) terms)
    as childTerms.
  pose proof (IH (nf_size n) smaller childTypes childTerms) as childNeutrals.
  exact (certified_neutral_comparison_step left (nf_size n)
    childTypes childTerms childNeutrals Δ u m B s' bridge agreement right (Nat.le_refl _)).
Qed.

(** Neutral comparison at the next size is available before type and term
    comparison at that size, since its children are strictly smaller. *)
Theorem neutral_comparison_below_successor bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound).
Proof.
  intros types terms n smaller Γ Δ t u A B m s s' bridge left right agreement.
  exact (certified_neutral_comparison_step left bound types terms
    (neutral_comparison_below_of_type_term _ types terms)
    Δ u m B s' bridge agreement right ltac:(lia)).
Qed.

(** The type and term successor steps are the remaining proof obligations.
    At each size, neutrals are proved first, then types, then terms. *)
Theorem joint_comparison_induction
    (typeStep : forall bound,
      type_comparison_below Σ bound -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> type_comparison_below Σ (S bound))
    (termStep : forall bound,
      type_comparison_below Σ (S bound) -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> term_comparison_below Σ (S bound)) :
  forall bound, type_comparison_below Σ bound ×
    term_comparison_below Σ bound × neutral_comparison_below Σ bound.
Proof.
  intro bound. induction bound as [|bound [types [terms neutrals]]].
  - split; [intros n smaller; lia|].
    split; intros n smaller; lia.
  - pose proof (neutral_comparison_below_successor bound types terms) as nextNeutrals.
    pose proof (typeStep bound types terms nextNeutrals) as nextTypes.
    exact (nextTypes, (termStep bound nextTypes terms nextNeutrals, nextNeutrals)).
Qed.

Theorem neutral_declarative_comparison_from_children
    {Γ Δ t u n m A B s s'} :
  type_comparison_below Σ (nf_size n) -> term_comparison_below Σ (nf_size n) ->
  normal_ctx_bridge Σ Γ Δ -> declarative_neutral_agree Σ Γ t u ->
  deep_neutral Σ Γ t n A s -> deep_neutral Σ Δ u m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms bridge agreement left right.
  exact (certified_neutral_comparison_step left (nf_size n) types terms
    (neutral_comparison_below_of_type_term _ types terms)
    Δ u m B s' bridge agreement right (Nat.le_refl _)).
Qed.

(** At a universe, declarative injectivity supplies source agreement. Only
    the type and term children remain for the joint induction to compare. *)
Theorem neutral_universe_comparison_from_children
    (heads : DeclarativeNeutralInjectivity Σ)
    {Γ x y r n m Tx Ty sx sy} :
  type_comparison_below Σ (nf_size n) -> term_comparison_below Σ (nf_size n) ->
  whne Σ Γ x -> whne Σ Γ y ->
  cumulSpec0 typing Σ Γ Conv x y (tSort r) ->
  deep_neutral Σ Γ x n Tx sx -> deep_neutral Σ Γ y m Ty sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms neutral neutral' converted left right.
  pose proof (declarative_neutral_injectivity heads Γ x y (tSort r)
    (dpt_sort Σ Γ r) neutral neutral' converted) as agreement.
  eapply neutral_declarative_comparison_from_children;
    [exact types|exact terms| |exact agreement|exact left|exact right].
  exact (normal_ctx_bridge_refl (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ converted).1)).
Qed.

(** Completing the two successor proofs discharges the public certified
    application contract through the joint induction. *)
Theorem joint_steps_certified_neutral_app
    (heads : DeclarativeNeutralInjectivity Σ)
    (typeStep : forall bound,
      type_comparison_below Σ bound -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> type_comparison_below Σ (S bound))
    (termStep : forall bound,
      type_comparison_below Σ (S bound) -> term_comparison_below Σ bound ->
      neutral_comparison_below Σ (S bound) -> term_comparison_below Σ (S bound)) :
  CertifiedNeutralAppComparison Σ.
Proof.
  intros Γ x y r n m Tx Ty sx sy app app' neutral neutral' converted
    left right relevant relevant'.
  destruct (joint_comparison_induction typeStep termStep (nf_size n))
    as [types [terms neutrals]].
  exact (neutral_universe_comparison_from_children heads types terms
    neutral neutral' converted left right).
Qed.

End ComparisonInduction.
