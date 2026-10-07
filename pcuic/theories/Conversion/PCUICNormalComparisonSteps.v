(* Distributed under the terms of the MIT license. *)
(** Comparison steps for types, proofs, functions, arguments, and recursive
    blocks. The parent size may equal the induction bound; child comparison
    hypotheses apply only at strictly smaller sizes. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality
  PCUICCumulativitySpec PCUICLiftSubst PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping
  PCUICWeakeningTyp PCUICClosedTyp PCUICWfUniverses PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalSound PCUICNormalRenaming PCUICNormalFormEquality
  PCUICNormalComplete PCUICNormalInjectivity PCUICNormalStructuralComplete.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition type_comparison_below {cf : checker_flags} (Σ : global_env_ext) k : Type :=
  forall n, nf_size n < k -> forall Γ Δ A B m s s' R,
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
    cumulSpec0 typing Σ Γ Conv A B (tSort R) ->
    normal_form_eqb Σ n m = true.

Definition term_comparison_below {cf : checker_flags} (Σ : global_env_ext) k : Type :=
  forall n, nf_size n < k -> forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
    cumulSpec0 typing Σ Γ Conv t u T ->
    normal_form_eqb Σ n m = true.

Definition spine_entry_declarative_agreement {cf : checker_flags}
    (Σ : global_env_ext) (Γ : context) (a b : app_annot) : Type :=
  eq_binder_annot a.(aa_name) b.(aa_name) ×
  compare_sort Σ Conv a.(aa_sdom) b.(aa_sdom) ×
  compare_sort Σ Conv a.(aa_scod) b.(aa_scod) ×
  cumulSpec0 typing Σ Γ Conv a.(aa_dom) b.(aa_dom) (tSort a.(aa_sdom)) ×
  cumulSpec0 typing Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
    Conv a.(aa_cod) b.(aa_cod) (tSort a.(aa_scod)) ×
  (∑ T, cumulSpec0 typing Σ Γ Conv a.(aa_arg) b.(aa_arg) T).

Lemma cumul_spine_declarative_agreement {cf : checker_flags} {Σ Γ args args' Ξ} :
  cumul_spine_inst (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    Γ args args' Ξ ->
  All2 (spine_entry_declarative_agreement Σ Γ) args args'.
Proof.
  induction 1; [constructor| |assumption].
  constructor; [|assumption].
  unfold spine_entry_declarative_agreement. cbn.
  repeat split; try assumption; try reflexivity.
  eexists; eassumption.
Qed.

Section RecursiveComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Context conversion follows from the declaration conversions; equality
    of the normalized declaration types is not needed to build this bridge. *)
Theorem declarative_mfix_context_bridge {Γ Δ defs defs'} :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, fix_context defs) ->
  wf_local Σ (Δ ,,, fix_context defs') ->
  cumul_mfixpoint (fun Ξ t u A => cumulSpec0 typing Σ Ξ Conv t u A)
    (compare_sort Σ Conv) Γ defs defs' ->
  normal_ctx_bridge Σ (Γ ,,, fix_context defs) (Δ ,,, fix_context defs').
Proof.
  intros bridge wfLeft wfRight agreement.
  eapply normal_ctx_bridge_fix_context;
    [exact wfΣ|exact bridge|exact wfLeft|exact wfRight|].
  eapply All2_impl; [exact agreement|].
  intros d d' [types [bodies [args [names sorts]]]].
  split; [exact types|]. split; [exact names|].
  now apply normal_sort_eqb_spec.
Qed.

Theorem spine_declarative_comparison_step {k Γ Δ args args' h g T U n m V W} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  All2 (spine_entry_declarative_agreement Σ Γ) args args' ->
  deep_spine Σ Γ h T args n V -> deep_spine Σ Δ g U args' m W ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge agreement.
  induction agreement in h, g, T, U, n, m, V, W |- *;
    intros left right smaller.
  - unfold deep_spine in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - destruct r as [names [domSort [codSort [domains [codomains [Q arguments]]]]]].
    unfold deep_spine in left, right. depelim left. depelim right.
    assert (edom : normal_form_eqb Σ nA nA0 = true).
    { eapply typesComplete;
        [cbn [nf_size] in smaller; lia|exact bridge|exact left1|exact right1|exact domains]. }
    assert (sortD : normal_sort_eqb Σ (aa_sdom x) (aa_sdom y) = true).
    { now apply normal_sort_eqb_spec. }
    assert (sortC : normal_sort_eqb Σ (aa_scod x) (aa_scod y) = true).
    { now apply normal_sort_eqb_spec. }
    pose proof (normal_ctx_bridge_vass wfΣ bridge
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ left2))
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ right2))
      names domains sortD) as extended.
    assert (ecod : normal_form_eqb Σ nB nB0 = true).
    { eapply typesComplete;
        [cbn [nf_size] in smaller; lia|exact extended|exact left2|exact right2|exact codomains]. }
    assert (earg : normal_form_eqb Σ narg narg0 = true).
    { eapply termsComplete;
        [cbn [nf_size] in smaller; lia|exact bridge|exact left3|exact right3|exact arguments]. }
    pose proof (IHagreement _ _ _ _ _ _ _ _ left4 right4
      ltac:(cbn [nf_size] in smaller; lia)) as erest.
    cbn [normal_form_eqb]. unfold eq_binder_annot in names.
    now rw names eqb_refl sortD sortC edom ecod earg erest.
Qed.

(** The list walk keeps the same recursive contexts while taking the tail.
    Each declaration type and body is strictly smaller than the block form. *)
Theorem mfix_declarative_comparison_step {k Γ Δ defs defs' n m} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, fix_context defs) ->
  wf_local Σ (Δ ,,, fix_context defs') ->
  cumul_mfixpoint (fun Ξ t u A => cumulSpec0 typing Σ Ξ Conv t u A)
    (compare_sort Σ Conv) Γ defs defs' ->
  deep_mfix Σ Γ (fix_context defs) defs n ->
  deep_mfix Σ Δ (fix_context defs') defs' m ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge wfLeft wfRight agreement.
  pose proof (declarative_mfix_context_bridge bridge wfLeft wfRight agreement) as extended.
  change (All2 (fun d d' =>
    cumulSpec0 typing Σ Γ Conv (dtype d) (dtype d') (tSort (dsort d)) ×
    cumulSpec0 typing Σ (Γ ,,, fix_context defs) Conv (dbody d) (dbody d')
      (lift0 #|fix_context defs| (dtype d)) ×
    rarg d = rarg d' × eq_binder_annot (dname d) (dname d') ×
    compare_sort Σ Conv (dsort d) (dsort d')) defs defs') in agreement.
  generalize (fix_context defs) (fix_context defs') extended agreement.
  clear agreement extended wfLeft wfRight.
  intros Ξ Ξ' extended entries.
  induction entries in n, m |- *; intros left right smaller.
  - unfold deep_mfix in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - destruct r as [types [bodies [args [names sorts]]]].
    unfold deep_mfix in left, right. depelim left. depelim right.
    assert (ety : normal_form_eqb Σ nty nty0 = true).
    { eapply typesComplete;
        [cbn [nf_size] in smaller; lia|exact bridge|exact left1|exact right1|exact types]. }
    assert (ebody : normal_form_eqb Σ nb nb0 = true).
    { eapply termsComplete;
        [cbn [nf_size] in smaller; lia|exact extended|exact left2|exact right2|exact bodies]. }
    pose proof (IHentries _ _ left3 right3
      ltac:(cbn [nf_size] in smaller; lia)) as erest.
    assert (sortsEqual : normal_sort_eqb Σ (dsort x) (dsort y) = true).
    { now apply normal_sort_eqb_spec. }
    cbn [normal_form_eqb]. unfold eq_binder_annot in names.
    now rw args names !eqb_refl sortsEqual ety ebody erest.
Qed.

(** Bare fixpoints expose a block and an empty spine. Their comparison step
    supports converted declaration types, bodies, and stored sorts. *)
Theorem neutral_bare_fix_comparison_step
    {k Γ Δ defs defs' idx n m A B s s'} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  cumul_mfixpoint (fun Ξ t u T => cumulSpec0 typing Σ Ξ Conv t u T)
    (compare_sort Σ Conv) Γ defs defs' ->
  deep_neutral Σ Γ (tFix defs idx) n A s ->
  deep_neutral Σ Δ (tFix defs' idx) m B s' ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete bridge agreement left right smaller.
  destruct (normal_derivation_neutral_fix_form _ left defs idx [] eq_refl)
    as (nds & nargs & shape).
  destruct (normal_derivation_neutral_fix_form _ right defs' idx [] eq_refl)
    as (mds & margs & shape').
  subst n m.
  destruct (normal_derivation_neutral_fix_inv left)
    as (mf & decl & ar & T & node & declared & typed & guard & types & bodies & check & block & spine).
  destruct (normal_derivation_neutral_fix_inv right)
    as (mf' & decl' & ar' & T' & node' & declared' & typed' & guard' & types' & bodies' & check' & block' & spine').
  change (mkApps (tFix defs idx) [] = mkApps (tFix mf idx) ar) in node.
  change (mkApps (tFix defs' idx) [] = mkApps (tFix mf' idx) ar') in node'.
  apply mkApps_notApp_inj in node as [head arguments]; [|reflexivity|reflexivity].
  apply mkApps_notApp_inj in node' as [head' arguments']; [|reflexivity|reflexivity].
  noconf head. noconf head'. subst ar ar'.
  unfold deep_spine in spine, spine'. depelim spine. depelim spine'.
  pose proof (wf_local_fix_context (typing_wf_local typed) bodies) as wfLeft.
  pose proof (wf_local_fix_context (typing_wf_local typed') bodies') as wfRight.
  pose proof (mfix_declarative_comparison_step typesComplete termsComplete
    bridge wfLeft wfRight agreement block block'
    ltac:(cbn [nf_size] in smaller; lia)) as blocksEqual.
  cbn [normal_form_eqb]. now rw eqb_refl blocksEqual.
Qed.

Theorem neutral_bare_fix_comparison_from_injectivity
    (injective : DeclarativeNeutralInjectivity Σ)
    {k Γ defs idx u T n m A B s s'} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  declarative_positive_type Σ Γ T ->
  whne Σ Γ (tFix defs idx) -> whne Σ Γ u ->
  cumulSpec0 typing Σ Γ Conv (tFix defs idx) u T ->
  deep_neutral Σ Γ (tFix defs idx) n A s ->
  deep_neutral Σ Γ u m B s' ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete positive neutral neutral' converted left right smaller.
  destruct (declarative_neutral_fix_left
    (injective Γ _ _ _ positive neutral neutral' converted))
    as [defs' [node blocks]]. subst u.
  exact (neutral_bare_fix_comparison_step typesComplete termsComplete
    (normal_ctx_bridge_refl (typing_wf_local (normal_derivation_typing Σ _ left)))
    blocks left right smaller).
Qed.

(** Arguments record only their term forms, so the two telescope walks may
    use different declaration types, bodies, and substitutions. *)
Theorem args_declarative_comparison_step {k Γ Δ args args' Ξ Ξ' n m} :
  term_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args args' ->
  deep_args Σ Γ args Ξ n -> deep_args Σ Δ args' Ξ' m ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros termsComplete bridge agreement.
  induction agreement in Ξ, Ξ', n, m |- *; intros left right smaller.
  - pose proof (deep_args_nil_form Σ Γ Ξ n left) as ->.
    pose proof (deep_args_nil_form Σ Δ Ξ' m right) as ->.
    apply normal_form_eqb_refl.
  - destruct r as [T converted].
    destruct (deep_args_cons_inv Σ Γ x l Ξ n left)
      as (na & nrest & A & nA & s & Θ & -> & sorted & normal & tail).
    destruct (deep_args_cons_inv Σ Δ y l' Ξ' m right)
      as (nb & mrest & B & mA & s' & Θ' & -> & sorted' & normal' & tail').
    assert (headEqual : normal_form_eqb Σ na nb = true).
    { eapply termsComplete;
        [cbn [nf_size] in smaller; lia|exact bridge|exact normal|exact normal'|exact converted]. }
    pose proof (IHagreement _ _ _ _ tail tail'
      ltac:(cbn [nf_size] in smaller; lia)) as restEqual.
    cbn [normal_form_eqb]. now rw headEqual restEqual.
Qed.

(** The inductive-type step allows arbitrary argument forms and an
    unrestricted target form. Constructor agreement recovers the target
    head; the argument comparisons use the smaller-form hypothesis. *)
Theorem type_ind_declarative_comparison_step
    (injective : Property1 Σ) {k Γ Δ A B i u nargs m S S' R} :
  term_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfInd i (normal_instance u) nargs) S ->
  deep_type Σ Δ B m S' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) ->
  nf_size (nfInd i (normal_instance u) nargs) <= k ->
  normal_form_eqb Σ (nfInd i (normal_instance u) nargs) m = true.
Proof.
  intros termsComplete bridge left right converted smaller.
  destruct (deep_type_reduction_certificate Σ Γ A _ S left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B _ S' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted) as headConv.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  destruct (deep_type_whnf_ind_inv _ _ _ _ _ _ headLeft)
    as (u0 & args & md & id & node & instance & declared & sorted & sortEq & arguments).
  pose proof (normal_instance_injective _ _ (eq_sym instance)) as sameInstance.
  subst u0 A0.
  pose proof (injective Δ Conv _ B0 S S' S
    (dn_whnf_ind Σ Δ i u args) (deep_type_red_whnf redRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ sorted)
    (normal_derivation_type_sorting Σ _ headRight)
    (normal_ctx_bridge_cumul_reverse wfΣ bridge wfΔ headConv)) as agreement.
  destruct (deep_ind_agreement_left agreement)
    as (u' & args' & md' & id' & node' & declared' & inst & inst' & instances & convertedArgs).
  subst B0.
  destruct (deep_type_whnf_ind_parts headRight)
    as (margs & md0 & id0 & shape & argumentForms).
  subst m.
  pose proof (cumul_ctx_inst_All2 convertedArgs) as pairs.
  assert (pairsHere : All2 (fun a b => ∑ T,
    cumulSpec0 typing Σ Γ Conv a b T) args args').
  { eapply All2_impl; [exact pairs|].
    intros a b [T comparison]. exists T.
    exact (normal_ctx_bridge_cumul wfΣ bridge comparison). }
  pose proof (args_declarative_comparison_step termsComplete bridge pairsHere
    arguments argumentForms ltac:(cbn [nf_size] in smaller; lia)) as argsEqual.
  cbn [normal_form_eqb]. rw eqb_refl argsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

Theorem type_product_declarative_comparison_step
    (injective : Property1 Σ) {k Γ Δ A B r sa sb nA nB m S S' R} :
  type_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfProd r sa sb nA nB) S ->
  deep_type Σ Δ B m S' ->
  cumulSpec0 typing Σ Γ Conv A B (tSort R) ->
  nf_size (nfProd r sa sb nA nB) <= k ->
  normal_form_eqb Σ (nfProd r sa sb nA nB) m = true.
Proof.
  intros typesComplete bridge left right converted smaller.
  destruct (deep_type_reduction_certificate Σ Γ A _ S left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B _ S' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted) as headConv.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  destruct (deep_type_whnf_product_inv _ _ _ _ _ _ _ _ headLeft)
    as (na & X & Y & node & rel & sorted & sortEq & domain & codomain).
  subst A0.
  pose proof (injective Δ Conv _ B0 S S' S
    (dn_whnf_prod Σ Δ na sa sb X Y) (deep_type_red_whnf redRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ sorted)
    (normal_derivation_type_sorting Σ _ headRight)
    (normal_ctx_bridge_cumul_reverse wfΣ bridge wfΔ headConv)) as agreementΔ.
  destruct (deep_product_agreement_left agreementΔ)
    as (na' & sa' & sb' & X' & Y' & node' & rest).
  subst B0.
  pose proof (injective Γ Conv _ _ S S' S
    (dn_whnf_prod Σ Γ na sa sb X Y) (dn_whnf_prod Σ Γ na' sa' sb' X' Y')
    sorted (normal_ctx_bridge_typing wfΣ bridge
      (normal_derivation_type_sorting Σ _ headRight)) headConv) as agreement.
  destruct (deep_type_whnf_product_parts headRight)
    as (mA & mB & shape & domain' & codomain').
  subst m.
  destruct (deep_product_agreement agreement)
    as [binders [domainSort [domainWf [codomainSort [codomainWf [domains codomains]]]]]].
  assert (equalDomainSort : normal_sort_eqb Σ sa sa' = true).
  { now apply normal_sort_eqb_spec. }
  assert (equalCodomainSort : normal_sort_eqb Σ sb sb' = true).
  { now apply normal_sort_eqb_spec. }
  assert (equalBinder : (r == na'.(binder_relevance)) = true).
  { rw -rel. unfold eq_binder_annot in binders. now rw binders eqb_refl. }
  assert (domainEqual : normal_form_eqb Σ nA mA = true).
  { eapply typesComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact domain|exact domain'|exact (sconv_conv domains)]. }
  pose proof (normal_ctx_bridge_vass wfΣ bridge
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain'))
    binders (sconv_conv domains) equalDomainSort) as extended.
  assert (codomainEqual : normal_form_eqb Σ nB mB = true).
  { eapply typesComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact codomain|exact codomain'|exact (sconv_conv codomains)]. }
  cbn [normal_form_eqb].
  now rw equalBinder equalDomainSort equalCodomainSort domainEqual codomainEqual.
Qed.

(** Proof erasure needs a comparison of the propositions, which are stored
    inside the proof form and therefore strictly smaller. The target form
    and both assigned types are unrestricted. *)
Theorem proof_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {k Γ Δ t u A B n m nA mA s s' T} :
  type_comparison_below Σ k -> normal_ctx_bridge Σ Γ Δ ->
  Sort.is_sprop s = true ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  cumulSpec0 typing Σ Γ Conv t u T ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete bridge proofSort left right converted smaller.
  assert (isSProp : s = sSProp) by (destruct s; cbn in proofSort; congruence).
  subst s.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ left) as leftType.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ right) as rightType.
  pose proof (deep_normal_soundness Σ _ _ _ _ _ _ left) as typed.
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (deep_normal_soundness Σ _ _ _ _ _ _ right)) as typed'.
  pose proof (conversion_retype wfΣ converted typed) as convertedAtA.
  pose proof (typing_unique wfΣ Γ u A B
    (cumul_typing wfΣ _ _ _ _ _ convertedAtA).2 typed') as typesChain.
  pose proof (chain_sort_indices wfΣ normalizes injective typesChain
    (deep_type_has_type Σ _ _ _ _ leftType)
    (normal_ctx_bridge_typing wfΣ bridge
      (deep_type_has_type Σ _ _ _ _ rightType))) as sorts.
  assert (isSProp' : s' = sSProp) by (destruct s'; cbn in sorts; tauto).
  subst s'.
  pose proof (deep_normal_prop_form left eq_refl) as shape.
  rw shape in smaller.
  rw shape (deep_normal_prop_form right eq_refl).
  cbn [normal_form_eqb].
  eapply typesComplete;
    [cbn [nf_size] in smaller; lia|exact bridge|exact leftType|exact rightType|].
  exact (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
    wfΣ typesChain (deep_type_has_type Σ _ _ _ _ leftType)).
Qed.

Lemma eta_application_head_conversion {Γ na sa sb Dom Cod f g} :
  typing Σ (Γ ,, vass na sa Dom) Cod (tSort sb) ->
  cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb Dom Cod) ->
  cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 g) (tRel 0)) Cod.
Proof.
  intros tCod heads.
  pose proof (typing_wf_local tCod) as hw.
  pose proof (weakening_typing (wfΣ := wfΣ)
    (Γ := Γ) (Γ' := [vass na sa Dom])
    (Γ'' := [vass na sa Dom]) hw tCod) as tCodLift.
  cbn in tCodLift.
  pose proof (All_local_env_tip (typing_wf_local tCodLift)).2 as hjLift.
  pose proof (type_Rel Σ _ 0 (vass na sa Dom) hw eq_refl) as hRel.
  cbn in hRel.
  pose proof (weakening_cumulSpec0_0 (wfΣ := wfΣ)
    (Γ' := [vass na sa Dom]) hw
    (typing_closed_context (cumul_typing wfΣ _ _ _ _ _ heads).1) heads) as headsLift.
  cbn in headsLift.
  assert (eCod : (lift 1 1 Cod){0 := tRel 0} = Cod).
  { unfold subst1. change 1 with (Datatypes.S 0) at 2.
    rw (subst_reli_lift_id 0 0 Cod (le_n 0)). apply lift0_id. }
  replace Cod with ((lift 1 1 Cod){0 := tRel 0}) at 3 by now rw eCod.
  eapply cumul_App;
    [reflexivity|reflexivity| |reflexivity| |exact hjLift|
     exact (cumul_Refl typing Σ _ Conv _ _ (unlift_TypUniv hjLift))|
     exact (cumul_Refl typing Σ _ Conv _ _ tCodLift)|exact headsLift|
     exact (cumul_Refl typing Σ _ Conv _ _ hRel)].
  - exact (typing_wf_sort wfΣ (unlift_TypUniv hjLift)).
  - exact (typing_wf_sort wfΣ tCod).
Qed.

(** Function forms compare domains, codomains, and eta-expanded bodies.
    Both body certificates remain in their own converted binder contexts. *)
Theorem lambda_whnf_declarative_comparison_step
    (injective : Property1 Σ)
    {k Γ Δ f g TL TR nTL nTR S S' r r' sa sb sa' sb' nD nC nf mD mC mf T} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal_whnf Σ Γ f (nfLambda r sa sb nD nC nf) TL nTL S ->
  deep_normal_whnf Σ Δ g (nfLambda r' sa' sb' mD mC mf) TR nTR S' ->
  cumulSpec0 typing Σ Γ Conv f g T ->
  nf_size (nfLambda r sa sb nD nC nf) <= k ->
  normal_form_eqb Σ (nfLambda r sa sb nD nC nf)
    (nfLambda r' sa' sb' mD mC mf) = true.
Proof.
  intros typesComplete termsComplete bridge left right converted smaller.
  destruct (deep_normal_whnf_lambda_inv Σ Γ f TL nTL S r sa sb nD nC nf left)
    as (na & Dom & Cod & node & typeForm & rel & typed & sorted & sortEq & domain & codomain & body).
  destruct (deep_normal_whnf_lambda_inv Σ Δ g TR nTR S' r' sa' sb' mD mC mf right)
    as (na' & Dom' & Cod' & node' & typeForm' & rel' & typed' & sorted' & sortEq' & domain' & codomain' & body').
  subst TL TR.
  pose proof (conversion_retype wfΣ converted typed) as convertedAtProduct.
  pose proof (typing_unique wfΣ Γ g _ _
    (cumul_typing wfΣ _ _ _ _ _ convertedAtProduct).2
    (normal_ctx_bridge_typing wfΣ bridge typed')) as typesChain.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
    wfΣ typesChain sorted) as productConversion.
  pose proof (injective Γ Conv _ _ S S' S
    (dn_whnf_prod Σ Γ na sa sb Dom Cod)
    (dn_whnf_prod Σ Γ na' sa' sb' Dom' Cod') sorted
    (normal_ctx_bridge_typing wfΣ bridge sorted') productConversion) as agreement.
  destruct (deep_product_agreement agreement)
    as [binders [domainSort [domainWf [codomainSort [codomainWf [domains codomains]]]]]].
  assert (equalDomainSort : normal_sort_eqb Σ sa sa' = true).
  { now apply normal_sort_eqb_spec. }
  assert (equalCodomainSort : normal_sort_eqb Σ sb sb' = true).
  { now apply normal_sort_eqb_spec. }
  assert (equalBinder : (r == r') = true).
  { rw -rel -rel'. unfold eq_binder_annot in binders. now rw binders eqb_refl. }
  assert (domainEqual : normal_form_eqb Σ nD mD = true).
  { eapply typesComplete;
      [cbn [nf_size] in smaller; lia|exact bridge|exact domain|exact domain'|exact (sconv_conv domains)]. }
  pose proof (normal_ctx_bridge_vass wfΣ bridge
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain))
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ codomain'))
    binders (sconv_conv domains) equalDomainSort) as extended.
  assert (codomainEqual : normal_form_eqb Σ nC mC = true).
  { eapply typesComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact codomain|exact codomain'|exact (sconv_conv codomains)]. }
  pose proof (deep_type_has_type Σ _ _ _ _ codomain) as tCod.
  pose proof (eta_application_head_conversion tCod convertedAtProduct) as canonical.
  pose proof (normal_eta_app_component_transport wfΣ Γ na sa sb Dom Dom' Cod Cod' g
    tCod (cumul_typing wfΣ _ _ _ _ _ convertedAtProduct).2
    (sconv_conv domains) (sconv_conv codomains)) as components.
  pose proof (normal_ctx_bridge_typing wfΣ extended
    (deep_normal_soundness Σ _ _ _ _ _ _ body')) as actualTyping.
  pose proof (normal_eta_app_annotation_alpha wfΣ Γ na na' sa sb sa' sb'
    Dom Dom' Cod Cod' g tCod (sconv_conv codomains) binders
    equalDomainSort equalCodomainSort (cumul_typing wfΣ _ _ _ _ _ components).2
    actualTyping) as annotations.
  assert (bodyConversion : cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod') (lift0 1 g) (tRel 0)) Cod).
  { eapply cumul_Trans; [exact (typing_closed_context tCod)|exact canonical|].
    eapply cumul_Trans; [exact (typing_closed_context tCod)|exact components|exact annotations]. }
  assert (bodyEqual : normal_form_eqb Σ nf mf = true).
  { eapply termsComplete;
      [cbn [nf_size] in smaller; lia|exact extended|exact body|exact body'|exact bodyConversion]. }
  cbn [normal_form_eqb].
  now rw equalBinder equalDomainSort equalCodomainSort domainEqual codomainEqual bodyEqual.
Qed.

Lemma normal_reduct_conversion {Γ Δ f f' g g' A B s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_red_term Σ Γ f f' A s -> deep_red_term Σ Δ g g' B s' ->
  cumulSpec0 typing Σ Γ Conv f g T ->
  cumulSpec0 typing Σ Γ Conv f' g' A.
Proof.
  intros bridge left right converted.
  destruct (normal_derivation_atom_sound wfΣ _ left) as [typed leftReduction].
  destruct (normal_derivation_atom_sound wfΣ _ right) as [typed' rightReduction].
  pose proof (conversion_retype wfΣ converted typed) as convertedAtA.
  pose proof (normal_ctx_bridge_cumul wfΣ bridge rightReduction) as rightHere.
  pose proof (conversion_retype wfΣ rightHere
    (cumul_typing wfΣ _ _ _ _ _ convertedAtA).2) as rightAtA.
  eapply cumul_Trans;
    [exact (typing_closed_context typed)|now apply cumul_Sym|].
  eapply cumul_Trans;
    [exact (typing_closed_context typed)|exact convertedAtA|exact rightAtA].
Qed.

Lemma normal_lambda_relevant_sort {Γ f A nA S r sa sb nD nC nf} :
  deep_normal Σ Γ f (nfLambda r sa sb nD nC nf) A nA S ->
  Sort.is_sprop S = false.
Proof.
  intro cert. unfold deep_normal in cert. depelim cert; try discriminate; assumption.
Qed.

Lemma normal_whnf_product_form {Γ f na sa sb Dom Cod n nT S} :
  deep_normal_whnf Σ Γ f n (tProd na sa sb Dom Cod) nT S ->
  ∑ nD nC nf, n = nfLambda na.(binder_relevance) sa sb nD nC nf.
Proof.
  intro cert. unfold deep_normal_whnf in cert. depelim cert; try contradiction.
  do 3 eexists. reflexivity.
Qed.

(** A function form on the left recovers a function form on the right by
    type injectivity. No shape restriction is imposed on the target. *)
Theorem lambda_declarative_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {k Γ Δ f g A B nA mA S S' r sa sb nD nC nf m T} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ f (nfLambda r sa sb nD nC nf) A nA S ->
  deep_normal Σ Δ g m B mA S' ->
  cumulSpec0 typing Σ Γ Conv f g T ->
  nf_size (nfLambda r sa sb nD nC nf) <= k ->
  normal_form_eqb Σ (nfLambda r sa sb nD nC nf) m = true.
Proof.
  intros typesComplete termsComplete bridge left right converted smaller.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ left) as leftType.
  pose proof (deep_normal_boundary Σ _ _ _ _ _ _ right) as rightType.
  pose proof (conversion_retype wfΣ converted
    (deep_normal_soundness Σ _ _ _ _ _ _ left)) as convertedAtA.
  pose proof (typing_unique wfΣ Γ g A B
    (cumul_typing wfΣ _ _ _ _ _ convertedAtA).2
    (normal_ctx_bridge_typing wfΣ bridge
      (deep_normal_soundness Σ _ _ _ _ _ _ right))) as sourceTypes.
  pose proof (chain_sort_indices wfΣ normalizes injective sourceTypes
    (deep_type_has_type Σ _ _ _ _ leftType)
    (normal_ctx_bridge_typing wfΣ bridge
      (deep_type_has_type Σ _ _ _ _ rightType))) as sorts.
  assert (sameProofSort : Sort.is_sprop S = Sort.is_sprop S').
  { destruct S, S'; cbn in sorts |- *; tauto. }
  assert (rightRelevant : Sort.is_sprop S' = false).
  { rw -sameProofSort. exact (normal_lambda_relevant_sort left). }
  destruct (deep_normal_lambda_reduction_certificate Σ Γ f A nA S
    r sa sb nD nC nf left) as (f' & TL & redLeft & headLeft).
  destruct (deep_normal_reduction_certificate right rightRelevant)
    as (TR & g' & [typeRedRight redRight] & headRight).
  pose proof (normal_reduct_conversion bridge redLeft redRight converted) as headConv.
  destruct (deep_normal_whnf_lambda_inv Σ Γ f' TL nA S
    r sa sb nD nC nf headLeft)
    as (na & Dom & Cod & node & typeForm & rel & typed & sorted & sortEq & domain & codomain & body).
  subst TL.
  pose proof (deep_normal_whnf_boundary Σ _ _ _ _ _ _ headRight) as rightHeadType.
  pose proof (normal_derivation_type_sorting Σ _ rightHeadType) as rightSorted.
  pose proof (typing_unique wfΣ Γ g' _ _
    (cumul_typing wfΣ _ _ _ _ _ headConv).2
    (normal_ctx_bridge_typing wfΣ bridge
      (normal_derivation_typing Σ _ headRight))) as headTypes.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
    wfΣ headTypes sorted) as productConversion.
  pose proof (typing_wf_local rightSorted) as wfΔ.
  pose proof (injective Δ Conv _ TR S S' S
    (dn_whnf_prod Σ Δ na sa sb Dom Cod) (deep_type_red_whnf typeRedRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ sorted) rightSorted
    (normal_ctx_bridge_cumul_reverse wfΣ bridge wfΔ productConversion)) as agreement.
  destruct (deep_product_agreement_left agreement)
    as (na' & sa' & sb' & Dom' & Cod' & node' & rest).
  subst TR.
  destruct (normal_whnf_product_form headRight) as (mD & mC & mf & shape).
  subst m.
  exact (lambda_whnf_declarative_comparison_step injective
    typesComplete termsComplete bridge headLeft headRight headConv smaller).
Qed.

Inductive canonical_type_head : normal_form -> Type :=
| cth_sort R : canonical_type_head (nfSort R)
| cth_product r sa sb nD nC : canonical_type_head (nfProd r sa sb nD nC)
| cth_inductive i u args : canonical_type_head (nfInd i (normal_instance u) args).
Derive Signature for canonical_type_head.

Lemma normal_whnf_canonical_type_sort {Γ t n A nA s} :
  canonical_type_head n -> deep_normal_whnf Σ Γ t n A nA s ->
  ∑ R, A = tSort R.
Proof.
  intros shape cert. destruct shape; unfold deep_normal_whnf in cert;
    depelim cert; try discriminate; try (eexists; reflexivity).
  all: exfalso; match goal with
    H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ H) as neutral;
      cbn [neutral_nf_property neutral_nf] in neutral; discriminate neutral
  end.
Qed.

Lemma normal_canonical_type_certificate {Γ t n A nA s} :
  canonical_type_head n -> deep_normal Σ Γ t n A nA s ->
  ∑ R, deep_type Σ Γ t n R.
Proof.
  intros shape cert. unfold deep_normal in cert. depelim cert.
  - destruct (normal_whnf_canonical_type_sort shape cert3) as [R node].
    subst A'. exists R. eapply dn_type_red.
    + unfold deep_red_term in cert2. depelim cert2.
      eapply dn_red_type; eassumption.
    + exact (deep_normal_whnf_sort_type wfΣ cert3).
  - depelim shape; discriminate.
Qed.

(** Reading a type-valued normal form as a type avoids comparing it twice.
    The sort, product, and saturated inductive cases then use their own steps. *)
Theorem canonical_type_term_comparison_step
    (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
    {k Γ Δ t u A B n m nA mA s s' T} :
  type_comparison_below Σ k -> term_comparison_below Σ k ->
  canonical_type_head n -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  cumulSpec0 typing Σ Γ Conv t u T ->
  nf_size n <= k -> normal_form_eqb Σ n m = true.
Proof.
  intros typesComplete termsComplete shape bridge left right converted smaller.
  destruct (normal_canonical_type_certificate shape left) as [R leftType].
  pose proof (conversion_retype wfΣ converted
    (deep_type_has_type Σ _ _ _ _ leftType)) as convertedAtSort.
  pose proof (typing_wf_local (deep_normal_soundness Σ _ _ _ _ _ _ right)) as wfΔ.
  pose proof (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ
    (cumul_typing wfΣ _ _ _ _ _ convertedAtSort).2) as sortedRight.
  destruct (deep_normal_typed_at_sort wfΣ normalizes injective right sortedRight)
    as [R' rightType].
  destruct shape.
  - exact (structural_type_comparison_complete wfΣ injective _ (stf_sort R0)
      _ _ _ _ _ _ _ _ bridge leftType rightType convertedAtSort).
  - exact (type_product_declarative_comparison_step injective typesComplete
      bridge leftType rightType convertedAtSort smaller).
  - exact (type_ind_declarative_comparison_step injective termsComplete
      bridge leftType rightType convertedAtSort smaller).
Qed.
End RecursiveComparison.
