(* Distributed under the terms of the MIT license. *)
(** Injectivity and certified comparison interfaces.

    [DeepTypeCtorInjStatement] states constructor agreement for weak-head normal types.
    [NeutralAppInjStatement] states declarative injectivity of neutral applications.
    [DeclarativeNeutralInjectivity] also covers the other neutral heads,
    with no-confusion at positive result types.
    [CertifiedNeutralAppComparison] separately states equality of their
    certified normal forms. The latter is a completeness contract, rather
    than a declarative injectivity property. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICGlobalEnv PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICIndCommutation PCUICIndMovable
  PCUICErasedEntryChain.
From MetaRocq.PCUIC Require Import PCUICWfUniverses PCUICClosedTyp
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAnnotatedSpine
  PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCtxTransport.
Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Both endpoints are sorted at the index of the comparison. *)
Definition sconv {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ  A B s : Type :=
  Σ ⨾ Γ ⊢ A : tSort s × Σ ⨾ Γ ⊢ B : tSort s ×
    Σ ⨾ Γ ⊢ A ≡ B : tSort s.



Definition sconv_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ  A B s}
    (h : sconv Σ Γ  A B s) : Σ ⨾ Γ ⊢ A : tSort s := h.1.
Definition sconv_right {cf : checker_flags} {gc : GuardChecker} {Σ Γ  A B s}
    (h : sconv Σ Γ  A B s) : Σ ⨾ Γ ⊢ B : tSort s := h.2.1.
Definition sconv_conv {cf : checker_flags} {gc : GuardChecker} {Σ Γ  A B s}
    (h : sconv Σ Γ  A B s) :
    Σ ⨾ Γ ⊢ A ≡ B : tSort s := h.2.2.

(** Arguments of two nodes of a movable cumulative block agree entry by
    entry along the DECLARED telescope, read through the lift core of each
    declared type: [entry_chain] and [args_chain] of
    [PCUICErasedEntryChain] (TO_REVIEW notes 128, 152 and 158). *)
Definition ind_args_chain {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
    mdecl idecl u u' (args args' : list term) : Type :=
  args_chain Σ Γ u u' [] []
    (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))) args args'.

(** The two compared types are the two nodes, each possibly under one
    stuck lift.  No sort is recorded: where the two types convert, their
    sorts agree by [conv_sorts_agree], and two nodes related by a chain
    only may lie at different sorts. *)
Inductive lift_pair (X Y : term) : term -> term -> Type :=
| lift_pair_here : lift_pair X Y X Y
| lift_pair_left sa s' : lift_pair X Y (tUp sa s' X) Y
| lift_pair_right sb s' : lift_pair X Y X (tUp sb s' Y)
| lift_pair_both sa s' sb s'' : lift_pair X Y (tUp sa s' X) (tUp sb s'' Y).
Derive Signature for lift_pair.

(** Constructor agreement for sorts, products, inductives, neutrals and
    stuck lifts.
    Product sorts are compared, and inductive arguments are compared along
    the declared telescope. *)
Inductive deep_type_ctor_agree {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (Γ : context)  : term -> term -> Type :=
| dtca_Sort s s' :
    wf_sort Σ s -> wf_sort Σ s' -> eq_sort Σ  s s' ->
    deep_type_ctor_agree Σ Γ  (tSort s) (tSort s')
(* The domain sorts, like the codomain sorts, only agree in relevance
   and the domains are related by a chain ([conv_up_dom], TO_REVIEW note
   37).  The codomain sorts only agree in relevance and the codomains are related by a chain under
   the left binder: a lift may sit on one codomain and not on the other
   ([conv_up_Prod]), as for [dna_app] (TO_REVIEW 1.12, notes 18 and 23). *)
| dtca_Prod na na' sA sA' sB sB' A A' B B' :
    eq_binder_annot na na' ->
    relevance_of_sort sA = relevance_of_sort sA' -> wf_sort Σ sA' ->
    relevance_of_sort sB = relevance_of_sort sB' -> wf_sort Σ sB' ->
    Chain Σ Γ A A' ->
    Chain  Σ (Γ ,, vass na sA A) B B' ->
    deep_type_ctor_agree Σ Γ
      (tProd na sA sB A B) (tProd na' sA' sB' A' B')
| dtca_Ind i u u' args args' mdecl idecl :
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (eq_universe Σ ) u u' ->
    conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A)
      Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
    deep_type_ctor_agree Σ Γ  (tInd i u args) (tInd i u' args')
| dtca_ne A B s :
    whne Σ Γ A -> whne Σ Γ B -> sconv Σ Γ A B s ->
    deep_type_ctor_agree Σ Γ  A B
(** Two stuck lifts: the sorts compare and the codes convert at the source
    sort.  A stuck lift is not neutral, so [dtca_ne] does not cover it. *)
| dtca_Up s s' t t' A A' :
    eq_sort Σ  s t -> wf_sort Σ t ->
    eq_sort Σ  s' t' -> wf_sort Σ t' ->
    sconv Σ Γ A A' s ->
    deep_type_ctor_agree Σ Γ  (tUp s s' A) (tUp t t' A')
(** Two instances of a block with a variance (TO_REVIEW notes 116.1, 118.4
    and 120.3): the instances agree outside the irrelevant positions, the
    arguments agree up to lifts ([args_chain]), and each side may sit under
    one stuck lift ([conv_up_Ind]).  Blocks with no variance have [dtca_Ind] only. *)
| dtca_Ind_irr i u u' args args' mdecl idecl v A B :
    declared_inductive Σ i mdecl idecl ->
    ind_var i mdecl idecl = Some v ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u u' ->
    ind_args_chain Σ Γ mdecl idecl u u' args args' ->
    lift_pair (tInd i u args) (tInd i u' args') A B ->
    deep_type_ctor_agree Σ Γ A B.
Derive Signature for deep_type_ctor_agree.

(** A product whose codomain normalizes to an outward lift (a lift from a
    propositional sort to a sort that is not) is convertible to a lift of a
    product by [conv_prod_up_out], so the two have different head
    constructors.  [out_head_normal] excludes such products: the type is not
    a product, or some deep normal form of it at a sort is not an outward
    lift ([nf_prod] moves the lift of the codomain to the root). *)
Definition is_prod (T : term) : bool :=
  match T with tProd _ _ _ _ _ => true | _ => false end.

Definition out_head_normal {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ (A : term) : Type :=
  (is_prod A = false) +
  (∑ n s nS S, deep_normal Σ Γ A n (tSort s) nS S × (nf_out n = false)).

(** Related sorted weak-head normal types have constructor agreement, when
    neither is a product whose lift moves out (statement W2). *)
Definition DeepTypeCtorInjStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ  A B s s' S,
    whnf Σ Γ A -> whnf Σ Γ B ->
    out_head_normal Σ Γ A -> out_head_normal Σ Γ B ->
    Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ B : tSort s' ->
    Σ ⨾ Γ ⊢ A ≡ B : tSort S ->
    deep_type_ctor_agree Σ Γ  A B.

(** The mixed agreement: a product whose codomain is an outward lift, against
    a lift of a product with a propositional codomain. *)
Definition prod_up_agree {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ (A B : term) : Type :=
  ∑ na sA sB A0 Bc na' sA' p pB S' A0' Q',
    (A = tProd na sA sB A0 Bc) ×
    (B = tUp p S' (tProd na' sA' pB A0' Q')) ×
    (Sort.is_propositional p = true) ×
    (Sort.is_propositional pB = true) ×
    (Sort.is_propositional sB = false) ×
    eq_binder_annot na na' ×
    (relevance_of_sort sA = relevance_of_sort sA') × wf_sort Σ sA' ×
    Chain Σ Γ A0 A0' × Chain Σ (Γ ,, vass na sA A0) Bc Q'.

(** Convertible neutrals have equal certified forms when both inferred
    type sorts are relevant. The derivations may use different types.
    Relevance is read from their stored sorts; proof neutrals are excluded. *)
Definition DeepNeutralInjStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ x y T n m Tx Ty sx sy,
    whne Σ Γ x -> whne Σ Γ y ->
    Σ ⨾ Γ ⊢ x ≡ y : T ->
    deep_neutral Σ Γ x n Tx sx ->
    deep_neutral Σ Γ y m Ty sy ->
    isSortRel sx Relevant -> isSortRel sy Relevant ->
    normal_form_eqb Σ n m = true.

(** Predicate and block agreement for neutral matches and fixpoints.  A
    match may store its return at a lifted sort ([conv_case_up]) and a
    block its types ([conv_fix_up], [conv_cofix_up]), so these compare the
    sorts by relevance and the returns and types by a [Chain], as [dna_app]
    compares the stored domains and codomains (TO_REVIEW note 37).  The other
    components keep the comparisons of [conv_predicate] and
    [conv_mfixpoint]. *)
Definition chain_predicate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ (p p' : predicate term) ptel :=
  conv_ctx_inst (fun Δ t u A => convSpec0 typing Σ Δ  t u A)
    Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices)) ptel ×
  Box (cmp_universe_instance (eq_universe Σ ) p.(puinst) p'.(puinst)) ×
  eq_context_upto_names p.(pcontext) p'.(pcontext) ×
  Chain Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn).

Definition chain_mfixpoint {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ (mfix mfix' : mfixpoint) :=
  All2 (fun d d' =>
    Chain Σ Γ d.(dtype) d'.(dtype) ×
    convSpec0 typing Σ (Γ ,,, fix_context mfix)  d.(dbody) d'.(dbody)
      (lift0 #|fix_context mfix| d.(dtype)) ×
    Box (d.(rarg) = d'.(rarg)) ×
    Box (eq_binder_annot d.(dname) d'.(dname)) ×
    Box (relevance_of_sort d.(dsort) = relevance_of_sort d'.(dsort))
  ) mfix mfix'.

(** Declarative injectivity for neutral applications compared at a universe.
    Both heads are ordinary neutral heads, rather than stuck fixpoint spines.
    The inferred product on the left supplies the types of the components.
    Arguments may inhabit SProp; conversion of proofs remains admissible. *)
Definition NeutralAppInjStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ na na' sa sa' sb sb' A A' B B' f g a b r,
    isFixApp f = false -> isFixApp g = false ->
    whne Σ Γ (tApp na sa sb A B f a) ->
    whne Σ Γ (tApp na' sa' sb' A' B' g b) ->
    Σ ⨾ Γ ⊢
      tApp na sa sb A B f a ≡ tApp na' sa' sb' A' B' g b : tSort r ->
    Σ ⨾ Γ ⊢ f ≡ g : tProd na sa sb A B ×
    Σ ⨾ Γ ⊢ a ≡ b : A.

(** Retyping of the quotient reducts.  [conv_quot_lift] and [conv_quot_ind]
    carry the reduct's typing as a premise, and the computational relation,
    whose step rules carry no typing, has to recover it from the redex's: the
    matched node is typed at a [Quot] application that the [Quot.mk] node's
    own type is convertible to, and reading the element's type off that
    conversion is the injectivity of the neutral [Quot] spine,
    [NeutralAppInjStatement], instantiated at the schema.  Stated once here in the form
    the residuals of [PCUICComputationalNormalSound] ask for; its reduction to
    [NeutralAppInjStatement] is open, see [TO_REVIEW.md]. *)
Definition QuotReductRetyping {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  (forall Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B T,
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    Σ ⨾ Γ ⊢ mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6] : T ->
    Σ ⨾ Γ ⊢ tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg) : T)
  × (forall Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B T,
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    principal_annotsb decl'.(cst_type)@[u'] [mk1; mk2; mk3] = true ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    Σ ⨾ Γ ⊢ mkApps (tConst ind u) [n1; n2; n3; n4; n5] : T ->
    Σ ⨾ Γ ⊢ tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg) : T).

(** Positive types exclude function and record eta, and exclude proof
    irrelevance. A universe is positive, including the universe of SProp. *)
Inductive declarative_positive_type {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : term -> Type :=
| dpt_sort s : declarative_positive_type Σ Γ (tSort s)
| dpt_ind i u args mdecl idecl :
    declared_inductive Σ i mdecl idecl ->
    eta_record idecl = false ->
    isSortRel (idecl.(ind_sort)@[u]) Relevant ->
    declarative_positive_type Σ Γ (tInd i u args)
| dpt_neutral A s :
    whne Σ Γ A -> typing Σ Γ A (tSort s) ->
    isSortRel s Relevant -> declarative_positive_type Σ Γ A.
Derive Signature for declarative_positive_type.

(** Source-level head agreement. Applications and projections compare their
    neutral heads recursively; other components use declarative conversion.
    No normalization certificate or boolean normal-form comparison occurs in
    this relation. Applications include stuck
    fixpoint and cofixpoint spines, whose bare heads are covered by
    [dna_fix] and [dna_cofix]. *)
Inductive declarative_neutral_agree {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : term -> term -> Type :=
| dna_rel i : declarative_neutral_agree Σ Γ (tRel i) (tRel i)
| dna_const c u u' :
    cmp_universe_instance (eq_universe Σ ) u u' ->
    declarative_neutral_agree Σ Γ (tConst c u) (tConst c u')
| dna_app na na' sa sa' sb sb' A A' B B' f g a b :
    eq_binder_annot na na' ->
    (* The domains, like the codomains, are compared up to lifts: a product
       with a lifted domain converts with one without ([conv_up_dom]), so a
       head may be stored at either (TO_REVIEW note 37). *)
    relevance_of_sort sa = relevance_of_sort sa' ->
    (* The codomain sorts agree by relevance only and the codomains are
       related by a chain under the left binder: a head may be stored at a
       product whose codomain is lifted (TO_REVIEW 1.12, note 18 (b)). *)
    relevance_of_sort sb = relevance_of_sort sb' ->
    Chain Σ Γ A A' ->
    Chain Σ (Γ ,, vass na sa A) B B' ->
    convSpec0 typing Σ Γ  f g (tProd na sa sb A B) ->
    convSpec0 typing Σ Γ  a b A ->
    declarative_neutral_agree Σ Γ f g ->
    declarative_neutral_agree Σ Γ
      (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b)
| dna_case ci p p' c c' brs brs' typs indices mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    relevance_of_sort p.(psort) = relevance_of_sort p'.(psort) ->
    chain_predicate Σ Γ p p' (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
    convSpec0 typing Σ Γ  c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    conv_branches (fun Δ t u A => convSpec0 typing Σ Δ  t u A)
      Γ p brs brs' typs ->
    declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci p' c' brs')
| dna_proj p u u' args args' s s' c c' mdecl idecl cdecl pdecl :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    eq_sort Σ  s s' ->
    cmp_universe_instance (eq_universe Σ ) u u' ->
    conv_ctx_inst (fun Δ t u A => convSpec0 typing Σ Δ  t u A)
      Γ args args' (List.rev (subst_instance u (ind_params mdecl : context))) ->
    convSpec0 typing Σ Γ  c c' (tInd p.(proj_ind) u args) ->
    declarative_neutral_agree Σ Γ c c' ->
    declarative_neutral_agree Σ Γ
      (tProj p u args s c) (tProj p u' args' s' c')
| dna_fix mfix mfix' idx :
    chain_mfixpoint Σ Γ mfix mfix' ->
    declarative_neutral_agree Σ Γ (tFix mfix idx) (tFix mfix' idx)
| dna_cofix mfix mfix' idx :
    chain_mfixpoint Σ Γ mfix mfix' ->
    declarative_neutral_agree Σ Γ (tCoFix mfix idx) (tCoFix mfix' idx)
| dna_prim p p' :
    conv_prims (fun Δ t u A => convSpec0 typing Σ Δ  t u A)
      (eq_universe Σ ) Γ p p' ->
    declarative_neutral_agree Σ Γ (tPrim p) (tPrim p').
Derive Signature for declarative_neutral_agree.

(** Opaque heads include weak-head neutrals and cofixpoint spines. CoFix
    belongs here for comparison even though it is a value in normalization. *)
Inductive declarative_opaque_head {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : term -> Type :=
| doh_neutral t : whne Σ Γ t -> declarative_opaque_head Σ Γ t
| doh_cofix defs idx args :
    declarative_opaque_head Σ Γ (mkApps (tCoFix defs idx) args)
| doh_prim p : declarative_opaque_head Σ Γ (tPrim p).

(** Declarative head injectivity and no-confusion at positive result types.
    The domain includes opaque cofixpoint heads as well as neutrals. This
    hypothesis supplies cofixpoint block and spine injectivity; it does not
    assert any equality of computed normal forms. *)
Definition DeclarativeNeutralInjectivity {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ x y T,
    declarative_positive_type Σ Γ T ->
    declarative_opaque_head Σ Γ x -> declarative_opaque_head Σ Γ y ->
    Σ ⨾ Γ ⊢ x ≡ y : T ->
    declarative_neutral_agree Σ Γ x y.

(** Restriction of opaque-head injectivity to computational neutrals. *)
Lemma declarative_neutral_injectivity {cf : checker_flags} {gc : GuardChecker}
    {Σ} (opaqueInjective : DeclarativeNeutralInjectivity Σ) Γ x y T :
  declarative_positive_type Σ Γ T ->
  whne Σ Γ x -> whne Σ Γ y ->
  Σ ⨾ Γ ⊢ x ≡ y : T ->
  declarative_neutral_agree Σ Γ x y.
Proof.
  intros positive neutral neutral' converted.
  exact (opaqueInjective Γ x y T positive
    (doh_neutral Σ Γ x neutral) (doh_neutral Σ Γ y neutral') converted).
Qed.

Lemma declarative_neutral_rel_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ i y} :
  declarative_neutral_agree Σ Γ (tRel i) y -> y = tRel i.
Proof. intro h. dependent destruction h. reflexivity. Qed.

Lemma declarative_neutral_const_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ c u y} :
  declarative_neutral_agree Σ Γ (tConst c u) y ->
  ∑ u', (y = tConst c u') ×
    cmp_universe_instance (eq_universe Σ ) u u'.
Proof. intro h. dependent destruction h. exists u'. split; [reflexivity|assumption]. Qed.

Lemma declarative_neutral_app_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ na sa sb A B f a y} :
  declarative_neutral_agree Σ Γ (tApp na sa sb A B f a) y ->
  ∑ na' sa' sb' A' B' g b,
    (y = tApp na' sa' sb' A' B' g b) ×
    eq_binder_annot na na' ×
    relevance_of_sort sa = relevance_of_sort sa' ×
    relevance_of_sort sb = relevance_of_sort sb' ×
    Chain Σ Γ A A' ×
    Chain Σ (Γ ,, vass na sa A) B B' ×
    Σ ⨾ Γ ⊢ f ≡ g : tProd na sa sb A B ×
    Σ ⨾ Γ ⊢ a ≡ b : A ×
    declarative_neutral_agree Σ Γ f g.
Proof.
  intro h. dependent destruction h.
  exists na', sa', sb', A', B', g, b.
  repeat first [assumption | reflexivity | split].
Qed.

(** Distinct neutral node constructors cannot agree. *)
Definition declarative_neutral_head (t : term) : nat :=
  match t with
  | tRel _ => 1
  | tConst _ _ => 2
  | tApp _ _ _ _ _ _ _ => 3
  | tCase _ _ _ _ => 4
  | tProj _ _ _ _ _ => 5
  | tFix _ _ => 6
  | tCoFix _ _ => 7
  | _ => 0
  end.

Lemma declarative_neutral_head_agreement {cf : checker_flags} {gc : GuardChecker} {Σ Γ x y} :
  declarative_neutral_agree Σ Γ x y ->
  declarative_neutral_head x = declarative_neutral_head y.
Proof. intro h. destruct h; reflexivity. Qed.

(** Recursive application head agreement also distinguishes ordinary
    applications from stuck fixpoint spines. *)
Lemma declarative_neutral_fix_head_agreement {cf : checker_flags} {gc : GuardChecker} {Σ Γ x y} :
  declarative_neutral_agree Σ Γ x y -> isFixApp x = isFixApp y.
Proof.
  intro h. induction h; try reflexivity.
  unfold isFixApp, head, decompose_app in *.
  cbn [decompose_app_rec]. rewrite !fst_decompose_app_rec. exact IHh.
Qed.

Lemma declarative_neutral_proj_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ p u args s c y} :
  declarative_neutral_agree Σ Γ (tProj p u args s c) y ->
  ∑ u' args' s' c' mdecl idecl cdecl pdecl,
    (y = tProj p u' args' s' c') ×
    declared_projection Σ p mdecl idecl cdecl pdecl ×
    eq_sort Σ  s s' ×
    cmp_universe_instance (eq_universe Σ ) u u' ×
    conv_ctx_inst (fun Δ t v A => Σ ⨾ Δ ⊢ t ≡ v : A)
      Γ args args' (List.rev (ind_params mdecl : context)@[u]) ×
    Σ ⨾ Γ ⊢ c ≡ c' : tInd p.(proj_ind) u args.
Proof.
  intro h. dependent destruction h.
  exists u', args', s', c', mdecl, idecl, cdecl, pdecl.
  repeat first [assumption | reflexivity | split].
Qed.

(** Projection head agreement recurses through the neutral scrutinee,
    including when its record type admits eta expansion. *)
Lemma declarative_neutral_proj_head_agreement {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ p u u' args args' s s' c c'} :
  declarative_neutral_agree Σ Γ
    (tProj p u args s c) (tProj p u' args' s' c') ->
  declarative_neutral_agree Σ Γ c c'.
Proof. intro agreement. dependent destruction agreement. assumption. Qed.

Lemma declarative_neutral_case_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ ci p c brs y} :
  declarative_neutral_agree Σ Γ (tCase ci p c brs) y ->
  ∑ p' c' brs' typs indices mdecl idecl,
    (y = tCase ci p' c' brs') ×
    declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    relevance_of_sort p.(psort) = relevance_of_sort p'.(psort) ×
    chain_predicate Σ Γ p p' (List.rev (ind_telescope mdecl idecl p.(puinst))) ×
    Σ ⨾ Γ ⊢ c ≡ c' :
      tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ×
    conv_branches (fun Δ t v A => Σ ⨾ Δ ⊢ t ≡ v : A)
      Γ p brs brs' typs.
Proof.
  intro h. dependent destruction h.
  exists p', c', brs', typs, indices, mdecl, idecl.
  repeat first [assumption | reflexivity | split].
Qed.

Lemma declarative_neutral_fix_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ mfix idx y} :
  declarative_neutral_agree Σ Γ (tFix mfix idx) y ->
  ∑ mfix', (y = tFix mfix' idx) ×
    chain_mfixpoint Σ Γ mfix mfix'.
Proof.
  intro h. dependent destruction h.
  exists mfix'. split; [reflexivity|assumption].
Qed.

(** Cofixpoint agreement fixes the selected definition and compares the
    recursive block in the left context. *)
Lemma declarative_neutral_cofix_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ mfix idx y} :
  declarative_neutral_agree Σ Γ (tCoFix mfix idx) y ->
  ∑ mfix', (y = tCoFix mfix' idx) ×
    chain_mfixpoint Σ Γ mfix mfix'.
Proof.
  intro h. dependent destruction h.
  exists mfix'. split; [reflexivity|assumption].
Qed.

Lemma declarative_neutral_prim_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ p y} :
  declarative_neutral_agree Σ Γ (tPrim p) y ->
  ∑ p', (y = tPrim p') ×
    conv_prims (fun Δ t v A => Σ ⨾ Δ ⊢ t ≡ v : A)
      (eq_universe Σ ) Γ p p'.
Proof.
  intro h. dependent destruction h.
  exists p'. split; [reflexivity|assumption].
Qed.

Lemma declarative_neutral_injectivity_no_confusion {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ x y T} (injective : DeclarativeNeutralInjectivity Σ) :
  declarative_positive_type Σ Γ T ->
  whne Σ Γ x -> whne Σ Γ y ->
  Σ ⨾ Γ ⊢ x ≡ y : T ->
  declarative_neutral_head x = declarative_neutral_head y.
Proof.
  intros positive neutral neutral' converted.
  exact (declarative_neutral_head_agreement
    (declarative_neutral_injectivity injective Γ x y T positive neutral neutral' converted)).
Qed.

Lemma declarative_neutral_injectivity_application {cf : checker_flags} {gc : GuardChecker} Σ :
  DeclarativeNeutralInjectivity Σ -> NeutralAppInjStatement Σ.
Proof.
  intros injective Γ na na' sa sa' sb sb' A A' B B' f g a b r
    ordinary ordinary' neutral neutral' converted.
  pose proof (declarative_neutral_injectivity injective Γ _ _ (tSort r) (dpt_sort Σ Γ r)
    neutral neutral' converted) as agreement.
  dependent destruction agreement. split; assumption.
Qed.

(** Certified comparison of neutral application nodes at a universe.
    The two inferred types may differ, and both stored type sorts must be
    relevant. The comparison includes the heads, annotations, and argument
    forms, allowing a fresh neutral function to observe normalized arguments. *)
Definition CertifiedNeutralAppComparisonStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ x y r n m Tx Ty sx sy,
    isApp x = true -> isApp y = true ->
    whne Σ Γ x -> whne Σ Γ y ->
    Σ ⨾ Γ ⊢ x ≡ y : tSort r ->
    deep_neutral Σ Γ x n Tx sx ->
    deep_neutral Σ Γ y m Ty sy ->
    isSortRel sx Relevant -> isSortRel sy Relevant ->
    normal_form_eqb Σ n m = true.

Definition CertifiedNeutralAppComparison {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type :=
  CertifiedNeutralAppComparisonStatement Σ.

Lemma deep_whne_not_sort {cf : checker_flags} {gc : GuardChecker} Σ Γ s :
  whne Σ Γ (tSort s) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_product {cf : checker_flags} {gc : GuardChecker} Σ Γ na sA sB A B :
  whne Σ Γ (tProd na sA sB A B) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_ind {cf : checker_flags} {gc : GuardChecker} Σ Γ i u args :
  whne Σ Γ (tInd i u args) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_up {cf : checker_flags} {gc : GuardChecker} Σ Γ s s' A :
  whne Σ Γ (tUp s s' A) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_sort_agreement {cf : checker_flags} {gc : GuardChecker} {Σ Γ  s s'} :
  deep_type_ctor_agree Σ Γ  (tSort s) (tSort s') ->
  eq_sort Σ  s s'.
Proof.
  intro h. dependent destruction h.
  - assumption.
  - exfalso. now eapply deep_whne_not_sort.
  - match goal with H : lift_pair _ _ _ _ |- _ => dependent destruction H end.
Qed.

Lemma deep_product_agreement {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ  na na' sA sA' sB sB' A A' B B'} :
  deep_type_ctor_agree Σ Γ
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') ->
  eq_binder_annot na na' ×
    relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
    relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
    Chain Σ Γ A A' ×
    Chain  Σ (Γ ,, vass na sA A) B B'.
Proof.
  intro h. dependent destruction h.
  - repeat first [assumption | split].
  - exfalso. now eapply deep_whne_not_product.
  - match goal with H : lift_pair _ _ _ _ |- _ => dependent destruction H end.
Qed.

Lemma deep_product_agreement_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ  na sA sB A B Y} :
  deep_type_ctor_agree Σ Γ  (tProd na sA sB A B) Y ->
  ∑ na' sA' sB' A' B',
    (Y = tProd na' sA' sB' A' B') × eq_binder_annot na na' ×
      relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
      relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
      Chain Σ Γ A A' ×
      Chain  Σ (Γ ,, vass na sA A) B B'.
Proof.
  intro h. dependent destruction h.
  - exists na', sA', sB', A', B'.
    repeat first [assumption | split; try reflexivity].
  - exfalso. now eapply deep_whne_not_product.
  - match goal with H : lift_pair _ _ _ _ |- _ => dependent destruction H end.
Qed.

(** What an applied inductive agrees with: either the node of [dtca_Ind],
    or, for a block with a variance, a node at another instance, possibly
    under one stuck lift ([dtca_Ind_irr]). *)
Definition ind_agreement_eq {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ i u args Y : Type :=
  ∑ u' args' mdecl idecl,
    (Y = tInd i u' args') × declared_inductive Σ i mdecl idecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance (eq_universe Σ ) u u' ×
      conv_ctx_inst (fun Δ t v A => Σ ⨾ Δ ⊢ t ≡ v : A)
        Γ args args' (List.rev (ind_telescope mdecl idecl u)).

Definition ind_agreement_irr {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ i u args Y : Type :=
  ∑ u' args' mdecl idecl v,
    declared_inductive Σ i mdecl idecl ×
      (ind_var i mdecl idecl = Some v) ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance_variance (eq_universe Σ) v u u' ×
      ind_args_chain Σ Γ mdecl idecl u u' args args' ×
      ((Y = tInd i u' args') +
       (∑ sb s', Y = tUp sb s' (tInd i u' args'))).

Lemma deep_ind_agreement_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ  i u args Y} :
  deep_type_ctor_agree Σ Γ  (tInd i u args) Y ->
  ind_agreement_eq Σ Γ i u args Y + ind_agreement_irr Σ Γ i u args Y.
Proof.
  intro h. dependent destruction h.
  - left. exists u', args', mdecl, idecl.
    exact (eq_refl, (d, (c, (c0, (c1, c2))))).
  - exfalso. now eapply deep_whne_not_ind.
  - right. dependent destruction l.
    + exists u', args', mdecl, idecl, v.
      refine (_, (_, (_, (_, (_, (_, inl eq_refl)))))); assumption.
    + exists u', args', mdecl, idecl, v.
      refine (_, (_, (_, (_, (_, (_, inr _)))))); try assumption.
      exists sb, s'. reflexivity.
Qed.

Lemma inj_eq_sort_kind {cf : checker_flags} (Σ : global_env_ext) {s s'} :
  eq_sort Σ s s' -> Sort.is_propositional s = Sort.is_propositional s'.
Proof.
  destruct s, s'; cbn; intro h; try reflexivity; try contradiction; discriminate.
Qed.

Lemma inj_kind_product (a b : sort) :
  Sort.is_propositional (Sort.sort_of_product a b) = Sort.is_propositional b.
Proof. destruct a, b; reflexivity. Qed.

Lemma inj_sop_prop (a p : sort) :
  Sort.is_propositional p = true -> Sort.sort_of_product a p = p.
Proof. destruct p; try discriminate; reflexivity. Qed.

Lemma inj_not_prop_relevant (s : sort) :
  Sort.is_propositional s = false -> relevance_of_sort s = Relevant.
Proof. destruct s; try discriminate; reflexivity. Qed.

Lemma inj_leq_prop_product φ (p sA sB : sort) :
  Sort.is_propositional p = true -> Sort.is_propositional sB = false ->
  leq_sort φ p sB -> leq_sort φ p (Sort.sort_of_product sA sB).
Proof.
  destruct p, sB, sA; intros hp hs hl; try discriminate; try exact hl; exact I.
Qed.

Section TypeCtorInjectivityConsequences.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : wf Σ) (hNorm : DeepNormalizationIn Σ).
Context (hInj : DeepTypeCtorInjStatement Σ).

Local Abbreviation conv Γ t u A := (convSpec0 typing Σ Γ t u A).
Local Abbreviation sop := Sort.sort_of_product.
Local Abbreviation is_prop := Sort.is_propositional.

Lemma inj_retype {Γ t u A B} :
  conv Γ t u A -> Σ ⨾ Γ ⊢ t : B -> conv Γ t u B.
Proof.
  intros h ht.
  exact (conversion_along_conv_path Γ t u A B
    (typing_unique_path wfΣ Γ t A B (conv_typing wfΣ _ _ _ _ h).1 ht) h).
Qed.

Lemma inj_trans {Γ X Y Z A B} :
  conv Γ X Y A -> conv Γ Y Z B -> conv Γ X Z A.
Proof.
  intros h1 h2. pose proof (conv_typing wfΣ _ _ _ _ h1) as [hX hY].
  eapply conv_Trans; [exact (typing_closed_context hX)|exact h1|].
  exact (inj_retype h2 hY).
Qed.

Lemma inj_sym {Γ X Y A} : conv Γ X Y A -> conv Γ Y X A.
Proof. exact (conv_Sym typing Σ Γ X Y A). Qed.

Lemma inj_step_not_value_former Γ t u :
  whred1 Σ Γ t u -> value_former t = false.
Proof.
  intro h. depelim h; try reflexivity; apply value_former_mkApps_fix.
Qed.

Lemma inj_red_from_value {Γ t X} :
  whred Σ Γ t X -> value_former t = true -> X = t.
Proof.
  intros h hv. depelim h; [reflexivity|]. exfalso.
  match goal with H : certified_derivation Σ (nj_step _ _ _) |- _ =>
    pose proof (inj_step_not_value_former _ _ _ H) as hv' end.
  congruence.
Qed.

Lemma inj_neutral_not_prod {Γ na sA sB A B n T s} :
  certified_derivation Σ (nj_neutral Γ (tProd na sA sB A B) n T s) -> False.
Proof.
  intro h. dependent induction h.
  all: try solve [eauto].
  all: match goal with
    | H : _ = mkApps _ _ |- _ =>
      destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
    | H : mkApps _ _ = _ |- _ =>
      destruct (mkApps_nisApp H eq_refl) as [ehead _]; discriminate ehead
    end.
Qed.

Lemma whnf_up_body {Γ s s' P} : whnf Σ Γ (tUp s s' P) -> whnf Σ Γ P.
Proof.
  intro h. dependent destruction h.
  all: try solve [exfalso; eapply deep_whne_not_up; eassumption].
  all: try solve [eapply dn_whnf_ne; eassumption].
  all: try solve [apply dn_whnf_ind | apply dn_whnf_sort | apply dn_whnf_prod].
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

(** ** The witness of an outward form

    A type whose form is an outward lift is convertible to a lift, from a
    propositional sort to its own sort, of a type at that propositional
    sort. *)
Definition out_wit Γ T s : Type :=
  ∑ p Q, (is_prop p = true) × (is_prop s = false) ×
    leq_sort (global_ext_constraints Σ) p s ×
    (Σ ⨾ Γ ⊢ Q : tSort p) × conv Γ T (tUp p s Q) (tSort s).

Lemma out_wit_of_lift {Γ T p S0 S Q} :
  Σ ⨾ Γ ⊢ T : tSort S -> eq_sort Σ S S0 ->
  is_prop p = true -> is_prop S0 = false ->
  leq_sort (global_ext_constraints Σ) p S0 ->
  Σ ⨾ Γ ⊢ Q : tSort p ->
  conv Γ T (tUp p S0 Q) (tSort S0) -> out_wit Γ T S.
Proof.
  intros hT e hp hs hl hQ hc. exists p, Q.
  pose proof (conv_typing wfΣ _ _ _ _ hc) as [_ hU].
  assert (hl' : leq_sort (global_ext_constraints Σ) p S).
  { etransitivity; [exact hl|]. apply eq_leq_sort. symmetry. exact e. }
  refine (hp, (_, (hl', (hQ, _)))).
  - rewrite (inj_eq_sort_kind Σ e). exact hs.
  - eapply inj_retype; [|exact hT]. eapply inj_trans; [exact hc|].
    eapply conv_Up.
    + exact (typing_wf_sort wfΣ hQ).
    + exact (typing_wf_sort wfΣ hU).
    + exact (typing_wf_sort wfΣ hQ).
    + exact (typing_wf_sort wfΣ hT).
    + reflexivity.
    + symmetry. exact e.
    + exact hl.
    + exact hl'.
    + apply conv_Refl. exact hQ.
Qed.

(** The outward rule under a conversion of the codomain. *)
Lemma prod_move {Γ na sA sB A B p Q U} :
  Σ ⨾ Γ ⊢ tProd na sA sB A B : U ->
  Σ ⨾ Γ ⊢ A : tSort sA ->
  is_prop p = true -> is_prop sB = false ->
  leq_sort (global_ext_constraints Σ) p sB ->
  Σ ⨾ Γ ,, vass na sA A ⊢ Q : tSort p ->
  conv (Γ ,, vass na sA A) B (tUp p sB Q) (tSort sB) ->
  conv Γ (tProd na sA sB A B)
    (tUp p (sop sA sB) (tProd na sA p A Q)) (tSort (sop sA sB)).
Proof.
  intros hP hA hp hs hl hQ hc.
  pose proof (annotated_prod_decl hP) as hj.
  pose proof (conv_typing wfΣ _ _ _ _ hc) as [hB hU].
  eapply inj_trans.
  - eapply conv_Prod; [reflexivity|reflexivity|exact (typing_wf_sort wfΣ hA)
      |reflexivity|exact (typing_wf_sort wfΣ hB)|exact hj
      |apply conv_Refl; exact hA|exact hc].
  - apply conv_prod_up_out; try assumption.
    exact (typing_wf_sort wfΣ hB).
Qed.

Definition out_pred j : Type :=
  match j with
  | nj_type Γ T n s | nj_type_whnf Γ T n s => nf_out n = true -> out_wit Γ T s
  | nj_neutral Γ t n A s => nf_out n = false
  | _ => unit
  end.

Lemma out_witness_gen j (h : certified_derivation Σ j) : out_pred j.
Proof.
  induction h; cbn [out_pred] in *; try exact tt; try reflexivity;
    try (intros eo; discriminate eo); try assumption;
    try (intros eo; congruence).
  - (* dn_type_red *)
    intros eo.
    match goal with IH : _ -> out_wit _ _ _ |- _ =>
      destruct (IH eo) as (p & Q & hp & hs & hl & hQ & hc) end.
    match goal with H : certified_derivation _ (nj_red_type _ _ _ _) |- _ =>
      inversion H; subst end.
    exists p, Q. refine (hp, (hs, (hl, (hQ, _)))).
    eapply inj_trans; eassumption.
  - (* dn_type_prod *)
    intros eo. apply nf_out_nf_prod in eo as [eB hk].
    match goal with IH : nf_out nB = true -> _ |- _ =>
      destruct (IH eB) as (p & Q & hp & hs & hl & hQ & hc) end.
    match goal with H : normal_sort_eqb _ _ _ = true |- _ =>
      apply normal_sort_eqb_spec in H; rename H into hS end.
    match goal with H : Σ ⨾ _ ⊢ tProd _ _ _ _ _ : _ |- _ => rename H into hP end.
    match goal with H : certified_derivation _ (nj_type _ A _ _) |- _ =>
      pose proof (deep_type_has_type _ _ _ _ _ H) as hA end.
    pose proof (prod_move hP hA hp hs hl hQ hc) as hm.
    pose proof (conv_typing wfΣ _ _ _ _ hm) as [_ hU].
    eapply (out_wit_of_lift hP hS hp hk
      (inj_leq_prop_product _ _ _ _ hp hs hl) _ hm).
    Unshelve.
    pose proof (type_Prod _ _ _ _ _ _ _ (annotated_prod_decl hP) hQ) as hPQ.
    rewrite (inj_sop_prop sA p hp) in hPQ. exact hPQ.
  - (* dn_type_up *)
    intros eo. apply nf_out_nf_up in eo as [hp hs].
    match goal with H : normal_sort_eqb _ _ _ = true |- _ =>
      apply normal_sort_eqb_spec in H; rename H into hS end.
    match goal with H : Σ ⨾ _ ⊢ tUp _ _ _ : _ |- _ => rename H into hT end.
    match goal with H : certified_derivation _ (nj_type_whnf _ _ _ _) |- _ =>
      pose proof (normal_derivation_type_sorting Σ _ H) as hA;
      cbn [normalization_type_sorting] in hA end.
    eapply (out_wit_of_lift hT hS hp hs); [eassumption|exact hA|].
    apply conv_Refl. eapply type_Up; eassumption.
Qed.

(** The witness, for a type and its form. *)
Lemma out_witness {Γ T n s} :
  deep_type Σ Γ T n s -> nf_out n = true -> out_wit Γ T s.
Proof. exact (out_witness_gen (nj_type Γ T n s)). Qed.

(** The witness with its derivation: the lifted type comes with a deep
    normalization at the form recorded under the outward lift.  This is the
    inversion of an outward form that soundness uses, where a type whose form
    is a lift used to be a lift syntactically. *)
Definition out_witd Γ T n s : Type :=
  ∑ p S nQ Q, (n = nfUp p S nQ) × eq_sort Σ s S ×
    (is_prop p = true) × (is_prop s = false) ×
    leq_sort (global_ext_constraints Σ) p s ×
    (Σ ⨾ Γ ⊢ Q : tSort p) × deep_type Σ Γ Q nQ p ×
    conv Γ T (tUp p s Q) (tSort s).

Lemma out_witd_of_lift {Γ T p S0 S Q} n S1 nQ :
  Σ ⨾ Γ ⊢ T : tSort S -> eq_sort Σ S S0 ->
  is_prop p = true -> is_prop S0 = false ->
  leq_sort (global_ext_constraints Σ) p S0 ->
  Σ ⨾ Γ ⊢ Q : tSort p ->
  conv Γ T (tUp p S0 Q) (tSort S0) ->
  n = nfUp p S1 nQ -> eq_sort Σ S S1 -> deep_type Σ Γ Q nQ p ->
  out_witd Γ T n S.
Proof.
  intros hT e hp hs hl hQ hc en eS1 dQ.
  destruct (out_wit_of_lift hT e hp hs hl hQ hc) as (p' & Q' & _ & hs' & _).
  exists p, S1, nQ, Q.
  pose proof (conv_typing wfΣ _ _ _ _ hc) as [_ hU].
  assert (hl' : leq_sort (global_ext_constraints Σ) p S).
  { etransitivity; [exact hl|]. apply eq_leq_sort. symmetry. exact e. }
  refine (en, (eS1, (hp, (hs', (hl', (hQ, (dQ, _))))))).
  eapply inj_retype; [|exact hT]. eapply inj_trans; [exact hc|].
  eapply conv_Up.
  + exact (typing_wf_sort wfΣ hQ).
  + exact (typing_wf_sort wfΣ hU).
  + exact (typing_wf_sort wfΣ hQ).
  + exact (typing_wf_sort wfΣ hT).
  + reflexivity.
  + symmetry. exact e.
  + exact hl.
  + exact hl'.
  + apply conv_Refl. exact hQ.
Qed.

Definition out_predd j : Type :=
  match j with
  | nj_type Γ T n s => nf_out n = true -> out_witd Γ T n s
  | nj_type_whnf Γ T n s => whnf Σ Γ T -> nf_out n = true -> out_witd Γ T n s
  | _ => unit
  end.

Lemma out_witness_d_gen j (h : certified_derivation Σ j) : out_predd j.
Proof.
  induction h; cbn [out_predd] in *; try exact tt;
    try (intros hw eo; discriminate eo).
  - (* dn_type_red *)
    intros eo.
    match goal with H : certified_derivation _ (nj_red_type _ _ _ _) |- _ =>
      inversion H; subst end.
    match goal with IH : whnf _ _ _ -> _ -> out_witd _ _ _ _ |- _ =>
      destruct (IH ltac:(eassumption) eo)
        as (p & S1 & nQ & Q & en & eS1 & hp & hs & hl & hQ & dQ & hc) end.
    exists p, S1, nQ, Q. refine (en, (eS1, (hp, (hs, (hl, (hQ, (dQ, _))))))).
    eapply inj_trans; eassumption.
  - (* dn_type_prod *)
    intros hw eo. pose proof eo as eo'.
    apply nf_out_nf_prod in eo as [eB hk].
    match goal with IH : nf_out nB = true -> _ |- _ =>
      destruct (IH eB) as (p & S1 & nQ & Q & en & _ & hp & hs & hl & hQ & dQ & hc) end.
    subst nB.
    match goal with H : normal_sort_eqb _ _ _ = true |- _ =>
      apply normal_sort_eqb_spec in H; rename H into hS end.
    match goal with H : Σ ⨾ _ ⊢ tProd _ _ _ _ _ : _ |- _ => rename H into hP end.
    match goal with H : certified_derivation _ (nj_type _ A _ _) |- _ =>
      pose proof (deep_type_has_type _ _ _ _ _ H) as hA; rename H into dA end.
    pose proof (prod_move hP hA hp hs hl hQ hc) as hm.
    pose proof (type_Prod _ _ _ _ _ _ _ (annotated_prod_decl hP) hQ) as hPQ.
    rewrite (inj_sop_prop sA p hp) in hPQ.
    assert (hnout : nf_out nQ = false).
    { destruct (nf_out nQ) eqn:eQ; [|reflexivity]. exfalso.
      destruct (out_witness dQ eQ) as (? & ? & _ & hs' & _). congruence. }
    eapply (out_witd_of_lift _ (sop sA sB) (nfProd na.(binder_relevance) sA p nA nQ)
      hP hS hp hk (inj_leq_prop_product _ _ _ _ hp hs hl) hPQ hm).
    + cbn [nf_out] in eB. cbn [nf_prod]. rewrite eB. reflexivity.
    + exact hS.
    + eapply dn_type_red.
      * apply dn_red_type; [exact hPQ|apply dn_red_refl|apply dn_whnf_prod
          |apply conv_Refl; exact hPQ].
      * rewrite <- (nf_prod_not_out na.(binder_relevance) sA p nA nQ hnout).
        eapply dn_type_prod; [exact hPQ| |exact dA|exact dQ].
        rewrite (inj_sop_prop sA p hp). apply normal_sort_eqb_refl.
  - (* dn_type_neutral *)
    intros hw eo. exfalso.
    match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (out_witness_gen _ H) as hf; cbn [out_pred] in hf end.
    congruence.
  - (* dn_type_up *)
    intros hw eo. pose proof eo as eo'. apply nf_out_nf_up in eo as [hp hs].
    match goal with H : normal_sort_eqb _ S _ = true |- _ =>
      apply normal_sort_eqb_spec in H; rename H into hS end.
    match goal with H : Σ ⨾ _ ⊢ tUp _ _ _ : _ |- _ => rename H into hT end.
    match goal with H : certified_derivation _ (nj_type_whnf _ _ _ _) |- _ =>
      pose proof (normal_derivation_type_sorting Σ _ H) as hA;
      cbn [normalization_type_sorting] in hA; rename H into dA end.
    eapply (out_witd_of_lift _ s' nA hT hS hp hs); [eassumption|exact hA| | |exact hS|].
    + apply conv_Refl. eapply type_Up; eassumption.
    + destruct (nf_up_shape s s' nA) as [e|(? & ? & ? & ? & _ & e)];
        [exact e|rewrite e in eo'; discriminate eo'].
    + eapply dn_type_red; [|exact dA].
      apply dn_red_type; [exact hA|apply dn_red_refl|exact (whnf_up_body hw)
        |apply conv_Refl; exact hA].
Qed.

(** A type whose form is an outward lift is convertible to that lift of a
    type normalized at the form under it. *)
Lemma out_witness_d {Γ T n s} :
  deep_type Σ Γ T n s -> nf_out n = true -> out_witd Γ T n s.
Proof. exact (out_witness_d_gen (nj_type Γ T n s)). Qed.

Lemma out_witness_d_whnf {Γ T n s} :
  deep_type_whnf Σ Γ T n s -> whnf Σ Γ T -> nf_out n = true -> out_witd Γ T n s.
Proof. exact (out_witness_d_gen (nj_type_whnf Γ T n s)). Qed.

(** A typed product, normalized as a term of its sort: the form is the
    [nf_prod] of the forms of its components, and the sort is the product
    sort. *)
Lemma prod_form {Γ na sA sB A B r} :
  Σ ⨾ Γ ⊢ tProd na sA sB A B : tSort r ->
  ∑ n nS U nA nB,
    deep_normal Σ Γ (tProd na sA sB A B) n (tSort r) nS U ×
    (n = nf_prod na.(binder_relevance) sA sB nA nB) ×
    eq_sort Σ r (sop sA sB) ×
    deep_type Σ Γ A nA sA × deep_type Σ (Γ ,, vass na sA A) B nB sB.
Proof.
  intro hZ.
  assert (hS : typing Σ Γ (tSort r) (tSort (Sort.super r))).
  { apply type_Sort; [exact (typing_wf_local hZ)|exact (typing_wf_sort wfΣ hZ)]. }
  destruct (deep_type_normalization_in hZ hS) as [nS [n hd]].
  exists n, nS, (Sort.super r).
  pose proof hd as hd0. unfold deep_normal in hd.
  destruct r; depelim hd.
  all: match goal with
       | H : certified_derivation Σ (nj_red_type _ (tSort _) _ _) |- _ =>
           depelim H
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_red _ (tSort _) _) |- _ =>
           pose proof (inj_red_from_value H eq_refl) as ->
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_red_term _ _ _ _ _) |- _ =>
           depelim H
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_red _ (tProd _ _ _ _ _) _) |- _ =>
           pose proof (inj_red_from_value H eq_refl) as ->
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_normal_whnf _ _ _ (tSort _) _ _) |- _ =>
           depelim H
       end.
  all: try solve [exfalso; eapply inj_neutral_not_prod; eassumption].
  all: try match goal with
    | H : _ = mkApps _ _ |- _ =>
      destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
    end.
  all: eexists _, _; refine (hd0, (eq_refl, (_, (_, _)))); try eassumption.
  all: match goal with H : normal_sort_eqb _ _ _ = true |- _ =>
         apply normal_sort_eqb_spec in H; exact H end.
Qed.

(** A type at a propositional sort is never a product whose lift moves out. *)
Lemma out_head_normal_prop {Γ T p} :
  Σ ⨾ Γ ⊢ T : tSort p -> is_prop p = true -> out_head_normal Σ Γ T.
Proof.
  intros hT hp. destruct T; try (left; reflexivity).
  destruct (prod_form hT) as (n & nS & U & nA & nB & hd & en & er & dA & dB).
  right. exists n, p, nS, U. split; [exact hd|].
  destruct (nf_out n) eqn:e; [|reflexivity]. exfalso.
  subst n. apply nf_out_nf_prod in e as [_ hk].
  rewrite (inj_eq_sort_kind Σ er) in hp. congruence.
Qed.

(** A product whose lift moves out, with the witness of its codomain. *)
Definition out_moved Γ (A : term) : Type :=
  ∑ na sA sB A0 Bc p Q,
    (A = tProd na sA sB A0 Bc) × (is_prop p = true) × (is_prop sB = false) ×
    leq_sort (global_ext_constraints Σ) p sB ×
    (Σ ⨾ Γ ⊢ A0 : tSort sA) ×
    (Σ ⨾ Γ ,, vass na sA A0 ⊢ Q : tSort p) ×
    conv (Γ ,, vass na sA A0) Bc (tUp p sB Q) (tSort sB) ×
    conv Γ A (tUp p (sop sA sB) (tProd na sA p A0 Q)) (tSort (sop sA sB)).

Lemma out_head_cases {Γ A r} :
  Σ ⨾ Γ ⊢ A : tSort r -> out_head_normal Σ Γ A + out_moved Γ A.
Proof.
  intro hA. destruct A; try (left; left; reflexivity).
  destruct (prod_form hA) as (n & nS & U & nA & nB & hd & en & er & dA & dB).
  destruct (nf_out n) eqn:e.
  - right. subst n. apply nf_out_nf_prod in e as [eB hk].
    destruct (out_witness dB eB) as (p & Q & hp & hs & hl & hQ & hc).
    pose proof (deep_type_has_type _ _ _ _ _ dA) as hA0.
    eexists _, _, _, _, _, p, Q.
    exact (eq_refl, (hp, (hs, (hl, (hA0, (hQ, (hc,
      prod_move hA hA0 hp hs hl hQ hc))))))).
  - left. right. exists n, r, nS, U. split; assumption.
Qed.

Lemma out_moved_whnf {Γ p sA sB na A0 Q} :
  is_prop p = true -> is_prop sB = false ->
  whnf Σ Γ (tUp p (sop sA sB) (tProd na sA p A0 Q)).
Proof.
  intros hp hs. apply dn_whnf_up_prod.
  - destruct (normal_sort_eqb Σ p (sop sA sB)) eqn:E; [|reflexivity].
    apply normal_sort_eqb_spec in E. apply (inj_eq_sort_kind Σ) in E.
    rewrite inj_kind_product in E. congruence.
  - rewrite inj_kind_product. congruence.
Qed.

Lemma deep_up_prod_agreement_left {Γ s s' na sA sB A B Y} :
  deep_type_ctor_agree Σ Γ (tUp s s' (tProd na sA sB A B)) Y ->
  ∑ t t' P, (Y = tUp t t' P) × eq_sort Σ s t × wf_sort Σ t ×
    eq_sort Σ s' t' × wf_sort Σ t' × sconv Σ Γ (tProd na sA sB A B) P s.
Proof.
  intro h. dependent destruction h.
  all: try solve [exfalso; eapply deep_whne_not_up; eassumption].
  all: try solve [eexists _, _, _; refine (eq_refl, (_, (_, (_, (_, _))))); eassumption].
  all: match goal with H : lift_pair _ _ _ _ |- _ => dependent destruction H end.
Qed.

(** Only the left type moved. *)
Lemma mixed_agree {Γ A B s' S} :
  whnf Σ Γ B -> out_moved Γ A -> out_head_normal Σ Γ B ->
  Σ ⨾ Γ ⊢ B : tSort s' -> conv Γ A B (tSort S) -> prod_up_agree Σ Γ A B.
Proof.
  intros wB (na & sA & sB & A0 & Bc & p & Q & eA & hp & hs & hl & hA0 & hQ & hcod & hmv)
    oB hB hc.
  subst A.
  pose proof (conv_typing wfΣ _ _ _ _ hmv) as [_ hAo].
  pose proof (conv_typing wfΣ _ _ _ _ hcod) as [hBc _].
  pose proof (inj_trans (inj_sym hmv) hc) as hco.
  pose proof (hInj Γ _ B _ s' _ (out_moved_whnf hp hs) wB (inl eq_refl) oB
    hAo hB hco) as ag.
  apply deep_up_prod_agreement_left in ag
    as (t & t' & P & eB & e1 & w1 & e2 & w2 & hP1 & hP2 & hPc).
  subst B.
  pose proof (whnf_up_body wB) as wP.
  pose proof (hInj Γ _ P p p p (dn_whnf_prod _ _ _ _ _ _ _) wP
    (out_head_normal_prop hP1 hp) (out_head_normal_prop hP2 hp)
    hP1 hP2 hPc) as ag2.
  apply deep_product_agreement_left in ag2
    as (na' & sA' & pB & A0' & Q' & eP & en & ra & wa & rb & wb & chA & chQ).
  subst P.
  destruct (prod_form hP2) as (n & nS & U & nA & nB & _ & _ & er & _ & _).
  exists na, sA, sB, A0, Bc, na', sA', t, pB, t', A0', Q'.
  refine (eq_refl, (eq_refl, (_, (_, (hs, (en, (ra, (wa, (chA, _))))))))).
  - rewrite <- (inj_eq_sort_kind Σ e1). exact hp.
  - rewrite <- (inj_kind_product sA' pB), <- (inj_eq_sort_kind Σ er). exact hp.
  - eapply chain_cons; [exists sB; exact hcod|].
    eapply chain_lower; [exact hQ|exact (typing_wf_sort wfΣ hBc)|exact hl|exact chQ].
Qed.

(** Both types moved. *)
Lemma both_agree {Γ A B S} :
  out_moved Γ A -> out_moved Γ B -> conv Γ A B (tSort S) ->
  deep_type_ctor_agree Σ Γ A B.
Proof.
  intros (na & sA & sB & A0 & Bc & p & Q & eA & hp & hs & hl & hA0 & hQ & hcod & hmv)
    (nb & sA2 & sB2 & B0 & Bc2 & p2 & Q2 & eB & hp2 & hs2 & hl2 & hB0 & hQ2 & hcod2 & hmv2)
    hc.
  subst A B.
  pose proof (conv_typing wfΣ _ _ _ _ hmv) as [_ hAo].
  pose proof (conv_typing wfΣ _ _ _ _ hmv2) as [_ hBo].
  pose proof (conv_typing wfΣ _ _ _ _ hcod) as [hBc _].
  pose proof (conv_typing wfΣ _ _ _ _ hcod2) as [hBc2 _].
  pose proof (inj_trans (inj_sym hmv) (inj_trans hc hmv2)) as hco.
  pose proof (hInj Γ _ _ _ _ _ (out_moved_whnf hp hs) (out_moved_whnf hp2 hs2)
    (inl eq_refl) (inl eq_refl) hAo hBo hco) as ag.
  apply deep_up_prod_agreement_left in ag
    as (t & t' & P & eP & e1 & w1 & e2 & w2 & hP1 & hP2 & hPc).
  injection eP as e1' e2' e3'. subst t t' P.
  pose proof (hInj Γ _ _ p p p (dn_whnf_prod _ _ _ _ _ _ _)
    (dn_whnf_prod _ _ _ _ _ _ _)
    (out_head_normal_prop hP1 hp) (out_head_normal_prop hP2 hp)
    hP1 hP2 hPc) as ag2.
  apply deep_product_agreement in ag2
    as (en & ra & wa & rb & wb & chA & chQ).
  pose proof (typing_wf_local hQ) as hw.
  pose proof (normal_swap_typing wfΣ (Θ := []) hw chA hQ2) as hQ2'.
  pose proof (normal_swap_conv wfΣ (Θ := []) hw chA hcod2) as hcod2'.
  apply dtca_Prod; [exact en|exact ra|exact wa| |exact (typing_wf_sort wfΣ hBc2)
    |exact chA|].
  - rewrite (inj_not_prop_relevant _ hs), (inj_not_prop_relevant _ hs2). reflexivity.
  - eapply chain_cons; [exists sB; exact hcod|].
    eapply chain_lower; [exact hQ|exact (typing_wf_sort wfΣ hBc)|exact hl|].
    eapply chain_trans; [exact chQ|].
    eapply chain_raise; [exact hQ2'|exact (typing_wf_sort wfΣ hBc2)|exact hl2|].
    eapply chain_cons; [exists sB2; exact (inj_sym hcod2')|].
    apply chain_nil.
Qed.

(** Theorem 3.1: constructor agreement for all weak-head normal types, with
    the mixed agreement when exactly one side is a product whose lift moves
    out. *)
Theorem type_ctor_inj_out Γ A B s s' S :
  whnf Σ Γ A -> whnf Σ Γ B ->
  Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ B : tSort s' ->
  Σ ⨾ Γ ⊢ A ≡ B : tSort S ->
  deep_type_ctor_agree Σ Γ A B + prod_up_agree Σ Γ A B + prod_up_agree Σ Γ B A.
Proof.
  intros wA wB hA hB hc.
  destruct (out_head_cases hA) as [oA|mA], (out_head_cases hB) as [oB|mB].
  - left; left. exact (hInj Γ A B s s' S wA wB oA oB hA hB hc).
  - right. exact (mixed_agree wA mB oA hA (inj_sym hc)).
  - left; right. exact (mixed_agree wB mA oB hB hc).
  - left; left. exact (both_agree mA mB hc).
Qed.

(** Corollary 3.2: a type that is neither a product nor a lift of a product
    has plain constructor agreement with every convertible type. *)
Definition prod_free_head (A : term) : bool :=
  match A with
  | tProd _ _ _ _ _ => false
  | tUp _ _ (tProd _ _ _ _ _) => false
  | _ => true
  end.

Corollary type_ctor_inj_prod_free Γ A B s s' S :
  prod_free_head A = true ->
  whnf Σ Γ A -> whnf Σ Γ B ->
  Σ ⨾ Γ ⊢ A : tSort s -> Σ ⨾ Γ ⊢ B : tSort s' ->
  Σ ⨾ Γ ⊢ A ≡ B : tSort S ->
  deep_type_ctor_agree Σ Γ A B.
Proof.
  intros hf wA wB hA hB hc.
  destruct (type_ctor_inj_out Γ A B s s' S wA wB hA hB hc) as [[ag|m]|m].
  - exact ag.
  - destruct m as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & e & _).
    subst A. discriminate hf.
  - destruct m as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & e & _).
    subst A. discriminate hf.
Qed.

Lemma type_ctor_inj_sort Γ  s s' r r' S :
  whnf Σ Γ (tSort s) -> whnf Σ Γ (tSort s') ->
  Σ ⨾ Γ ⊢ tSort s : tSort r ->
  Σ ⨾ Γ ⊢ tSort s' : tSort r' ->
  Σ ⨾ Γ ⊢ tSort s ≡ tSort s' : tSort S ->
  eq_sort Σ  s s'.
Proof.
  intros w w' ht ht' hc.
  exact (deep_sort_agreement
    (type_ctor_inj_prod_free Γ (tSort s) _ r r' S eq_refl w w' ht ht' hc)).
Qed.

Lemma type_ctor_inj_product_left Γ  na sA sB A B Y r r' S :
  whnf Σ Γ (tProd na sA sB A B) -> whnf Σ Γ Y ->
  Σ ⨾ Γ ⊢ tProd na sA sB A B : tSort r ->
  Σ ⨾ Γ ⊢ Y : tSort r' ->
  Σ ⨾ Γ ⊢ tProd na sA sB A B ≡ Y : tSort S ->
  (∑ na' sA' sB' A' B',
    (Y = tProd na' sA' sB' A' B') × eq_binder_annot na na' ×
      relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
      relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
      Chain Σ Γ A A' ×
      Chain  Σ (Γ ,, vass na sA A) B B') +
  prod_up_agree Σ Γ (tProd na sA sB A B) Y.
Proof.
  intros w w' ht ht' hc.
  destruct (type_ctor_inj_out Γ _ _ r r' S w w' ht ht' hc) as [[ag|m]|m].
  - left. exact (deep_product_agreement_left ag).
  - right. exact m.
  - destruct m as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & e & _).
    discriminate e.
Qed.

Lemma type_ctor_inj_ind_left Γ  i u args Y r r' S :
  whnf Σ Γ (tInd i u args) -> whnf Σ Γ Y ->
  Σ ⨾ Γ ⊢ tInd i u args : tSort r ->
  Σ ⨾ Γ ⊢ Y : tSort r' ->
  Σ ⨾ Γ ⊢ tInd i u args ≡ Y : tSort S ->
  ind_agreement_eq Σ Γ i u args Y + ind_agreement_irr Σ Γ i u args Y.
Proof.
  intros w w' ht ht' hc.
  exact (deep_ind_agreement_left
    (type_ctor_inj_prod_free Γ (tInd i u args) _ r r' S eq_refl w w' ht ht' hc)).
Qed.
(** Product injectivity compares binder annotations; the domain sorts
    agree in relevance and the domains are chain related ([conv_up_dom]);
    the codomain sorts agree in relevance and the codomains
    are chain related in the domain context. *)
Lemma type_ctor_inj_product_injective Γ na na' sA sA' sB sB' A A' B B' r r' S :
  Σ ⨾ Γ ⊢ tProd na sA sB A B : tSort r ->
  Σ ⨾ Γ ⊢ tProd na' sA' sB' A' B' : tSort r' ->
  Σ ⨾ Γ ⊢
    tProd na sA sB A B ≡ tProd na' sA' sB' A' B' : tSort S ->
  eq_binder_annot na na' ×
    relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
    relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
    Chain Σ Γ A A' ×
    Chain Σ (Γ ,, vass na sA A) B B'.
Proof.
  intros ht ht' hc.
  destruct (type_ctor_inj_product_left Γ na    sA sB A B
    (tProd na' sA' sB' A' B') r r' S
    (dn_whnf_prod _ _ _ _ _ _ _) (dn_whnf_prod _ _ _ _ _ _ _) ht ht' hc)
    as [[na0 [sA0 [sB0 [A0 [B0 [e [en [ca [wa [cb [wb [sa sb]]]]]]]]]]]]|m].
  - injection e as e1 e2 e3 e4 e5. subst na0 sA0 sB0 A0 B0.
    exact (en, (ca, (wa, (cb, (wb, (sa, id sb)))))).
  - destruct m as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & e & _).
    discriminate e.
Qed.

(** Inductive injectivity compares universe instances and argument lists
    along the declared telescope; for a block with a variance the instances
    may differ at the irrelevant positions and the arguments by lifts. *)
Definition ind_injective_eq Γ i u u' args args' : Type :=
  ∑ mdecl idecl,
    declared_inductive Σ i mdecl idecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance (eq_universe Σ ) u u' ×
      conv_ctx_inst (fun Δ t v A => Σ ⨾ Δ ⊢ t ≡ v : A)
        Γ args args' (List.rev (ind_telescope mdecl idecl u)).

Definition ind_injective_irr Γ i u u' args args' : Type :=
  ∑ mdecl idecl v,
    declared_inductive Σ i mdecl idecl ×
      (ind_var i mdecl idecl = Some v) ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance_variance (eq_universe Σ) v u u' ×
      ind_args_chain Σ Γ mdecl idecl u u' args args'.

Lemma type_ctor_inj_ind_injective Γ i u u' args args' r r' S :
  Σ ⨾ Γ ⊢ tInd i u args : tSort r ->
  Σ ⨾ Γ ⊢ tInd i u' args' : tSort r' ->
  Σ ⨾ Γ ⊢ tInd i u args ≡ tInd i u' args' : tSort S ->
  ind_injective_eq Γ i u u' args args' + ind_injective_irr Γ i u u' args args'.
Proof.
  intros ht ht' hc.
  destruct (type_ctor_inj_ind_left Γ i    u args (tInd i u' args') r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [[u0 [args0 [md [id [e [hd [cu [cu' [ce cw]]]]]]]]]
       |[u0 [args0 [md [id [v [hd [hv [cu [cu' [ce [ca [e|[sb [s' e]]]]]]]]]]]]]]].
  - injection e as e1 e2. subst u0 args0.
    left. exists md, id. exact (hd, (cu, (cu', (ce, cw)))).
  - injection e as e1 e2. subst u0 args0.
    right. exists md, id, v. exact (hd, (hv, (cu, (cu', (ce, ca))))).
  - discriminate e.
Qed.

(** [DeepTypeCtorInjStatement] separates products from applied inductives in both
    orientations. *)
Lemma type_ctor_inj_prod_not_ind Γ na sA sB A B i u l r r' S :
  Σ ⨾ Γ ⊢ tProd na sA sB A B : tSort r ->
  Σ ⨾ Γ ⊢ tInd i u l : tSort r' ->
  Σ ⨾ Γ ⊢ tProd na sA sB A B ≡ tInd i u l : tSort S ->
  False.
Proof.
  intros ht ht' hc.
  destruct (type_ctor_inj_product_left Γ na    sA sB A B (tInd i u l) r r' S
    (dn_whnf_prod _ _ _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [[na' [sA' [sB' [A' [B' [e _]]]]]]|m].
  - discriminate e.
  - destruct m as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & e & _).
    discriminate e.
Qed.

Lemma type_ctor_inj_ind_not_prod Γ i u l na sA sB A B r r' S :
  Σ ⨾ Γ ⊢ tInd i u l : tSort r ->
  Σ ⨾ Γ ⊢ tProd na sA sB A B : tSort r' ->
  Σ ⨾ Γ ⊢ tInd i u l ≡ tProd na sA sB A B : tSort S ->
  False.
Proof.
  intros ht ht' hc.
  destruct (type_ctor_inj_ind_left Γ i    u l (tProd na sA sB A B) r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_prod _ _ _ _ _ _ _) ht ht' hc)
    as [[u' [l' [md [id [e _]]]]]
       |[u' [l' [md [id [v [_ [_ [_ [_ [_ [_ [e|[sb [s' e]]]]]]]]]]]]]]];
    discriminate e.
Qed.

(** Convertible applied inductives have the same inductive identifier. *)
Lemma type_ctor_inj_ind_same Γ i j u u' l l' r r' S :
  Σ ⨾ Γ ⊢ tInd i u l : tSort r ->
  Σ ⨾ Γ ⊢ tInd j u' l' : tSort r' ->
  Σ ⨾ Γ ⊢ tInd i u l ≡ tInd j u' l' : tSort S ->
  i = j.
Proof.
  intros ht ht' hc.
  destruct (type_ctor_inj_ind_left Γ i    u l (tInd j u' l') r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [[u0 [l0 [md [id [e _]]]]]
       |[u0 [l0 [md [id [v [_ [_ [_ [_ [_ [_ [e|[sb [s' e]]]]]]]]]]]]]]].
  - now injection e as e1 e2.
  - now injection e as e1 e2.
  - discriminate e.
Qed.

End TypeCtorInjectivityConsequences.
