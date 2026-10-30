(* Distributed under the terms of the MIT license. *)
(** Quotient reducts keep the type of their redex.

    A quotient eliminator applied to a [Quot.mk] spine reduces to an
    application of its function or its case to the element the spine
    carries.  The eliminator's type is its schema, so walking the redex
    spine along the schema types every node, and the result type of the
    reduct is the result type of the spine.  The two sides disagree only
    where the [Quot.mk] spine's annotations meet the schema's, and the
    comparison injectivity of neutral [Quot] spines and of products closes
    that gap. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp PCUICContextConversionTyp PCUICAlphaAdmissible
  PCUICSubstCongr PCUICUnivInstanceCongr PCUICQuotSchemaTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICNeutralRepresentative PCUICUnivSubstitutionConv.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Section QuotReductRetyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hInj : Property1 Σ) (opaqueInjective : DeclarativeNeutralInjectivity Σ)
  (hSorts : SortClassAgreement Σ).

(** The declared type of a quotient constant is its schema; the schema's
    quotient former is the retroknowledge's, declared with kind [QuotType],
    and a constant of kind [QuotMk] is the retroknowledge's [Quot.mk]. *)
Lemma quot_declared_schema {c decl k} :
  declared_constant Σ c decl -> decl.(cst_quot) = Some k ->
  ∑ quot mk eq declq,
    [× declared_constant Σ quot declq, declq.(cst_quot) = Some QuotType,
       decl.(cst_type) = quot_type quot mk eq k,
       quot_universes k decl.(cst_universes),
       k = QuotMk -> c = mk,
       Σ.1.(retroknowledge).(Retroknowledge.retro_quot) = Some quot &
       Σ.1.(retroknowledge).(Retroknowledge.retro_quot_mk) = Some mk].
Proof.
  intros d hk. pose proof d as d0.
  unshelve eapply declared_constant_to_gen in d; tea.
  destruct (lookup_on_global_env wfΣ d) as [Σ' [wfΣ' [ext [_ hq]]]].
  unfold on_quot_decl in hq. rw hk in hq. destruct hq as [_ [hun [hs hn]]].
  unfold quot_schema in hs.
  assert (look : forall q dq, lookup_env Σ' q = Some (ConstantDecl dq) -> declared_constant Σ q dq).
  { intros q dq lq. apply declared_constant_from_gen.
    exact (PCUICWeakeningEnv.extends_lookup Σ' Σ q _ wfΣ
      ltac:(now apply extends_decls_extends, strictly_extends_decls_extends_decls) lq). }
  assert (hretro : Σ'.1.(retroknowledge) = Σ.1.(retroknowledge)).
  { destruct ext as [_ _ e]. exact e. }
  destruct k; unfold quot_names_kinds, quot_name_kind in hn.
  all: destruct (Retroknowledge.retro_quot _) as [quot|] eqn:hrq; try (contradiction || discriminate hs).
  all: destruct (Retroknowledge.retro_quot_mk _) as [mk|] eqn:hrm; try (contradiction || discriminate hs).
  all: destruct (Retroknowledge.retro_eq _) as [eq|]; [|discriminate hs].
  - injection hn as ->. exists c, mk, eq, decl.
    split; [exact d0|exact hk|congruence|exact hun|discriminate|now rewrite <- hretro|now rewrite <- hretro].
  - destruct hn as [hmk hquot]. injection hmk as ->.
    destruct (lookup_env Σ'.1 quot) as [[declq|]|] eqn:lq; try contradiction.
    exists quot, c, eq, declq.
    split; [exact (look _ _ lq)|exact hquot|congruence|exact hun|reflexivity|now rewrite <- hretro|now rewrite <- hretro].
  - destruct hn as [hquot _].
    destruct (lookup_env Σ'.1 quot) as [[declq|]|] eqn:lq; try contradiction.
    exists quot, mk, eq, declq.
    split; [exact (look _ _ lq)|exact hquot|congruence|exact hun|discriminate|now rewrite <- hretro|now rewrite <- hretro].
  - destruct hn as [hquot _].
    destruct (lookup_env Σ'.1 quot) as [[declq|]|] eqn:lq; try contradiction.
    exists quot, mk, eq, declq.
    split; [exact (look _ _ lq)|exact hquot|congruence|exact hun|discriminate|now rewrite <- hretro|now rewrite <- hretro].
Qed.

(** One node of a spine against a representative of its head.  The
    representative [f'] stands at its head type, a product; the node's own
    product lies above it, so the two compare by product injectivity once the
    chain between them is collapsed.  The rebuilt node stands at the
    representative's codomain and represents the node. *)
Lemma rep_step {Γ na sA sB A B f a U f' na' sA' sB' A' B'} :
  Σ ;;; Γ |- tApp na sA sB A B f a : U ->
  head_type Σ Γ f' (tProd na' sA' sB' A' B') ->
  Σ ;;; Γ |- f' : tProd na' sA' sB' A' B' ->
  (forall V, Σ ;;; Γ |- f : V -> cumulSpec0 typing Σ Γ Conv f f' V) ->
  [× Σ ;;; Γ |- a : A',
     Σ ;;; Γ |- tApp na' sA' sB' A' B' f' a : B' {0 := a} &
     forall V, Σ ;;; Γ |- tApp na sA sB A B f a : V ->
       cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a) V].
Proof.
  intros h hH hf' Hf.
  pose proof (annotated_app_head h) as hf.
  pose proof (annotated_app_argument h) as ha.
  pose proof (Hf _ hf) as cff.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cff).2 as hf'n.
  destruct (typing_head_chain hf'n) as [H0 [hH0 ch]].
  rewrite (head_type_unique wfΣ hH0 hH) in ch.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf') as [r hP'].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [r0 hP].
  destruct (chain_collapse wfΣ hSorts ch hP') as [S [_ hc]].
  destruct (property1_product_left hInj Γ Cumul na' sA' sB' A' B' _ r r0 S
    (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) hP' hP hc)
    as [na1 [sA1 [sB1 [A1 [B1 [e [ena [csA [wsA [csB [wsB [[hA'ty [hAty hA]] [hB'ty [hBty hB]]]]]]]]]]]]]].
  noconf e.
  destruct (inversion_tApp (wfΣ := wfΣ) h) as (hj & hBn & _ & _).
  destruct (inversion_tProd (wfΣ := wfΣ) hP') as (hj' & _).
  pose proof (wsA' := wf_sort_of_lift_typing (wfΣ := wfΣ) hj').
  pose proof (wfΓ := typing_wf_local ha).
  pose proof (wfn := typing_wf_local hBn).
  assert (cc : conv_ctx Σ (Γ ,, vass na sA A) (Γ ,, vass na' sA' A')).
  { constructor; [exact (cumul_ctx_pb_refl wfΓ)|].
    eapply all_decls_alpha_vass; [now symmetry|exact (compare_sort_Conv_sym csA)|].
    split.
    - apply cumul_Sym.
      eapply cumul_sort_move; [exact wsA'|exact wsA|exact csA|exact wfΓ|exact hA].
    - eapply typing_sort_move; [exact wsA'|exact wsA|exact csA|exact wfΓ|exact hA'ty]. }
  pose proof (context_conversion_typing cc wfn hB'ty) as hB'n.
  pose proof (context_conversion_cumulSpec0 cc wfn hB) as hBn'.
  pose proof (cumul_sort_move (typing_wf_sort wfΣ hB'n) wsB csB wfn hBn') as hBc.
  assert (ha' : Σ ;;; Γ |- a : A').
  { eapply type_Cumul; [exact ha|exact hA'ty|]. apply cumul_of_conv. apply cumul_Sym. exact hA. }
  split.
  - exact ha'.
  - eapply type_App; [exact (annotated_prod_decl hP')|exact (inversion_Prod_codom hP')|exact hf'|exact ha'].
  - eapply (app_node_representative (wfΣ := wfΣ)); [exact ena|exact csA
      |exact (compare_sort_subrel _ _ _ _ csB)|exact hA|exact hB'n|exact hBc|exact hP'|exact hf'|exact Hf].
Qed.

(** Substitutions accumulate while a spine is walked. *)
Lemma subst_cons_simpl a σ t : subst [a] 0 (subst σ 1 t) = subst (a :: σ) 0 t.
Proof. change (a :: σ) with ([a] ++ σ). now rewrite subst_app_simpl. Qed.

Lemma rep_step_subst {Γ na sA sB A B f a U f' σ na' sA' sB' A' B'} :
  Σ ;;; Γ |- tApp na sA sB A B f a : U ->
  head_type Σ Γ f' (subst0 σ (tProd na' sA' sB' A' B')) ->
  Σ ;;; Γ |- f' : subst0 σ (tProd na' sA' sB' A' B') ->
  (forall V, Σ ;;; Γ |- f : V -> cumulSpec0 typing Σ Γ Conv f f' V) ->
  [× Σ ;;; Γ |- a : subst0 σ A',
     head_type Σ Γ (tApp na' sA' sB' (subst σ 0 A') (subst σ 1 B') f' a) (subst0 (a :: σ) B'),
     Σ ;;; Γ |- tApp na' sA' sB' (subst σ 0 A') (subst σ 1 B') f' a : subst0 (a :: σ) B' &
     forall V, Σ ;;; Γ |- tApp na sA sB A B f a : V ->
       cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B f a)
         (tApp na' sA' sB' (subst σ 0 A') (subst σ 1 B') f' a) V].
Proof.
  intros h hH hf Hf. cbn in hH, hf.
  destruct (rep_step h hH hf Hf) as [ha hR HR].
  rewrite <- subst_cons_simpl. split; [exact ha|constructor|exact hR|exact HR].
Qed.

(** The conversion congruence for two application nodes whose products
    convert: the second node's annotations compare with the first's by
    product injectivity, and so do the two instantiated codomains. *)
Lemma conv_app_step {Γ na sA sB A B f a na' sA' sB' A' B' f' a' s} :
  sconv Σ Γ (tProd na sA sB A B) (tProd na' sA' sB' A' B') s ->
  cumulSpec0 typing Σ Γ Conv f f' (tProd na sA sB A B) ->
  cumulSpec0 typing Σ Γ Conv a a' A ->
  cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a') (B {0 := a})
  × sconv Σ Γ (B {0 := a}) (B' {0 := a'}) sB.
Proof.
  intros [hp [hp' hc]] hff haa.
  destruct (property1_product_injective hInj Γ na na' sA sA' sB sB' A A' B B' s s s hp hp' hc)
    as [hna [hsA [wfA' [hsB [wfB' [hA hB]]]]]].
  destruct (cumul_typing wfΣ _ _ _ _ _ haa) as [ha ha'].
  pose proof (hcod := inversion_Prod_codom hp).
  pose proof (hBs := substitution_cumulSpec0 (Γ' := [vass na sA A]) (Δ := []) (s := [a])
    (subslet_ass_tip ha) (typing_wf_local hcod) hB). cbn in hBs.
  pose proof (hB' := (cumul_typing wfΣ _ _ _ _ _ hB).2).
  pose proof (hB's := conv_subst0 hB' ha ha' haa).
  assert (hBB : cumulSpec0 typing Σ Γ Conv (B {0 := a}) (B' {0 := a'}) (tSort sB)).
  { eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local ha))|exact hBs|exact hB's]. }
  split.
  - eapply cumul_App; [exact hna|exact hsA|exact wfA'|exact hsB|exact wfB'
      |exact (annotated_prod_decl hp)|exact hA|exact hB|exact hff|exact haa].
  - destruct (cumul_typing wfΣ _ _ _ _ _ hBB) as [h1 h2]. exact (h1, (h2, hBB)).
Qed.

(** A spine on the quotient former is neutral, in the typing-certified sense
    the comparison injectivity assumption speaks about. *)
Lemma quot_type_spine_whne Γ c u decl args :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotType ->
  TypingCertificates.whne Σ Γ (mkApps (tConst c u) args).
Proof.
  intros d hk.
  induction args as [|x args IH] using rev_ind.
  - exact (TypingCertificates.dn_whne_const Σ Γ c u decl d (quot_constant_body wfΣ d hk)).
  - rw mkApps_app. cbn. unfold mkApp. apply TypingCertificates.dn_whne_app.
    + exact IH.
    + unfold isFixApp. rw head_mkApps. reflexivity.
    + unfold quot_eliminator_headb. rw decompose_app_mkApps; [reflexivity|].
      rw (quot_kind_of_declared wfΣ d) hk. reflexivity.
Qed.

(** Two [Quot] spines, the first below the second, agree on their instances
    and on their two arguments: Property1 makes the comparison of the two
    neutral types a conversion at a sort, and the neutral injectivity
    splits it. *)
Lemma quot_spine_injective {Γ quot declq ι ι' na1 sa1 sb1 A1 B1 a1 na2 sa2 sb2 A2 B2 a2
    na1' sa1' sb1' A1' B1' a1' na2' sa2' sb2' A2' B2' a2' r r' S} :
  declared_constant Σ quot declq -> declq.(cst_quot) = Some QuotType ->
  Σ ;;; Γ |- tApp na2 sa2 sb2 A2 B2 (tApp na1 sa1 sb1 A1 B1 (tConst quot ι) a1) a2 : tSort r ->
  Σ ;;; Γ |- tApp na2' sa2' sb2' A2' B2' (tApp na1' sa1' sb1' A1' B1' (tConst quot ι') a1') a2' : tSort r' ->
  cumulSpec0 typing Σ Γ Cumul
    (tApp na2 sa2 sb2 A2 B2 (tApp na1 sa1 sb1 A1 B1 (tConst quot ι) a1) a2)
    (tApp na2' sa2' sb2' A2' B2' (tApp na1' sa1' sb1' A1' B1' (tConst quot ι') a1') a2') (tSort S) ->
  [× cmp_universe_instance (compare_universe Σ Conv) ι ι',
     cumulSpec0 typing Σ Γ Conv a1 a1' A1 &
     cumulSpec0 typing Σ Γ Conv a2 a2' A2].
Proof.
  intros dq hq h h' hc0.
  pose proof (w := quot_type_spine_whne Γ quot ι declq
      [mk_app_annot na1 sa1 sb1 A1 B1 a1; mk_app_annot na2 sa2 sb2 A2 B2 a2] dq hq).
  pose proof (w' := quot_type_spine_whne Γ quot ι' declq
      [mk_app_annot na1' sa1' sb1' A1' B1' a1'; mk_app_annot na2' sa2' sb2' A2' B2' a2'] dq hq).
  cbn in w, w'.
  pose proof (hInj Γ Cumul _ _ r r' S (TypingCertificates.dn_whnf_ne _ _ _ w) (TypingCertificates.dn_whnf_ne _ _ _ w') h h' hc0) as ag.
  depelim ag.
  destruct s0 as [_ [_ hc]].
  pose proof (declarative_neutral_injectivity opaqueInjective Γ _ _ _ (dpt_sort _ _ _) w w' hc)
    as agree.
  destruct (declarative_neutral_app_left agree)
    as [nb2 [tb2 [ub2 [C2 [D2 [g2 [b2 [e [_ [_ [_ [_ [_ [_ [hb2 agree1]]]]]]]]]]]]]]].
  noconf e.
  destruct (declarative_neutral_app_left agree1)
    as [nb1 [tb1 [ub1 [C1 [D1 [g1 [b1 [e [_ [_ [_ [_ [_ [_ [hb1 agree0]]]]]]]]]]]]]]].
  noconf e.
  destruct (declarative_neutral_const_left agree0) as [ι'' [e hι]].
  noconf e.
  split; assumption.
Qed.

(** A constant represents itself. *)
Lemma rep_self {Γ t} :
  forall V, Σ ;;; Γ |- t : V -> cumulSpec0 typing Σ Γ Conv t t V.
Proof. intros V h. exact (cumul_Refl typing Σ Γ Conv _ _ h). Qed.

(** A representative at the head type [C] of a term typed at [T] carries a
    typing from [C] to [T]. *)
Lemma rep_path {Γ t R C T} :
  (forall V, Σ ;;; Γ |- t : V -> cumulSpec0 typing Σ Γ Conv t R V) ->
  head_type Σ Γ R C -> Σ ;;; Γ |- t : T -> typed_cumul_path Σ Γ C T.
Proof.
  intros HR hC ht.
  pose proof (cumul_typing wfΣ _ _ _ _ _ (HR _ ht)).2 as hR.
  destruct (typing_head_chain hR) as [H [hH ch]].
  rewrite (head_type_unique wfΣ hH hC) in ch.
  exact (ch; chain_target_sortings_of wfΣ ch).
Qed.

(** The same chain, collapsed, between the head type and the type. *)
Lemma rep_cumul {Γ t R C T r} :
  (forall V, Σ ;;; Γ |- t : V -> cumulSpec0 typing Σ Γ Conv t R V) ->
  head_type Σ Γ R C -> Σ ;;; Γ |- t : T -> Σ ;;; Γ |- C : tSort r ->
  ∑ S, cumulSpec0 typing Σ Γ Cumul C T (tSort S).
Proof.
  intros HR hC ht hCs.
  destruct (rep_path HR hC ht) as [ch _].
  destruct (chain_collapse wfΣ hSorts ch hCs) as [S [_ hc]].
  exact (S; hc).
Qed.

(** The [Quot.lift] half. *)
Lemma quot_lift_reduct_retyping Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B T :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  Σ ;;; Γ |- mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6] : T ->
  Σ ;;; Γ |- tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg) : T.
Proof.
  intros d hk d' hk' e6 hdom h.
  destruct (quot_declared_schema d hk) as [quot [mkr [eq [declq [dq hq hty _ _ hrq hrm]]]]].
  destruct (quot_declared_schema d' hk') as [quot' [mkr' [eq' [declq' [dq' hq' hty' _ emk hrq' hrm']]]]].
  assert (quot' = quot) as -> by congruence.
  rw (declared_constant_unique wfΣ dq dq') in hq'.
  specialize (emk eq_refl). subst mkr'.
  cbn in h.
  pose proof (annotated_app_head h) as h5.
  pose proof (annotated_app_head h5) as h4.
  pose proof (annotated_app_head h4) as h3.
  pose proof (annotated_app_head h3) as h2.
  pose proof (annotated_app_head h2) as h1.
  pose proof (annotated_app_head h1) as h0.
  destruct (inversion_Const_parts h0) as [decl0 [d0 hu]].
  rw (declared_constant_unique wfΣ d d0) in hu.
  pose proof (type_Const Σ Γ lift u decl (typing_wf_local h0) d hu) as hc.
  pose proof (head_Const Σ Γ lift u decl d) as hH0.
  rw hty in hc hH0. unfold quot_type in hc, hH0.
  rewrite <- (subst_empty 0) in hc, hH0.
  destruct (rep_step_subst h1 hH0 hc rep_self) as [t1 hH1 hR1 H1].
  destruct (rep_step_subst h2 hH1 hR1 H1) as [t2 hH2 hR2 H2].
  destruct (rep_step_subst h3 hH2 hR2 H2) as [t3 hH3 hR3 H3].
  destruct (rep_step_subst h4 hH3 hR3 H3) as [t4 hH4 hR4 H4].
  destruct (rep_step_subst h5 hH4 hR4 H4) as [t5 hH5 hR5 H5].
  destruct (rep_step_subst h hH5 hR5 H5) as [t6 hH6 hR6 H6].
  pose proof (path := rep_path H6 hH6 h).
  clear hH1 hR1 H1 hH2 hR2 H2 hH3 hR3 H3 hH4 hR4 H4 hH5 hR5 H5 t2 t3 t5.
  simpl in t1, t4, t6, path. rewrite !lift0_id in t4, t6, path.
  unfold quot_function_domain in hdom. rw hty in hdom. unfold quot_type in hdom. simpl in hdom.
  rewrite !lift0_id in hdom. injection hdom as e1 e2 e3 e4 e5. subst na sA sB A B.
  rw e6 in t6. cbn in t6.
  pose proof (annotated_app_head t6) as m2.
  pose proof (annotated_app_head m2) as m1.
  pose proof (annotated_app_head m1) as m0.
  destruct (inversion_Const_parts m0) as [decl0' [d0' hu']].
  rw (declared_constant_unique wfΣ d' d0') in hu'.
  pose proof (type_Const Σ Γ mk u' decl' (typing_wf_local m0) d' hu') as hc'.
  pose proof (head_Const Σ Γ mk u' decl' d') as hM0.
  rw hty' in hc' hM0. unfold quot_type in hc', hM0.
  rewrite <- (subst_empty 0) in hc', hM0.
  destruct (rep_step_subst m1 hM0 hc' rep_self) as [s1 hM1 hMR1 HM1].
  destruct (rep_step_subst m2 hM1 hMR1 HM1) as [s2 hM2 hMR2 HM2].
  destruct (rep_step_subst t6 hM2 hMR2 HM2) as [s3 hM3 hMR3 HM3].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hMR3) as [rM hMs].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) t6) as [rQ hQs].
  destruct (rep_cumul HM3 hM3 t6 hMs) as [S hcQ].
  clear s1 s2 hM1 hMR1 HM1 hM2 hMR2 HM2.
  simpl in s3, hMs, hQs, hcQ. rewrite !lift0_id in s3, hMs, hQs, hcQ.
  destruct (quot_spine_injective dq hq hMs hQs hcQ) as [hι c1 c2].
  assert (hmk3 : Σ ;;; Γ |- mk3.(aa_arg) : n1.(aa_arg)).
  { eapply type_Cumul; [exact s3|exact (cumul_typing wfΣ _ _ _ _ _ c1).2|exact c1]. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) t4) as [r4 hp4].
  unshelve epose proof (type_App Σ Γ _ _ _ _ _ _ _ (annotated_prod_decl hp4) (inversion_Prod_codom hp4) t4 hmk3) as hred.
  unfold subst1 in hred. rewrite (simpl_subst_k [mk3.(aa_arg)] n3.(aa_arg) 0 1 eq_refl) in hred.
  exact (typing_along_cumul_path Γ _ _ _ path hred).
Qed.

(** The schema instance of the retroknowledge [Quot.mk], read off a
    one-level instance, compares with that instance. *)
Lemma retro_instance_cmp (u' : Instance.t) : #|u'| = 1 ->
  cmp_universe_instance (compare_universe Σ Conv)
    ([Universe.make (LevelExpr.make (Level.lvar 0))]@[u']) u'.
Proof.
  destruct u' as [|l [|]]; try discriminate; intros _.
  constructor; [|constructor].
  unfold compare_universe, eq_universe, eq0_universe. intros v _. cbn.
  rewrite val_plus. cbn. lia.
Qed.

(** A consistent instance of a quotient constant has the schema's length. *)
Lemma quot_instance_length {k univs u} :
  quot_universes k univs -> consistent_instance_ext Σ univs u -> #|u| = quot_nlevels k.
Proof.
  unfold quot_universes, consistent_instance_ext, consistent_instance.
  destruct univs as [|c]; [contradiction|]. intros [hl _] [_ [hu _]]. congruence.
Qed.

(** A constant's type at two comparable instances converts at a sort. *)
Lemma const_type_instance_sconv {Γ c decl u v} :
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v -> wf_local Σ Γ ->
  ∑ s, sconv Σ Γ (decl.(cst_type)@[u]) (decl.(cst_type)@[v]) s.
Proof.
  intros d cu cv hcmp wfΓ.
  destruct (on_declared_constant wfΣ d) as ((_ & s & hs & _) & _).
  pose proof (subst_instance_conv_decl (wfΣ := wfΣ) (Γ := Γ) (ss := []) (c := c)
    (decl := ConstantDecl decl) (declared_constant_to_gen (wfΣ := wfΣ) d) hs cu cv hcmp wfΓ (emptyslet _ _)) as h.
  rewrite !subst_empty in h. cbn in h.
  destruct (cumul_typing wfΣ _ _ _ _ _ h) as [h1 h2].
  eexists. exact (h1, (h2, h)).
Qed.

(** Cancels substitutions of closed-off lifts left by walking a schema. *)
Ltac simpl_lifts H :=
  repeat match type of H with
  | context [subst ?N ?p (lift0 ?m ?M)] =>
    rewrite (simpl_subst' N M (m - #|N|) p #|N| eq_refl ltac:(cbn; lia)) in H
  end; rewrite ?lift0_id in H.

(** The [Quot.ind] half. *)
Lemma quot_ind_reduct_retyping Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B T :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  Σ ;;; Γ |- mkApps (tConst ind u) [n1; n2; n3; n4; n5] : T ->
  Σ ;;; Γ |- tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg) : T.
Proof.
  intros d hk d' hk' e5 hdom h.
  destruct (quot_declared_schema d hk) as [quot [mkr [eq [declq [dq hq hty _ _ hrq hrm]]]]].
  destruct (quot_declared_schema d' hk') as [quot' [mkr' [eq' [declq' [dq' hq' hty' hun' emk hrq' hrm']]]]].
  assert (quot' = quot) as -> by congruence.
  rw (declared_constant_unique wfΣ dq dq') in hq'.
  specialize (emk eq_refl). subst mkr'.
  assert (mkr = mk) as -> by congruence.
  cbn in h.
  pose proof (annotated_app_head h) as h4.
  pose proof (annotated_app_head h4) as h3.
  pose proof (annotated_app_head h3) as h2.
  pose proof (annotated_app_head h2) as h1.
  pose proof (annotated_app_head h1) as h0.
  destruct (inversion_Const_parts h0) as [decl0 [d0 hu]].
  rw (declared_constant_unique wfΣ d d0) in hu.
  pose proof (type_Const Σ Γ ind u decl (typing_wf_local h0) d hu) as hc.
  pose proof (head_Const Σ Γ ind u decl d) as hH0.
  rw hty in hc hH0. unfold quot_type in hc, hH0.
  rewrite <- (subst_empty 0) in hc, hH0.
  destruct (rep_step_subst h1 hH0 hc rep_self) as [t1 hH1 hR1 H1].
  destruct (rep_step_subst h2 hH1 hR1 H1) as [t2 hH2 hR2 H2].
  destruct (rep_step_subst h3 hH2 hR2 H2) as [t3 hH3 hR3 H3].
  destruct (rep_step_subst h4 hH3 hR3 H3) as [t4 hH4 hR4 H4].
  destruct (rep_step_subst h hH4 hR4 H4) as [t5 hH5 hR5 H5].
  pose proof (path := rep_path H5 hH5 h).
  clear hH1 hR1 H1 hH2 hR2 H2 hH3 hR3 H3 hH4 hR4 H4 t2.
  simpl in t1, t3, t4, t5, path. rewrite !lift0_id in t3, t4, t5, path.
  unfold quot_function_domain in hdom. rw hty in hdom. unfold quot_type in hdom. simpl in hdom.
  rewrite !lift0_id in hdom. injection hdom as e1 e2 e3 e4 e5'. subst na sA sB A B.
  (* The matched [Quot.mk] spine and its representative [M]. *)
  pose proof (t5n := t5).
  rw e5 in t5n. cbn in t5n.
  pose proof (annotated_app_head t5n) as m2.
  pose proof (annotated_app_head m2) as m1.
  pose proof (annotated_app_head m1) as m0.
  destruct (inversion_Const_parts m0) as [decl0' [d0' hu']].
  rw (declared_constant_unique wfΣ d' d0') in hu'.
  pose proof (type_Const Σ Γ mk u' decl' (typing_wf_local m0) d' hu') as hc'.
  pose proof (head_Const Σ Γ mk u' decl' d') as hM0.
  rw hty' in hc' hM0. unfold quot_type in hc', hM0.
  rewrite <- (subst_empty 0) in hc', hM0.
  destruct (rep_step_subst m1 hM0 hc' rep_self) as [s1 hM1 hMR1 HM1].
  destruct (rep_step_subst m2 hM1 hMR1 HM1) as [s2 hM2 hMR2 HM2].
  destruct (rep_step_subst t5n hM2 hMR2 HM2) as [s3 hM3 hMR3 HM3].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hMR3) as [rM hMs].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) t5n) as [rQ hQs].
  destruct (rep_cumul HM3 hM3 t5n hMs) as [S hcQ].
  clear s1 s2 hM1 hMR1 HM1 hM2 hMR2 HM2.
  simpl in s3, hMs, hQs, hcQ. rewrite !lift0_id in s3, hMs, hQs, hcQ.
  (* The two [Quot] spines agree. *)
  destruct (quot_spine_injective dq hq hMs hQs hcQ) as [hι c1 c2].
  assert (hmk3 : Σ ;;; Γ |- mk3.(aa_arg) : n1.(aa_arg)).
  { eapply type_Cumul; [exact s3|exact (cumul_typing wfΣ _ _ _ _ _ c1).2|exact c1]. }
  (* The reduct and its type. *)
  destruct (annotated_typing_boundary (wfΣ := wfΣ) t4) as [r4 hp4].
  unshelve epose proof (type_App Σ Γ _ _ _ _ _ _ _ (annotated_prod_decl hp4) (inversion_Prod_codom hp4) t4 hmk3) as hred.
  unfold subst1 in hred. simpl in hred.
  rewrite !(simpl_subst_k [mk3.(aa_arg)] _ 0 1 eq_refl) in hred. rewrite !lift0_id in hred.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hred) as [r5 hredT].
  pose proof (annotated_app_argument hredT) as hms.
  pose proof (annotated_app_head hms) as k2.
  pose proof (annotated_app_head k2) as k1.
  pose proof (annotated_app_head k1) as k0.
  destruct (inversion_Const_parts k0) as [declι [dι huι]].
  rw (declared_constant_unique wfΣ d' dι) in huι.
  (* The schema [Quot.mk] spine [K] and its representative. *)
  pose proof (type_Const Σ Γ mk _ decl' (typing_wf_local k0) d' huι) as hcK.
  pose proof (head_Const Σ Γ mk ([Universe.make (LevelExpr.make (Level.lvar 0))]@[u]) decl' d') as hK0.
  rw hty' in hcK hK0. unfold quot_type in hcK, hK0.
  rewrite <- (subst_empty 0) in hcK, hK0.
  destruct (rep_step_subst k1 hK0 hcK rep_self) as [_ hK1 hKR1 HK1].
  destruct (rep_step_subst k2 hK1 hKR1 HK1) as [_ hK2 hKR2 HK2].
  destruct (rep_step_subst hms hK2 hKR2 HK2) as [_ hK3 hKR3 HK3].
  (* [M] converts to the representative of [K]. *)
  assert (hcmp : cmp_universe_instance (compare_universe Σ Conv) u'
      ([Universe.make (LevelExpr.make (Level.lvar 0))]@[u])).
  { etransitivity; [|exact hι]. symmetry. apply retro_instance_cmp.
    exact (quot_instance_length hun' hu'). }
  pose proof (wfΓ := typing_wf_local h).
  assert (cc : cumulSpec0 typing Σ Γ Conv (tConst mk u') (tConst mk ([Universe.make (LevelExpr.make (Level.lvar 0))]@[u])) (decl'.(cst_type)@[u'])).
  { eapply cumul_Const; [exact wfΓ|exact d'|exact hu'|exact huι|exact hcmp]. }
  destruct (const_type_instance_sconv d' hu' huι hcmp wfΓ) as [s0 sp0].
  rw hty' in cc sp0. unfold quot_type in cc, sp0. simpl in cc, sp0.
  destruct (conv_app_step sp0 cc c1) as [cs1 sp1]. unfold subst1 in cs1, sp1. simpl in cs1, sp1. rewrite ?lift0_id in cs1, sp1.
  destruct (conv_app_step sp1 cs1 c2) as [cs2 sp2]. unfold subst1 in cs2, sp2. simpl in cs2, sp2. rewrite ?lift0_id in cs2, sp2. rewrite ?(simpl_subst_k [aa_arg mk2] _ 0 1 eq_refl) in cs2, sp2.
  destruct (conv_app_step sp2 cs2 (cumul_Refl typing Σ Γ Conv _ _ s3)) as [cs3 _].
  unfold subst1 in cs3. simpl in cs3. simpl_lifts cs3.
  pose proof (hDs := (cumul_typing wfΣ _ _ _ _ _ hcQ).2).
  pose proof (cMK := cumul_Cumul typing Σ Γ Conv _ _ _ _ _ cs3 hDs hcQ).
  pose proof (cKK := HK3 _ hms).
  pose proof (cMn := HM3 _ t5n).
  simpl in cKK, cMK, cMn. simpl_lifts cKK. simpl_lifts cMK. simpl_lifts cMn.
  pose proof (hcl := wf_local_closed_context wfΓ).
  pose proof (cKn := cumul_Trans typing Σ Γ Conv _ _ _ _ hcl cKK
    (cumul_Trans typing Σ Γ Conv _ _ _ _ hcl (cumul_Sym typing Σ Γ Conv _ _ _ cMK)
      (cumul_Sym typing Σ Γ Conv _ _ _ cMn))).
  (* The motive applied to the two spines. *)
  pose proof (hβ := annotated_app_head hredT).
  simpl_lifts hβ. simpl_lifts hred.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hβ) as [rβ hβs].
  destruct (conv_app_step (hβs, (hβs, cumul_Refl typing Σ Γ Conv _ _ hβs))
    (cumul_Refl typing Σ Γ Conv _ _ hβ) cKn) as [cm _].
  simpl in cm.
  pose proof (type_Cumul _ _ _ _ _ _ hred (cumul_typing wfΣ _ _ _ _ _ cm).2 cm) as hred'.
  rw e5 in path. cbn in path.
  exact (typing_along_cumul_path Γ _ _ _ path hred').
Qed.

End QuotReductRetyping.

(** The retyping statement the comparison and the checker rely on, proved
    from the injectivity assumptions and the sort-class agreement. *)
Theorem quot_reduct_retyping {cf : checker_flags} {gc : GuardChecker}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) (opaqueInjective : DeclarativeNeutralInjectivity Σ)
    (hSorts : SortClassAgreement Σ) :
  QuotReductRetyping Σ.
Proof.
  split.
  - intros Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B T d hk d' hk' e hdom h.
    exact (quot_lift_reduct_retyping wfΣ hInj opaqueInjective hSorts Γ lift u decl mk u' decl'
      n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B T d hk d' hk' e hdom h).
  - intros Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B T d hk d' hk' e hdom h.
    exact (quot_ind_reduct_retyping wfΣ hInj opaqueInjective hSorts Γ ind u decl mk u' decl'
      n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B T d hk d' hk' e hdom h).
Qed.
