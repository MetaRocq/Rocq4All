(* Distributed under the terms of the MIT license. *)
(** * The inversion properties 4 and 7 from binary deep normalization

    [PCUICAlgoConvHybridCompleteness.hybrid_complete] takes the inversion
    properties of Lennon-Bertrand (FSCD 2025) as hypotheses: Property 7,
    [NeutralInversionStatement], and Property 4, [CanonicalNeutralStatement],
    [ConstructorInjStatement] and [CoFixInjStatement].  This file proves the
    four of them from [PCUICNormal.DeepNormalizationIn] and states the
    coincidence of the hybrid algorithm with the declarative conversion
    without them, and without uniqueness of types ([DeepTypeAgree],
    [DeepProofAgree]), which PCUICDeepTypeJoin.v proves.

    ** The route, after the POPL artifact

    The artifact behind "Consolidating Equality in a Proof Irrelevant
    Universe" derives these inversions from two facts: a declarative
    conversion normalizes both sides to the SAME normal form (its [DeclToDn],
    here the binary field [deep_conv_normalization_in]), and two derivations
    with equal normal forms have declaratively related subjects (its
    [toConv], here [normal_derivation_to_conv]).  The second is an induction
    over the left derivation, inverting the right one at each normal form.
    Neutrals are related by [decl_ne], spines by [spine_rel] (a declarative
    spine that may convert its telescope), and term judgments also relate
    their types, which the proof irrelevant matches need for their
    scrutinees.

    The inversion properties then read the normal forms: at a rigid relevant
    type a weak head normal term is neutral exactly when its normal form is,
    and a constructor or cofixpoint application has a normal form with the
    same head. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICCases PCUICEquality PCUICCumulativitySpec PCUICTyping
     PCUICGlobalEnv PCUICCumulTyping PCUICTypeJoin.
From MetaRocq.PCUIC Require Import PCUICClosedTyp PCUICContextConversionTyp
     PCUICWeakeningTyp PCUICValidity PCUICValidityFull PCUICWfUniverses PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlgoConv PCUICAlgoConvSubst
     PCUICNormalSound PCUICNormalReduction PCUICNormalComplete PCUICNormal
     PCUICNormalForms PCUICNormalInjectivity PCUICAlgoConvHybrid PCUICAlgoConvHybridCompleteness
     PCUICCaseDiscriminator.
From MetaRocq.PCUIC.Conversion Require PCUICNormalHeadSound.
From MetaRocq.PCUIC Require PCUICTelescopeChain PCUICIotaTyping PCUICRecordEta PCUICIndSpine.
From MetaRocq.PCUIC.Conversion Require PCUICAlgoConvHybridRecord PCUICDeepTypeJoin
     PCUICAlgoConvHybridBeta PCUICAlgoConvHybridReduction.
From MetaRocq.PCUIC.Conversion Require PCUICAlgoConvSymFix PCUICNormalCaseRelevance.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition neutral_nf (n : normal_form) : bool :=
  match n with
  | nfRel _ | nfConst _ _ | nfApp _ _ _ _ | nfCase _ _ _ _ _ _ _ _ _ _
  | nfProj _ _ _ _ | nfFix _ _ _ => true
  | _ => false
  end.

Lemma neutral_nf_eqb {phi n m} :
  neutral_nf n = true -> normal_form_eqb phi n m = true -> neutral_nf m = true.
Proof. destruct n, m; cbn; congruence. Qed.

Lemma neutral_nf_eqb_r {phi n m} :
  neutral_nf m = true -> normal_form_eqb phi n m = true -> neutral_nf n = true.
Proof. destruct n, m; cbn; congruence. Qed.

Definition neutral_nf_property (j : normalization_judgment) : Type :=
  match j with nj_neutral _ _ n _ _ => neutral_nf n = true | _ => True end.

Lemma normal_derivation_neutral_nf {cf : checker_flags} {Σ} j (h : @normal_derivation cf Σ j) :
  neutral_nf_property j.
Proof. induction h; cbn in *; auto. Qed.

(** A neutral on one side, a normal form of another shape on the other. *)
Ltac neutral_absurd :=
  exfalso;
  match goal with
  | h : normal_derivation _ (nj_neutral _ _ ?m _ _), e : normal_form_eqb _ _ ?m = true |- _ =>
      pose proof (neutral_nf_eqb_r (normal_derivation_neutral_nf _ h) e) as Hneu;
      cbn in Hneu; discriminate Hneu
  | h : normal_derivation _ (nj_neutral _ _ ?n _ _), e : normal_form_eqb _ ?n _ = true |- _ =>
      pose proof (neutral_nf_eqb (normal_derivation_neutral_nf _ h) e) as Hneu;
      cbn in Hneu; discriminate Hneu
  end.

Ltac nf_discr :=
  match goal with h : normal_form_eqb _ _ _ = true |- _ => cbn in h; discriminate h end.

Section ToConv.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : cumul_typing_gaps Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hAg : DeepTypeAgree Σ) (hProof : DeepProofAgree Σ)
  (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ)
  (hCtorParams : @PCUICRecordEta.ctor_param_telescope cf Σ)
  (hRecordProjs : @PCUICRecordEta.record_proj_telescope cf Σ).

Local Notation spec Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Local Notation eqbN n m := (normal_form_eqb Σ n m = true).

(** A declarative spine that may also convert its telescope. *)
Inductive spine_rel (Γ : context) : term -> list term -> list term -> term -> Type :=
| sr_nil T : spine_rel Γ T [] [] T
| sr_cons na A B a a' args args' T s :
    typing Σ Γ (tProd na A B) (tSort s) ->
    spec Γ a a' A ->
    spine_rel Γ (B {0 := a}) args args' T ->
    spine_rel Γ (tProd na A B) (a :: args) (a' :: args') T
| sr_conv T U s args args' T' :
    typing Σ Γ T (tSort s) -> typing Σ Γ U (tSort s) -> spec Γ T U (tSort s) ->
    spine_rel Γ U args args' T' ->
    spine_rel Γ T args args' T'.

Lemma move_vass_deriv {Γ na na0 A A0 s j} :
  wf_local Σ (Γ ,, vass na A) -> eq_binder_annot na na0 ->
  spec Γ A A0 (tSort s) -> typing Σ Γ A0 (tSort s) ->
  nj_ctx j = Γ ,, vass na0 A0 -> normal_derivation Σ j ->
  normal_derivation Σ (nj_move (Γ ,, vass na A) j).
Proof using wfΣ.
  intros w e c hA0 ej h.
  apply (normal_derivation_ctx h); try rewrite ej.
  - exact (ctx_refl_vass w e c hA0).
  - exact w.
  - exact (ctx_bodies_eq_snoc (Γ := Γ) (d := vass na A) (d' := vass na0 A0) ctx_bodies_eq_refl eq_refl).
Qed.

Lemma eqb_relevance {r r' : relevance} : eqb r r' = true -> r = r'.
Proof. intro h. now apply eqb_eq. Qed.

(** Inversions of a neutral derivation at a given head normal form, through
    any number of conversions of its type. *)
Lemma neutral_rel_inv {Γ u j B s'} :
  normal_derivation Σ (nj_neutral Γ u (nfRel j) B s') -> u = tRel j.
Proof using Type. intro h. dependent induction h; auto; congruence. Qed.

Lemma neutral_const_inv {Γ u c ni B s'} :
  normal_derivation Σ (nj_neutral Γ u (nfConst c ni) B s') ->
  ∑ u' A0, (u = tConst c u') × (ni = normal_instance u') × typing Σ Γ (tConst c u') A0.
Proof using Type.
  intro h. dependent induction h; eauto; try congruence.
  injection H as -> ->. do 2 eexists. split; [reflexivity|split; [reflexivity|eassumption]].
Qed.

Lemma decl_ne_const_at_type {Γ c u v T T'} :
  typing Σ Γ (tConst c u) T -> typing Σ Γ (tConst c v) T' ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  decl_ne Σ Γ (tConst c u) (tConst c v) T.
Proof using wfΣ.
  clear gaps hInj hAg hProof hIndLF hCtorLF hCtorParams hRecordProjs.
  intros ht. remember (tConst c u) as tc eqn:etc. revert c u etc.
  induction ht; intros kn ui etc hv hcmp; try discriminate etc.
  - noconf etc. eapply dne_Const; try eassumption.
    eapply PCUICNormalHeadSound.typed_constant_instance; eassumption.
  - exact (dne_conv Σ Γ _ _ _ _ _ (IHht1 wfΣ _ _ etc hv hcmp) ht2 c).
Qed.

Lemma zeta_type_conv {Γ na b A D s} :
  typing Σ Γ (tLetIn na b A D) (tSort s) ->
  spec Γ (tLetIn na b A D) (D {0 := b}) (tSort s).
Proof using wfΣ gaps hAg.
  intro h.
  destruct (PCUICTelescopeChain.letin_sort_inv_of gaps _ _ _ _ _ _ h) as [s' hD].
  pose proof (w := typing_wf_local hD).
  destruct (All_local_env_tip w) as [_ hj].
  pose proof (hsort := type_Sort Σ _ s' w (typing_wf_sort wfΣ hD)).
  pose proof (c := cumul_zeta typing Σ Γ Conv na A D b (tSort s') (Sort.super s') hj hD hsort).
  exact (spec_align gaps hAg h c).
Qed.

(** An empty spine only unfolds its telescope. *)
Lemma spine_nil_end {Γ T args ns T'} :
  normal_derivation Σ (nj_spine Γ T args ns T') -> args = [] ->
  forall s, typing Σ Γ T (tSort s) -> spec Γ T T' (tSort s).
Proof using wfΣ gaps hAg.
  intro h. remember (nj_spine Γ T args ns T') as j eqn:ej.
  revert Γ T args ns T' ej.
  induction h; intros Γ0 T0 args0 ns0 T0' ej eargs s0 hT; noconf ej; try discriminate eargs.
  - exact (spec_refl hT).
  - pose proof (c := zeta_type_conv hT).
    exact (spec_trans gaps c (IHh _ _ _ _ _ eq_refl eargs _ (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ c).2)).
  - pose proof (c' := spec_align gaps hAg hT c).
    exact (spec_trans gaps c' (IHh2 _ _ _ _ _ eq_refl eargs _ (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ c').2)).
Qed.

(** The cons case of a spine, against any right derivation: its lets and
    steps are peeled first. *)
Lemma spine_cons_right {Γ na A B a args n ns T nA s}
  (ha : normal_derivation Σ (nj_normal Γ a n A nA s))
  (IHa : forall u m B' nB s', deep_normal Σ Γ u m B' nB s' -> eqbN n m ->
           spec Γ A B' (tSort s) -> spec Γ a u A)
  (IHt : forall T2 args2 ns2 T2' s0,
      normal_derivation Σ (nj_spine Γ T2 args2 ns2 T2') -> eqbN ns ns2 ->
      typing Σ Γ (B {0 := a}) (tSort s0) -> typing Σ Γ T2 (tSort s0) ->
      spec Γ (B {0 := a}) T2 (tSort s0) ->
      spine_rel Γ (B {0 := a}) args args2 T × ∑ sE, spec Γ T T2' (tSort sE)) :
  forall T2 args2 ns2 T2' sR,
    normal_derivation Σ (nj_spine Γ T2 args2 ns2 T2') -> eqbN (nfCons n ns) ns2 ->
    typing Σ Γ (tProd na A B) (tSort sR) -> typing Σ Γ T2 (tSort sR) ->
    spec Γ (tProd na A B) T2 (tSort sR) ->
    spine_rel Γ (tProd na A B) (a :: args) args2 T × ∑ sE, spec Γ T T2' (tSort sE).
Proof using wfΣ gaps hInj hAg.
  intros T2 args2 ns2 T2' sR hr.
  remember (nj_spine Γ T2 args2 ns2 T2') as j eqn:ej.
  revert T2 args2 ns2 T2' ej sR.
  induction hr; intros T2 args2 ns2 T2' ej sR enf hT hT2 cT; noconf ej.
  - nf_discr.
  - cbn in enf. move/andP: enf => [e1 e2].
    pose proof (agree := hInj Γ Conv _ _ sR sR sR (dn_whnf_prod Σ Γ _ _ _)
                           (dn_whnf_prod Σ Γ _ _ _) hT hT2 cT).
    destruct (deep_product_agreement agree) as [[ena [sA cA]] [sB cB]].
    pose proof (hA := deep_type_typing _ _ _ _ _ (deep_normal_boundary _ _ _ _ _ _ _ ha)).
    pose proof (cA' := spec_align gaps hAg hA cA).
    pose proof (carg := IHa _ _ _ _ _ hr1 e1 cA').
    pose proof (cBa := cumulSpec0_subst0_sort gaps cB carg).
    destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cBa) as [hBa hB0a].
    destruct (IHt _ _ _ _ _ hr2 e2 hBa hB0a cBa) as [sr ce].
    exact (sr_cons Γ na A B a a0 args args0 T sR hT carg sr, ce).
  - pose proof (c2 := zeta_type_conv hT2).
    pose proof (hTb := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ c2).2).
    exact (IHhr _ _ _ _ eq_refl sR enf hT hTb (spec_trans gaps cT c2)).
  - pose proof (c' := spec_align gaps hAg hT2 c).
    pose proof (hU := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ c').2).
    exact (IHhr2 _ _ _ _ eq_refl sR enf hT hU (spec_trans gaps cT c')).
Qed.

Lemma spine_rel_mkApps {Γ T args args' T'} :
  spine_rel Γ T args args' T' ->
  forall f f', spec Γ f f' T -> spec Γ (mkApps f args) (mkApps f' args') T'.
Proof using Type.
  induction 1 as [T|na A B a a' args args' T s hP ca sr IH|T U s args args' T' hT hU c sr IH];
    intros f f' hff.
  - exact hff.
  - cbn. apply IH. exact (cumul_App typing Σ Γ Conv f f' a a' na A B s hP hff ca).
  - apply IH. exact (cumul_Cumul typing Σ Γ Conv f f' T U s hff hU c).
Qed.

(** The head of an applied inductive, at two related instances. *)
Lemma ind_head_conv {Γ i u u2 args args2 mdecl idecl S S2} :
  declared_inductive Σ i mdecl idecl ->
  typing Σ Γ (mkApps (tInd i u) args) (tSort S) ->
  typing Σ Γ (mkApps (tInd i u2) args2) (tSort S2) ->
  cmp_universe_instance (compare_universe Σ Conv) u u2 ->
  ∑ sI, typing Σ Γ (idecl.(ind_type)@[u]) (tSort sI)
    × typing Σ Γ (idecl.(ind_type)@[u2]) (tSort sI)
    × spec Γ (idecl.(ind_type)@[u]) (idecl.(ind_type)@[u2]) (tSort sI)
    × spec Γ (tInd i u) (tInd i u2) (idecl.(ind_type)@[u]).
Proof using wfΣ gaps hAg.
  intros hd h1 h2 hcmp.
  destruct (PCUICCongrRight.typing_spine_inv h1) as [T1 [hi1 _]].
  destruct (PCUICCongrRight.typing_spine_inv h2) as [T2 [hi2 _]].
  pose proof (w := typing_wf_local h1).
  pose proof (cu := PCUICNormalHeadSound.typed_inductive_instance _ _ _ _ _ _ hd hi1).
  pose proof (cu2 := PCUICNormalHeadSound.typed_inductive_instance _ _ _ _ _ _ hd hi2).
  pose proof (hI := type_Ind Σ Γ i u mdecl idecl w hd cu).
  pose proof (hI2 := type_Ind Σ Γ i u2 mdecl idecl w hd cu2).
  pose proof (c := cumul_Ind typing Σ Γ Conv i u u2 mdecl idecl w hd cu cu2 hcmp).
  destruct (hAg _ _ _ _ _ _ hI hI2 c) as [sI cT].
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cT) as [hT hT2].
  exists sI. exact (hT, (hT2, (cT, c))).
Qed.

Lemma ctor_head_conv {Γ i k u u2 args args2 mdecl idecl cdecl T1 T2} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  typing Σ Γ (mkApps (tConstruct i k u) args) T1 ->
  typing Σ Γ (mkApps (tConstruct i k u2) args2) T2 ->
  cmp_universe_instance (compare_universe Σ Conv) u u2 ->
  ∑ sC, typing Σ Γ (type_of_constructor mdecl cdecl (i, k) u) (tSort sC)
    × typing Σ Γ (type_of_constructor mdecl cdecl (i, k) u2) (tSort sC)
    × spec Γ (type_of_constructor mdecl cdecl (i, k) u)
             (type_of_constructor mdecl cdecl (i, k) u2) (tSort sC)
    × spec Γ (tConstruct i k u) (tConstruct i k u2) (type_of_constructor mdecl cdecl (i, k) u).
Proof using wfΣ gaps hAg.
  intros hd h1 h2 hcmp.
  destruct (PCUICCongrRight.typing_spine_inv h1) as [S1 [hc1 _]].
  destruct (PCUICCongrRight.typing_spine_inv h2) as [S2 [hc2 _]].
  pose proof (w := typing_wf_local h1).
  destruct (PCUICCongrRight.inversion_Construct hc1 _ _ _ eq_refl) as [md1 [id1 [cd1 [hd1 [cu _]]]]].
  destruct (PCUICCongrRight.inversion_Construct hc2 _ _ _ eq_refl) as [md2 [id2 [cd2 [hd2 [cu2 _]]]]].
  destruct (declared_constructor_uniq hd hd1) as [<- [<- <-]].
  destruct (declared_constructor_uniq hd hd2) as [<- [<- <-]].
  pose proof (hC := type_Construct Σ Γ i k u mdecl idecl cdecl w hd cu).
  pose proof (hC2 := type_Construct Σ Γ i k u2 mdecl idecl cdecl w hd cu2).
  pose proof (c := cumul_Construct typing Σ Γ Conv i k u u2 mdecl idecl cdecl w hd cu cu2 hcmp).
  destruct (hAg _ _ _ _ _ _ hC hC2 c) as [sC cT].
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cT) as [hT hT2].
  exists sC. exact (hT, (hT2, (cT, c))).
Qed.

Lemma inversion_CoFix_data {Γ mfix idx T} :
  typing Σ Γ (tCoFix mfix idx) T ->
  wf_local Σ Γ × cofix_guard Σ Γ mfix ×
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
  wf_cofixpoint Σ mfix.
Proof using Type.
  clear. intro h. remember (tCoFix mfix idx) as t eqn:et. revert mfix idx et.
  induction h; intros mfix0 idx0 et; try discriminate et.
  - noconf et. exact (a, (c, (a0, (a1, i)))).
  - exact (IHh1 _ _ et).
Qed.

Lemma inversion_Fix_data {Γ mfix idx T} :
  typing Σ Γ (tFix mfix idx) T ->
  wf_local Σ Γ × fix_guard Σ Γ mfix ×
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
  wf_fixpoint Σ mfix.
Proof using Type.
  clear. intro h. remember (tFix mfix idx) as t eqn:et. revert mfix idx et.
  induction h; intros mfix0 idx0 et; try discriminate et.
  - noconf et. exact (a, (f, (a0, (a1, i)))).
  - exact (IHh1 _ _ et).
Qed.

(** Two mutual blocks whose definitions are related type by type, and body by
    body once the fixpoint contexts are moved. *)
Lemma mfix_conv_assemble {Γ mfix mfix2} :
  wf_local Σ (Γ ,,, fix_context mfix) ->
  All2 (fun d d2 => (∑ s, spec Γ d.(dtype) d2.(dtype) (tSort s))
                    × (d.(rarg) = d2.(rarg))
                    × eq_binder_annot d.(dname) d2.(dname)) mfix mfix2 ->
  (#|fix_context mfix| = #|fix_context mfix2| ->
   ctx_move Σ (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix2) ->
   All2 (fun d d2 => spec (Γ ,,, fix_context mfix) d.(dbody) d2.(dbody)
                       (lift0 #|fix_context mfix| d.(dtype))) mfix mfix2) ->
  cumul_mfixpoint (fun Δ t v A => spec Δ t v A) Γ mfix mfix2.
Proof using wfΣ gaps.
  intros wfx htys hbods.
  pose proof (wfΓ := (All_local_env_app_inv wfx).1).
  assert (hdata : All2 (fun dn dold =>
          (∑ s, (cumulSpec0 typing Σ Γ Cumul dn.(dtype) dold.(dtype) (tSort s))
                × (Σ ;;; Γ |- dold.(dtype) : tSort s))
          × eq_binder_annot dn.(dname) dold.(dname)) mfix mfix2).
  { eapply All2_impl; [exact htys|]. intros d d2 [[s c] [_ e]].
    split; [|exact e]. exists s. split.
    - eapply cumulSpec0_change_pb; exact c.
    - exact (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ c).2. }
  pose proof (elen := All2_length htys).
  pose proof (hcx := cumul_ctx_fix_context_move (cumul_ctx_pb_refl wfΓ) wfx hdata).
  assert (hm : ctx_move Σ (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix2)).
  { split; [exact hcx|split; [exact wfx|]].
    apply ctx_bodies_eq_app_assumptions.
    - exact ctx_bodies_eq_refl.
    - now rewrite !fix_context_length.
    - apply PCUICAlgoConvSymFix.fix_context_assumptions.
    - apply PCUICAlgoConvSymFix.fix_context_assumptions. }
  pose proof (hb := hbods ltac:(now rewrite !fix_context_length) hm).
  unfold cumul_mfixpoint.
  set (Ξ := fix_context mfix) in *. clearbody Ξ.
  clear -htys hb. revert hb.
  induction htys as [|d d2 l l2 [[s c] [er en]] htys IH]; intro hb; depelim hb; constructor.
  - exists s. exact (c, (c0, (er, en))).
  - exact (IH hb).
Qed.

Lemma neutral_app_inv {Γ u nf2 nA2 nB2 na2 B s'} :
  normal_derivation Σ (nj_neutral Γ u (nfApp nf2 nA2 nB2 na2) B s') ->
  ∑ f2 a2 na0 A0 B0 s1 s2 S, (u = tApp f2 a2) × whne Σ Γ (tApp f2 a2)
    × normal_derivation Σ (nj_neutral Γ f2 nf2 (tProd na0 A0 B0) S)
    × deep_type Σ Γ A0 nA2 s1
    × deep_type Σ (Γ ,, vass na0 A0) B0 nB2 s2
    × deep_normal Σ Γ a2 na2 A0 nA2 s1.
Proof using Type.
  intro h. dependent induction h; eauto; try congruence.
  injection H as -> -> -> ->.
  do 8 eexists. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

Lemma neutral_proj_inv {Γ u p2 nr2 ns2 nc2 B s'} :
  normal_derivation Σ (nj_neutral Γ u (nfProj p2 nr2 ns2 nc2) B s') ->
  ∑ c2 T2 S2, (u = tProj p2 c2) × normal_derivation Σ (nj_neutral Γ c2 nc2 T2 S2).
Proof using Type.
  intro h. dependent induction h; eauto; try congruence.
  injection H as -> -> -> ->.
  do 3 eexists. split; [reflexivity|eassumption].
Qed.

Lemma nth_error_firstn_none {A} (l : list A) k i :
  nth_error l i = None -> nth_error (firstn k l) i = None.
Proof.
  intro h. destruct (nth_error (firstn k l) i) eqn:e; [|reflexivity].
  apply nth_error_firstn in e. congruence.
Qed.

(** A neutral fixpoint application stays neutral on every prefix. *)
Lemma whne_fix_prefix {Γ mfix idx args} :
  whne Σ Γ (mkApps (tFix mfix idx) args) ->
  forall k, whne Σ Γ (mkApps (tFix mfix idx) (firstn k args)).
Proof using Type.
  clear. intro h. unfold whne in h.
  remember (nj_whne Γ (mkApps (tFix mfix idx) args)) as j eqn:ej.
  revert args ej. induction h; intros args0 ej kk; noconf ej.
  all: try (pose proof (f_equal head H) as eh; rewrite ?head_mkApps ?head_tapp in eh;
            cbn [head decompose_app decompose_app_rec] in eh; discriminate eh).
  - exfalso. pose proof (f_equal head H) as eh. rewrite head_tapp head_mkApps in eh.
    unfold isFixApp in e. rewrite eh in e. discriminate e.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh1 eh2]. noconf eh1. subst.
    now apply dn_whne_fix_undef.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh1 eh2]. noconf eh1. subst.
    eapply dn_whne_fix_short; [eassumption|]. now apply nth_error_firstn_none.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh1 eh2]. noconf eh1. subst.
    destruct (nth_error (firstn kk args0) narg) eqn:ef.
    + pose proof (ef' := nth_error_firstn _ _ _ _ _ ef). rewrite e0 in ef'. noconf ef'.
      eapply dn_whne_fix_stuck; eassumption.
    + eapply dn_whne_fix_short; eassumption.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [eh1 eh2]. noconf eh1. subst.
    destruct (nth_error (firstn kk args0) narg) eqn:ef.
    + eapply dn_whne_fix_irrel; eassumption.
    + eapply dn_whne_fix_short; eassumption.
Qed.

Lemma spine_rel_decl_ne {Γ T args args' T'} :
  spine_rel Γ T args args' T' ->
  forall h h', decl_ne Σ Γ h h' T ->
  (forall k, whne Σ Γ (mkApps h (firstn k args))) ->
  (forall k, whne Σ Γ (mkApps h' (firstn k args'))) ->
  decl_ne Σ Γ (mkApps h args) (mkApps h' args') T'.
Proof using Type.
  induction 1 as [T|na A B a a' args args' T s hP ca sr IH|T U s args args' T' hT hU c sr IH];
    intros h h' dh w w'.
  - exact dh.
  - cbn. apply IH.
    + exact (dne_App Σ Γ h h' a a' na A B s hP dh ca (w 1) (w' 1)).
    + intro k. exact (w (S k)).
    + intro k. exact (w' (S k)).
  - apply IH; [|exact w|exact w'].
    exact (dne_conv Σ Γ h h' T U s dh hU c).
Qed.

Lemma neutral_fix_inv {Γ u idx2 nds2 ns2 B s'} :
  normal_derivation Σ (nj_neutral Γ u (nfFix idx2 nds2 ns2) B s') ->
  ∑ mfix2 decl2 args2 A2 s2, (u = mkApps (tFix mfix2 idx2) args2)
    × (nth_error mfix2 idx2 = Some decl2)
    × typing Σ Γ (mkApps (tFix mfix2 idx2) args2) A2
    × typing Σ Γ A2 (tSort s2)
    × whne Σ Γ (mkApps (tFix mfix2 idx2) args2)
    × normal_derivation Σ (nj_mfix Γ (fix_context mfix2) mfix2 nds2)
    × normal_derivation Σ (nj_spine Γ decl2.(dtype) args2 ns2 A2).
Proof using Type.
  intro h. dependent induction h; eauto; try congruence.
  injection H as -> -> ->.
  do 5 eexists. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

Lemma All2i_lower {A B} {P : nat -> A -> B -> Type} {n l l'} :
  All2i P n l l' -> All2i (fun i x y => (n <= i) × P i x y) n l l'.
Proof.
  induction 1; constructor.
  - split; [lia|assumption].
  - eapply All2i_impl; [exact IHX|]. intros i0 x0 y0 [h0 p0]. split; [lia|exact p0].
Qed.

Lemma neutral_case_rel_inv {Γ u ind npar r ni np2 nctx2 nret2 nbs2 nc2 B s'} :
  inductive_relevance Σ ind = Some Relevant ->
  normal_derivation Σ (nj_neutral Γ u (nfCase ind npar r ni np2 nctx2 nret2 nbs2 nc2 nfNil) B s') ->
  ∑ ci2 p2 c2 brs2 mdecl2 idecl2 indices2 ps2 si2 T2,
    (u = tCase ci2 p2 c2 brs2) × (ci2.(ci_ind) = ind) × (ci2.(ci_npar) = npar)
    × (ci2.(ci_relevance) = r) × (ni = normal_instance p2.(puinst))
    × declared_inductive Σ ci2.(ci_ind) mdecl2 idecl2
    × typing Σ Γ (tCase ci2 p2 c2 brs2) (case_result_type ci2 mdecl2 idecl2 p2 indices2 c2)
    × normal_derivation Σ (nj_spine Γ (idecl2.(ind_type)@[p2.(puinst)]) p2.(pparams) np2 T2)
    × normal_derivation Σ (nj_type (Γ ,,, case_predicate_context ci2.(ci_ind) mdecl2 idecl2 p2)
        p2.(preturn) nret2 ps2)
    × normal_derivation Σ (nj_branches Γ ci2 mdecl2 idecl2 p2 0 idecl2.(ind_ctors) brs2 nbs2)
    × normal_derivation Σ (nj_neutral Γ c2 nc2
        (mkApps (tInd ci2.(ci_ind) p2.(puinst)) (p2.(pparams) ++ indices2)) si2).
Proof using Type.
  intros hrel h. dependent induction h; eauto; try congruence.
  injection H as e1 e2 e3 e4 e5 e6 e7 e8 e9. subst.
  do 10 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

Lemma spine_rel_all3 {Γ T l l' T'} :
  spine_rel Γ T l l' T' -> ∑ tys, All3 (fun a a' A => spec Γ a a' A) l l' tys.
Proof using Type.
  induction 1 as [T|na A B a a' args args' T s hP ca sr IH|T U s args args' T' hT hU c sr IH].
  - exists []. constructor.
  - destruct IH as [tys h]. exists (A :: tys). now constructor.
  - exact IH.
Qed.

Lemma ind_type_conv {Γ i u u2 mdecl idecl} :
  wf_local Σ Γ -> declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u2 ->
  cmp_universe_instance (compare_universe Σ Conv) u u2 ->
  ∑ sI, typing Σ Γ (idecl.(ind_type)@[u]) (tSort sI)
    × typing Σ Γ (idecl.(ind_type)@[u2]) (tSort sI)
    × spec Γ (idecl.(ind_type)@[u]) (idecl.(ind_type)@[u2]) (tSort sI).
Proof using wfΣ gaps hAg.
  intros w hd cu cu2 hcmp.
  pose proof (hI := type_Ind Σ Γ i u mdecl idecl w hd cu).
  pose proof (hI2 := type_Ind Σ Γ i u2 mdecl idecl w hd cu2).
  pose proof (c := cumul_Ind typing Σ Γ Conv i u u2 mdecl idecl w hd cu cu2 hcmp).
  destruct (hAg _ _ _ _ _ _ hI hI2 c) as [sI cT].
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cT) as [hT hT2].
  exists sI. exact (hT, (hT2, cT)).
Qed.

Lemma branches_to_cumul {Γ ci mdecl idecl p p2} k ctors brs brs2 :
  All2i (fun k' cdecl br => ∑ br2 s,
    let cb := case_branch_type ci.(ci_ind) mdecl idecl p br
                (case_predicate_term ci mdecl idecl p) k' cdecl in
    let cb2 := case_branch_type ci.(ci_ind) mdecl idecl p2 br2
                (case_predicate_term ci mdecl idecl p2) k' cdecl in
    (nth_error brs2 (k' - k) = Some br2) ×
    spec (Γ ,,, cb.1) cb.2 cb2.2 (tSort s) ×
    spec (Γ ,,, cb.1) br.(bbody) br2.(bbody) cb.2) k ctors brs ->
  All2i (fun _ cdecl br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)) k ctors brs ->
  All2i (fun _ cdecl br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)) k ctors brs2 ->
  ∑ typs, All3 (cumul_branch (fun Δ t v A => spec Δ t v A) Γ p) brs brs2 typs.
Proof using Type.
  intros h e1. revert brs2 h.
  induction e1 as [k|k cdecl br ctors brs eb tl IH]; intros brs2 h e2.
  - depelim e2. exists []. constructor.
  - destruct brs2 as [|br2x brs2x]; [exfalso; depelim e2|].
    depelim e2. depelim h.
    match goal with hh : eq_context_upto_names (bcontext br2x) _ |- _ => rename hh into eb2 end.
    match goal with hh : All2i _ (S k) ctors brs2x |- _ => rename hh into e2t end.
    destruct s as [br2' [s [hn [_ hb]]]]. rewrite Nat.sub_diag in hn. cbn in hn. noconf hn.
    assert (tl' : All2i (fun k' cdecl br => ∑ br2 s,
      let cb := case_branch_type ci.(ci_ind) mdecl idecl p br
                  (case_predicate_term ci mdecl idecl p) k' cdecl in
      let cb2 := case_branch_type ci.(ci_ind) mdecl idecl p2 br2
                  (case_predicate_term ci mdecl idecl p2) k' cdecl in
      (nth_error brs2x (k' - S k) = Some br2) ×
      spec (Γ ,,, cb.1) cb.2 cb2.2 (tSort s) ×
      spec (Γ ,,, cb.1) br.(bbody) br2.(bbody) cb.2) (S k) ctors brs).
    { eapply All2i_impl; [exact (All2i_lower h)|]. intros k' c' b' [hle [b2 [s2 [hn2 rest]]]].
      exists b2, s2. split; [|exact rest].
      replace (k' - k) with (S (k' - S k)) in hn2 by lia. exact hn2. }
    destruct (IH _ tl' e2t) as [typs h3].
    exists ((case_branch_type ci.(ci_ind) mdecl idecl p br
               (case_predicate_term ci mdecl idecl p) k cdecl).2 :: typs).
    constructor; [|exact h3].
    split.
    + eapply alpha_eq_trans; [exact eb|]. exact (PCUICChainProdInj.eq_context_upto_names_sym eb2).
    + cbn. rewrite -(case_branch_context_eq eb). exact hb.
Qed.

Lemma sort_type_conv {Γ S U B nB s'} :
  typing Σ Γ (tSort S) (tSort U) -> deep_type_whnf Σ Γ B nB s' ->
  eqbN (nfSort S) nB -> spec Γ (tSort S) B (tSort U).
Proof using wfΣ gaps hAg.
  intros t hB e. unfold deep_type_whnf in hB.
  depelim hB; try nf_discr.
  2: neutral_absurd.
  cbn in e. apply normal_sort_eqb_spec in e.
  pose proof (c := cumul_Sort typing Σ Γ Conv S s (typing_wf_local t) (inversion_Sort_wf t)
                     (inversion_Sort_wf t0) e).
  exact (spec_align gaps hAg t c).
Qed.

Lemma normal_sprop_proof {Γ t n A nA} :
  normal_derivation Σ (nj_normal Γ t n A nA sProp) -> n = nfProof nA.
Proof using Type.
  intro h. depelim h; [reflexivity|discriminate].
Qed.

Lemma neutral_case_empty_inv {Γ u ind npar r ni np2 nctx2 nret2 nbs2 nc2 B s'} :
  inductive_relevance Σ ind = Some Irrelevant ->
  normal_derivation Σ (nj_neutral Γ u (nfCase ind npar r ni np2 nctx2 nret2 nbs2 nc2 nfNil) B s') ->
  ∑ ci2 p2 c2 mdecl2 idecl2 indices2 ps2 nI2 T2,
    (u = tCase ci2 p2 c2 []) × (ci2.(ci_ind) = ind) × (ci2.(ci_npar) = npar)
    × (ci2.(ci_relevance) = r) × (ni = normal_instance p2.(puinst))
    × declared_inductive Σ ci2.(ci_ind) mdecl2 idecl2 × (idecl2.(ind_ctors) = [])
    × typing Σ Γ (tCase ci2 p2 c2 []) (case_result_type ci2 mdecl2 idecl2 p2 indices2 c2)
    × normal_derivation Σ (nj_spine Γ (idecl2.(ind_type)@[p2.(puinst)]) p2.(pparams) np2 T2)
    × normal_derivation Σ (nj_type (Γ ,,, case_predicate_context ci2.(ci_ind) mdecl2 idecl2 p2)
        p2.(preturn) nret2 ps2)
    × normal_derivation Σ (nj_normal Γ c2 nc2
        (mkApps (tInd ci2.(ci_ind) p2.(puinst)) (p2.(pparams) ++ indices2)) nI2 sProp).
Proof using Type.
  intros hrel h. dependent induction h; eauto; try congruence.
  injection H as e1 e2 e3 e4 e5 e6 e7 e8 e9. subst.
  do 9 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

Lemma neutral_case_irrel_inv {Γ u ind npar r ni np2 nctx2 nret2 nbs2 nc2 nl2 nr2 B s'} :
  normal_derivation Σ (nj_neutral Γ u
    (nfCase ind npar r ni np2 nctx2 nret2 nbs2 nc2 (nfCons nl2 (nfCons nr2 nfNil))) B s') ->
  ∑ ci2 p2 c2 brs2 (d2 : irrelevant_case_data Σ Γ ci2 p2 c2 brs2) ps2 nI2 T2,
    (u = tCase ci2 p2 c2 brs2) × (ci2.(ci_ind) = ind) × (ci2.(ci_npar) = npar)
    × (ci2.(ci_relevance) = r) × (ni = normal_instance p2.(puinst))
    × normal_derivation Σ (nj_type (ic_context d2) (ic_left d2) nl2 d2.(ic_sort))
    × normal_derivation Σ (nj_type (ic_context d2) (ic_right d2) nr2 d2.(ic_sort))
    × (normal_form_eqb Σ nl2 nr2 = false)
    × normal_derivation Σ (nj_spine Γ (d2.(ic_idecl).(ind_type)@[p2.(puinst)]) p2.(pparams) np2 T2)
    × normal_derivation Σ (nj_type (Γ ,,, case_predicate_context ci2.(ci_ind) d2.(ic_mdecl) d2.(ic_idecl) p2)
        p2.(preturn) nret2 ps2)
    × normal_derivation Σ (nj_branches Γ ci2 d2.(ic_mdecl) d2.(ic_idecl) p2 0
        [d2.(ic_cdecl)] [d2.(ic_branch)] nbs2)
    × normal_derivation Σ (nj_normal Γ c2 nc2
        (mkApps (tInd ci2.(ci_ind) p2.(puinst)) (p2.(pparams) ++ d2.(ic_indices))) nI2 sProp).
Proof using Type.
  intros h. dependent induction h; eauto; try congruence.
  injection H as e1 e2 e3 e4 e5 e6 e7 e8 e9 e10. subst.
  do 8 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

Lemma nf_two_shape {phi nl nr ts} :
  normal_form_eqb phi (nfCons nl (nfCons nr nfNil)) ts = true ->
  ∑ nl2 nr2, ts = nfCons nl2 (nfCons nr2 nfNil).
Proof using Type.
  intro h. destruct ts as [| | | | | | | | | | | | | | | | | | |a ts]; cbn in h; try discriminate h.
  destruct ts as [| | | | | | | | | | | | | | | | | | |b ts]; cbn in h;
    rewrite ?andb_false_r in h; try discriminate h.
  destruct ts; cbn in h; rewrite ?andb_false_r in h; try discriminate h.
  eauto.
Qed.

Lemma prod_telescope_nil {Γ T tys U} :
  PCUICRecordEta.prod_telescope (Σ := Σ) Γ T [] tys U -> tys = [].
Proof using Type.
  intro h. remember [] as l eqn:el. induction h; try discriminate el; auto.
Qed.

(** A declarative spine comparison, read at the domains of a syntactic
    telescope of the same type. *)
Lemma spine_rel_telescope {Γ T l l' T'} :
  spine_rel Γ T l l' T' ->
  forall T0 tys U s, PCUICRecordEta.prod_telescope (Σ := Σ) Γ T0 l tys U ->
  typing Σ Γ T (tSort s) -> typing Σ Γ T0 (tSort s) -> spec Γ T T0 (tSort s) ->
  All3 (fun a a' A => spec Γ a a' A) l l' tys.
Proof using wfΣ gaps hInj hAg.
  induction 1 as [T|na A B a a' args args' T s hP ca sr IH|T U s args args' T' hT hU c sr IH].
  - intros T0 tys U s hp _ _ _. rewrite (prod_telescope_nil hp). constructor.
  - intros T0 tys U s1 hp. remember (a :: args) as l eqn:el.
    induction hp as [T0|na0 A0 B0 a0 l tys U hp _|na0 a0 A0 t0 s0 l tys U hj ht hp IHp];
      intros hT hT0 cT; try discriminate el.
    + injection el as ea el. subst a0 l.
      pose proof (agree := hInj Γ Conv _ _ s1 s1 s1 (dn_whnf_prod Σ Γ _ _ _)
                             (dn_whnf_prod Σ Γ _ _ _) hT hT0 cT).
      destruct (deep_product_agreement agree) as [[ena [sA cA]] [sB cB]].
      pose proof (hA0 := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cA).2).
      pose proof (carg := cumul_Cumul typing Σ Γ Conv a a' A A0 sA ca hA0 cA).
      pose proof (ha := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ ca).1).
      pose proof (cBa := cumulSpec0_subst0_sort gaps cB (spec_refl ha)).
      destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cBa) as [hBa hB0a].
      constructor; [exact carg|].
      exact (IH _ _ _ _ hp hBa hB0a cBa).
    + subst l.
      pose proof (c2 := zeta_type_conv hT0).
      pose proof (hTb := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ c2).2).
      exact (IHp eq_refl hT hTb (spec_trans gaps cT c2)).
  - intros T0 tys U0 s1 hp hT1 hT0 cT.
    pose proof (c' := spec_trans_align gaps hAg hU (spec_sym c) cT).
    exact (IH _ _ _ _ hp hU (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ c').2 c').
Qed.

Lemma All3_app_r {A B C} {P : A -> B -> C -> Type} {l1 l2 m1 m2 n1 n2} :
  #|l1| = #|m1| -> #|l1| = #|n1| ->
  All3 P (l1 ++ l2) (m1 ++ m2) (n1 ++ n2) -> All3 P l2 m2 n2.
Proof using Type.
  induction l1 as [|x l1 IH] in m1, n1 |- *; intros e1 e2 h.
  - destruct m1, n1; try discriminate. exact h.
  - destruct m1, n1; try discriminate. depelim h. cbn in e1, e2. apply (IH m1 n1); [lia|lia|exact h].
Qed.

Lemma mkApps_ind_not_prod {i u args na A B} : mkApps (tInd i u) args <> tProd na A B.
Proof using Type.
  destruct args using rev_ind; [discriminate|]. rewrite mkApps_app. discriminate.
Qed.

Lemma ctor_type_conv_record {Γ p mdecl idecl cdecl pdecl u u2 args args2 t t2} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  typing Σ Γ t (mkApps (tInd p.(proj_ind) u) args) ->
  typing Σ Γ t2 (mkApps (tInd p.(proj_ind) u2) args2) ->
  cmp_universe_instance (compare_universe Σ Conv) u u2 ->
  ∑ sC, typing Σ Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) u) (tSort sC)
    × typing Σ Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) u2) (tSort sC)
    × spec Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) u)
             (type_of_constructor mdecl cdecl (p.(proj_ind), 0) u2) (tSort sC).
Proof using wfΣ gaps hAg.
  intros hd ht ht2 hcmp.
  pose proof (gv := validity_global_of (wfΣ := wfΣ)).
  pose proof (hc := proj1 hd).
  destruct (PCUICIndSpine.ind_spine_inversion gv Γ _ u args mdecl idecl t (proj1 hc) ht) as [cu _].
  destruct (PCUICIndSpine.ind_spine_inversion gv Γ _ u2 args2 mdecl idecl t2 (proj1 hc) ht2) as [cu2 _].
  pose proof (w := typing_wf_local ht).
  pose proof (hC := type_Construct Σ Γ _ 0 u mdecl idecl cdecl w hc cu).
  pose proof (hC2 := type_Construct Σ Γ _ 0 u2 mdecl idecl cdecl w hc cu2).
  pose proof (c := cumul_Construct typing Σ Γ Conv _ 0 u u2 mdecl idecl cdecl w hc cu cu2 hcmp).
  destruct (hAg _ _ _ _ _ _ hC hC2 c) as [sC cT].
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cT) as [hT hT2].
  exists sC. exact (hT, (hT2, cT)).
Qed.

(** [toConv]: what equal normal forms say about the subjects of two
    derivations of the same judgment form. *)
Definition to_conv_prop (j : normalization_judgment) : Type :=
  match j with
  | nj_type Γ A nA s => forall B nB s',
      deep_type Σ Γ B nB s' -> eqbN nA nB -> spec Γ A B (tSort s)
  | nj_type_whnf Γ A nA s => forall B nB s',
      deep_type_whnf Σ Γ B nB s' -> eqbN nA nB -> spec Γ A B (tSort s)
  | nj_normal Γ t n A nA s =>
      (forall B nB s', deep_type Σ Γ B nB s' -> eqbN nA nB -> spec Γ A B (tSort s)) ×
      (forall u m B nB s',
        deep_normal Σ Γ u m B nB s' -> eqbN n m -> spec Γ A B (tSort s) -> spec Γ t u A)
  | nj_normal_whnf Γ t n A nA s =>
      (forall B nB s', deep_type_whnf Σ Γ B nB s' -> eqbN nA nB -> spec Γ A B (tSort s)) ×
      (forall u m B nB s',
        deep_normal_whnf Σ Γ u m B nB s' -> eqbN n m -> spec Γ A B (tSort s) -> spec Γ t u A)
  | nj_neutral Γ t n A s => forall u m B s',
      normal_derivation Σ (nj_neutral Γ u m B s') -> eqbN n m -> decl_ne Σ Γ t u A
  | nj_spine Γ T args ns T' => forall T2 args2 ns2 T2' s,
      normal_derivation Σ (nj_spine Γ T2 args2 ns2 T2') -> eqbN ns ns2 ->
      typing Σ Γ T (tSort s) -> typing Σ Γ T2 (tSort s) -> spec Γ T T2 (tSort s) ->
      spine_rel Γ T args args2 T' × ∑ sE, spec Γ T' T2' (tSort sE)
  | nj_branches Γ ci mdecl idecl p k ctors brs n => forall p2 brs2 n2,
      normal_derivation Σ (nj_branches Γ ci mdecl idecl p2 k ctors brs2 n2) -> eqbN n n2 ->
      (forall k' cdecl br br2, k <= k' -> nth_error ctors (k' - k) = Some cdecl ->
         nth_error brs (k' - k) = Some br -> nth_error brs2 (k' - k) = Some br2 ->
         ctx_move Σ (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br
                              (case_predicate_term ci mdecl idecl p) k' cdecl).1)
                    (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p2 br2
                              (case_predicate_term ci mdecl idecl p2) k' cdecl).1)) ->
      All2i (fun k' cdecl br => ∑ br2 s,
        let cb := case_branch_type ci.(ci_ind) mdecl idecl p br
                    (case_predicate_term ci mdecl idecl p) k' cdecl in
        let cb2 := case_branch_type ci.(ci_ind) mdecl idecl p2 br2
                    (case_predicate_term ci mdecl idecl p2) k' cdecl in
        (nth_error brs2 (k' - k) = Some br2) ×
        spec (Γ ,,, cb.1) cb.2 cb2.2 (tSort s) ×
        spec (Γ ,,, cb.1) br.(bbody) br2.(bbody) cb.2) k ctors brs
  | nj_mfix Γ Ξ defs n => forall Ξ2 defs2 n2,
      normal_derivation Σ (nj_mfix Γ Ξ2 defs2 n2) -> eqbN n n2 ->
      All2 (fun d d2 => (∑ s, spec Γ d.(dtype) d2.(dtype) (tSort s))
                        × (d.(rarg) = d2.(rarg))
                        × eq_binder_annot d.(dname) d2.(dname)) defs defs2
      × (#|Ξ| = #|Ξ2| -> ctx_move Σ (Γ ,,, Ξ) (Γ ,,, Ξ2) ->
         All2 (fun d d2 => spec (Γ ,,, Ξ) d.(dbody) d2.(dbody) (lift0 #|Ξ| d.(dtype)))
           defs defs2)
  | _ => unit
  end.

Lemma normal_derivation_to_conv j (h : normal_derivation Σ j) : to_conv_prop j.
Proof.
  induction h; cbn [to_conv_prop]; try exact tt.
  - (* dn_type_red *)
    intros B nB s' hB e. unfold deep_type in hB. depelim hB.
    depelim h1. depelim hB1.
    pose proof (ih := IHh2 _ _ _ hB2 e).
    exact (spec_trans_align gaps hAg t (spec_trans_align gaps hAg t c ih) (spec_sym c0)).
  - (* dn_type_sort *)
    intros B nB s' hB e. unfold deep_type_whnf in hB. depelim hB; try nf_discr.
    2: neutral_absurd.
    cbn in e. apply normal_sort_eqb_spec in e.
    pose proof (c := cumul_Sort typing Σ Γ Conv s s0 (typing_wf_local t) (inversion_Sort_wf t)
                       (inversion_Sort_wf t0) e).
    exact (spec_align gaps hAg t c).
  - (* dn_type_prod *)
    intros B2 nB2 s' hB e. unfold deep_type_whnf in hB. depelim hB; try nf_discr.
    2: neutral_absurd.
    cbn [to_conv_prop] in IHh1, IHh2.
    cbn in e. move/andP: e => [/andP [er eA] eB].
    pose proof (er' := eqb_relevance er).
    pose proof (cA := IHh1 _ _ _ hB1 eA).
    destruct (prod_inv t) as [t1 [t2 [hj hB]]].
    pose proof (hA := lift_vass_s_typing hj).
    pose proof (cA' := spec_align gaps hAg hA cA).
    pose proof (w := typing_wf_local hB).
    pose proof (hB2' := move_vass_deriv (j := nj_type _ _ _ _) w er' cA'
                          (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cA').2 eq_refl hB2).
    cbn [nj_move] in hB2'.
    pose proof (cB := IHh2 _ _ _ hB2' eB).
    pose proof (cB' := spec_align gaps hAg hB cB).
    pose proof (c := cumul_Prod typing Σ Γ Conv na na0 A A0 B B0 t1 t2 er' hj cA' cB').
    exact (spec_align gaps hAg t c).
  - (* dn_type_ind *)
    intros B nB s' hB e. unfold deep_type_whnf in hB. cbn [to_conv_prop] in IHh.
    depelim hB; try nf_discr; try neutral_absurd.
    cbn in e. move/andP: e => [/andP [ei eu] ens]. apply eqb_eq in ei. subst i0.
    destruct (declared_inductive_uniq d d0) as [<- <-].
    apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
    destruct (ind_head_conv d t t0 eu) as [sI [hI [hI2 [cI ch]]]].
    destruct (IHh _ _ _ _ _ hB ens hI hI2 cI) as [sr _].
    exact (spec_align gaps hAg t (spine_rel_mkApps sr _ _ ch)).
  - (* dn_type_neutral *)
    intros B nB s' hB e. unfold deep_type_whnf in hB. cbn [to_conv_prop] in IHh2.
    depelim hB; try neutral_absurd.
    exact (decl_ne_sound (IHh2 _ _ _ _ hB2 e)).
  - (* dn_normal_irrel *)
    split.
    { cbn [to_conv_prop] in IHh. exact IHh. }
    intros u m B nB s' hu e0 cAB. unfold deep_normal in hu.
    pose proof (hA := deep_type_typing _ _ _ _ _ h).
    depelim hu.
    + apply cumul_PI.
      * exact t0.
      * exact (typing_retype t2 hA (spec_sym cAB)).
      * exists sProp. split; [exact hA|reflexivity].
    + exfalso. depelim hu1.
      pose proof (hB := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cAB).2).
      pose proof (ep := sort_prop_agree gaps hProof hB t1 (spec_refl hB)).
      rewrite e in ep. discriminate ep.
  - (* dn_normal_red *)
    split.
    { intros B0 nB0 s0' hB e0. unfold deep_type in hB. cbn [to_conv_prop] in IHh3.
      depelim hB. pose proof h1 as h1'. depelim h1'. depelim hB1.
      pose proof (ih := IHh3.1 _ _ _ hB2 e0).
      exact (spec_trans_align gaps hAg t1 (spec_trans_align gaps hAg t1 c0 ih) (spec_sym c)). }
    intros u m B nB s' hu e0 cAB. unfold deep_normal in hu. cbn [to_conv_prop] in IHh3.
    depelim h1. depelim h2.
    depelim hu.
    + exfalso.
      pose proof (hB := deep_type_typing _ _ _ _ _ hu).
      pose proof (ep := sort_prop_agree gaps hProof t0 hB cAB).
      rewrite e in ep. discriminate ep.
    + depelim hu1. depelim hu2.
      pose proof (cA'B' := spec_trans_align gaps hAg t2 (spec_sym c)
                             (spec_trans_align gaps hAg t0 cAB c1)).
      pose proof (ih := IHh3.2 _ _ _ _ _ hu3 e1 cA'B').
      pose proof (htA := typing_retype t3 t0 (spec_sym c)).
      exact (spec_trans_align gaps hAg htA
               (spec_trans_align gaps hAg htA c0 ih) (spec_sym c2)).
  - (* dn_normal_sort *)
    split.
    { intros B0 nB0 s0' hB e0. exact (sort_type_conv t0 hB e0). }
    intros u m B nB s' hu e cAB. unfold deep_normal_whnf in hu.
    depelim hu; try nf_discr; try neutral_absurd.
    cbn in e. apply normal_sort_eqb_spec in e.
    pose proof (c := cumul_Sort typing Σ Γ Conv s s0 (typing_wf_local t) (inversion_Sort_wf t)
                       (inversion_Sort_wf t1) e).
    exact (spec_align gaps hAg t c).
  - (* dn_normal_prod *)
    split.
    { intros B0 nB0 s0' hB e0. exact (sort_type_conv t0 hB e0). }
    intros u m B2 nB2 s' hu e cAB. unfold deep_normal_whnf in hu.
    depelim hu; try nf_discr; try neutral_absurd.
    cbn [to_conv_prop] in IHh1, IHh2.
    cbn in e. move/andP: e => [/andP [er eA] eB].
    pose proof (er' := eqb_relevance er).
    pose proof (cA := IHh1 _ _ _ hu1 eA).
    destruct (prod_inv t) as [t1' [t2' [hj hB]]].
    pose proof (hA := lift_vass_s_typing hj).
    pose proof (cA' := spec_align gaps hAg hA cA).
    pose proof (w := typing_wf_local hB).
    pose proof (hu2' := move_vass_deriv (j := nj_type _ _ _ _) w er' cA'
                          (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cA').2 eq_refl hu2).
    cbn [nj_move] in hu2'.
    pose proof (cB := IHh2 _ _ _ hu2' eB).
    pose proof (cB' := spec_align gaps hAg hB cB).
    pose proof (c := cumul_Prod typing Σ Γ Conv na na0 A A0 B B0 t1' t2' er' hj cA' cB').
    exact (spec_align gaps hAg t c).
  - (* dn_normal_fun *)
    split.
    { intros B3 nB3 s' hB e. unfold deep_type_whnf in hB. depelim hB; try nf_discr.
      2: neutral_absurd.
      cbn [to_conv_prop] in IHh1, IHh2.
      cbn in e. move/andP: e => [/andP [er eA] eB].
      pose proof (er' := eqb_relevance er).
      pose proof (cA := IHh1 _ _ _ hB1 eA).
      destruct (prod_inv t0) as [u1 [u2 [hj hB]]].
      pose proof (hA := lift_vass_s_typing hj).
      pose proof (cA' := spec_align gaps hAg hA cA).
      pose proof (w := typing_wf_local hB).
      pose proof (hB2' := move_vass_deriv (j := nj_type _ _ _ _) w er' cA'
                            (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cA').2 eq_refl hB2).
      cbn [nj_move] in hB2'.
      pose proof (cB := IHh2 _ _ _ hB2' eB).
      pose proof (cB' := spec_align gaps hAg hB cB).
      pose proof (c := cumul_Prod typing Σ Γ Conv na na0 A A0 B B0 u1 u2 er' hj cA' cB').
      exact (spec_align gaps hAg t0 c). }
    intros u m B2 nB2 s' hu e cAB. unfold deep_normal_whnf in hu.
    depelim hu; try nf_discr; try neutral_absurd.
    cbn [to_conv_prop] in IHh1, IHh2, IHh3.
    cbn in e. move/andP: e => [/andP [/andP [er eA] eB] ef].
    pose proof (er' := eqb_relevance er).
    pose proof (cA := IHh1 _ _ _ hu1 eA).
    pose proof (w := typing_wf_local (deep_type_typing _ _ _ _ _ h2)).
    pose proof (hA0 := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cA).2).
    pose proof (hu2' := move_vass_deriv (j := nj_type _ _ _ _) w er' cA hA0 eq_refl hu2).
    cbn [nj_move] in hu2'.
    pose proof (cB := IHh2 _ _ _ hu2' eB).
    pose proof (hu3' := move_vass_deriv (j := nj_normal _ _ _ _ _ _) w er' cA hA0 eq_refl hu3).
    cbn [nj_move] in hu3'.
    pose proof (cbody := IHh3.2 _ _ _ _ _ hu3' ef cB).
    pose proof (hut := typing_retype t1 t0 (spec_sym cAB)).
    destruct (prod_inv t0) as [s1' [s2' [hj _]]].
    exact (cumul_η_fun typing Σ Γ Conv na f u A B (lift_vass_s_vass hj) t hut cbody).
  - (* dn_normal_ind *)
    split.
    { intros B0 nB0 s0' hB e0. exact (sort_type_conv t0 hB e0). }
    intros u2 m B nB s' hu e cAB. unfold deep_normal_whnf in hu. cbn [to_conv_prop] in IHh.
    depelim hu; try nf_discr; try neutral_absurd.
    cbn in e. move/andP: e => [/andP [ei eu] ens]. apply eqb_eq in ei. subst i0.
    destruct (declared_inductive_uniq d d0) as [<- <-].
    apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
    destruct (ind_head_conv d t t1 eu) as [sI [hI [hI2 [cI ch]]]].
    destruct (IHh _ _ _ _ _ hu ens hI hI2 cI) as [sr _].
    exact (spec_align gaps hAg t (spine_rel_mkApps sr _ _ ch)).
  - (* dn_normal_construct *)
    split.
    { cbn [to_conv_prop] in IHh1. exact IHh1. }
    intros u2 m B nB s' hu en cAB. unfold deep_normal_whnf in hu. cbn [to_conv_prop] in IHh2.
    depelim hu; try nf_discr; try neutral_absurd.
    + cbn in en. move/andP: en => [/andP [/andP [ei ek] eu] ens].
      apply eqb_eq in ei. apply eqb_eq in ek. subst i0 k0.
      destruct (declared_constructor_uniq d d0) as [<- [<- <-]].
      apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
      destruct (ctor_head_conv d t t0 eu) as [sC [hC [hC2 [cC ch]]]].
      destruct (IHh2 _ _ _ _ _ hu2 ens hC hC2 cC) as [sr _].
      exact (spec_align gaps hAg t (spine_rel_mkApps sr _ _ ch)).
    + exfalso. cbn in en. move/andP: en => [/andP [/andP [ei ek] _] _].
      apply eqb_eq in ei. apply eqb_eq in ek. subst i k.
      destruct d0 as [d0 [hp _]].
      destruct (declared_constructor_uniq d d0) as [<- [<- <-]].
      rewrite e in hp. destruct (proj_arg p); discriminate hp.
  - (* dn_normal_record *)
    split.
    { cbn [to_conv_prop] in IHh1. exact IHh1. }
    intros u2 m B nB s' hu en cAB. unfold deep_normal_whnf in hu. cbn [to_conv_prop] in IHh2.
    depelim hu; try nf_discr; try neutral_absurd.
    + exfalso. cbn in en. move/andP: en => [/andP [/andP [ei ek] _] _].
      apply eqb_eq in ei. apply eqb_eq in ek. subst i k.
      destruct d as [dc [hp _]].
      destruct (declared_constructor_uniq dc d0) as [<- [<- <-]].
      rewrite e in hp. destruct (proj_arg p); discriminate hp.
    + cbn in en. move/andP: en => [/andP [/andP [ei _] eu] ens].
      apply eqb_eq in ei.
      apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
      pose proof (dc0 := proj1 d0). rewrite -ei in dc0 t2 hu2 cAB.
      destruct (declared_constructor_uniq (proj1 d) dc0) as [<- [<- <-]].
      pose proof (hlen := record_npars (wfΣ := wfΣ) hIndLF hCtorLF d (mapi_length _ _) h2
                            (fun _ _ _ => mkApps_ind_not_prod)).
      pose proof (hlen0 := record_npars (wfΣ := wfΣ) hIndLF hCtorLF d (mapi_length _ _) hu2
                            (fun _ _ _ => mkApps_ind_not_prod)).
      destruct (ctor_type_conv_record d t0 t2 eu) as [sC [hC [hC2 cC]]].
      destruct (IHh2 _ _ _ _ _ hu2 ens hC hC2 cC) as [srp _].
      destruct (hCtorParams Γ p mdecl idecl cdecl pdecl u args t d hlen t0) as [ptys [T [hpar hargs]]].
      pose proof (hfields := hRecordProjs Γ p mdecl idecl cdecl pdecl u args t ptys T d hlen t0 hpar).
      pose proof (sp := PCUICRecordEta.prod_telescope_app hpar hfields).
      pose proof (all3 := spine_rel_telescope srp _ _ _ _ sp hC hC (spec_refl hC)).
      pose proof (hlp := All2_length hargs).
      pose proof (projs3 := All3_app_r (l1 := args) (m1 := args0) (n1 := ptys)
                              ltac:(lia) ltac:(lia) all3).
      pose proof (hIT := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cAB).1).
      pose proof (u2r := typing_retype t2 hIT (spec_sym cAB)).
      pose proof (gv := validity_global_of (wfΣ := wfΣ)).
      destruct (PCUICIndSpine.ind_spine_inversion gv Γ _ u args mdecl idecl t (proj1 (proj1 d)) t0) as [hcu _].
      eapply cumul_η_record; [exact d|exact t0|exact u2r|].
      eapply (PCUICAlgoConvHybridRecord.cumulSpec_mkApps_telescope (wfΣ := wfΣ)) with (sp := sp).
      * exact (type_Construct Σ Γ p.(proj_ind) 0 u mdecl idecl cdecl
          (typing_wf_local t0) (proj1 d) hcu).
      * apply All2_app.
        -- eapply All2_impl; [exact hargs|]. intros ? ? h _. exact h.
        -- exact (PCUICRecordEta.type_projections (wfΣ := wfΣ) d hlen t0).
      * apply PCUICAlgoConvHybridRecord.All3_app_intro.
        -- clear -hargs. induction hargs; constructor; auto. now apply cumul_Refl.
        -- exact projs3.
      * apply cumul_Refl.
        exact (type_Construct Σ Γ p.(proj_ind) 0 u mdecl idecl cdecl
          (typing_wf_local t0) (proj1 d) hcu).
  - (* dn_normal_cofix *)
    split.
    { cbn [to_conv_prop] in IHh1. exact IHh1. }
    intros u2 m B nB s' hu en cAB. unfold deep_normal_whnf in hu. cbn [to_conv_prop] in IHh2, IHh3.
    depelim hu; try nf_discr; try neutral_absurd.
    cbn in en. move/andP: en => [/andP [ei ends] ens]. apply eqb_eq in ei. subst idx0.
    destruct (IHh2 _ _ _ hu2 ends) as [htys hbods].
    destruct (PCUICCongrRight.typing_spine_inv t) as [S1 [hc1 _]].
    destruct (PCUICCongrRight.typing_spine_inv t0) as [S2 [hc2 _]].
    destruct (inversion_CoFix_data hc1) as [wfΓ [g1 [tys1 [bods1 wf1]]]].
    destruct (inversion_CoFix_data hc2) as [_ [g2 [tys2 [bods2 wf2]]]].
    destruct (nth_error_all e bods1) as [hb _]. cbn in hb.
    pose proof (cm := mfix_conv_assemble (typing_wf_local hb) htys hbods).
    pose proof (hC := cumul_CoFix typing Σ Γ Conv mfix mfix0 idx decl e wfΓ g1 g2 tys1 bods1
                        tys2 bods2 wf1 wf2 cm).
    destruct (All2_nth_error_Some _ _ htys e) as [d' [e' [[sT cty] _]]].
    rewrite e1 in e'. noconf e'.
    destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cty) as [hty1 hty2].
    destruct (IHh3 _ _ _ _ _ hu3 ens hty1 hty2 cty) as [sr _].
    exact (spec_align gaps hAg t (spine_rel_mkApps sr _ _ hC)).
  - (* dn_normal_neutral *)
    split.
    { cbn [to_conv_prop] in IHh1. exact IHh1. }
    intros u m B nB s' hu en cAB. unfold deep_normal_whnf in hu.
    cbn [to_conv_prop] in IHh2.
    depelim hu; try nf_discr; try neutral_absurd.
    exact (decl_ne_sound (IHh2 _ _ _ _ hu2 en)).
  - (* dn_spine_nil *)
    intros T2 args2 ns2 T2' s hr e hT hT2 cT.
    destruct args2 as [|a2 args2'].
    + split; [constructor|]. exists s.
      exact (spec_trans gaps cT (spine_nil_end hr eq_refl s hT2)).
    + exfalso. destruct (spine_cons_inv hr) as (n & ns0 & _ & _ & _ & _ & -> & _).
      cbn in e. discriminate e.
  - (* dn_spine_cons *)
    cbn [to_conv_prop] in IHh1, IHh2.
    exact (spine_cons_right h1 IHh1.2 IHh2).
  - (* dn_spine_let *)
    intros T2 args2 ns2 T2' s hr e hT hT2 cT. cbn [to_conv_prop] in IHh.
    pose proof (c := zeta_type_conv hT).
    pose proof (hTb := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ c).2).
    destruct (IHh _ _ _ _ _ hr e hTb hT2 (spec_trans gaps (spec_sym c) cT)) as [sr ce].
    exact (sr_conv _ _ _ _ _ _ _ hT hTb c sr, ce).
  - (* dn_spine_step *)
    intros T2 args2 ns2 T2' sR hr e hT hT2 cT. cbn [to_conv_prop] in IHh2.
    pose proof (c' := spec_align gaps hAg hT c).
    pose proof (hU := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ c').2).
    destruct (IHh2 _ _ _ _ _ hr e hU hT2 (spec_trans gaps (spec_sym c') cT)) as [sr ce].
    exact (sr_conv _ _ _ _ _ _ _ hT hU c' sr, ce).
  - (* dn_neutral_rel *)
    intros u m B s' hu e.
    destruct m; try nf_discr. cbn in e. apply Nat.eqb_eq in e. subst.
    rewrite (neutral_rel_inv hu). now constructor.
  - (* dn_neutral_const *)
    intros u' m B s' hu e.
    destruct m; try nf_discr. cbn in e. move/andP: e => [ec ei]. apply eqb_eq in ec. subst.
    destruct (neutral_const_inv hu) as [u2 [A0 [-> [-> ht2]]]].
    apply PCUICNormalHeadSound.normal_instance_eqb_spec in ei.
    exact (decl_ne_const_at_type t ht2 ei).
  - (* dn_neutral_app *)
    intros u m B0 s' hu en. cbn [to_conv_prop] in IHh2, IHh3, IHh5.
    destruct m; try nf_discr.
    destruct (neutral_app_inv hu)
      as [f2 [a2 [na0 [A0 [B2 [s1' [s2' [S' [-> [w2 [hf2 [hA0 [hB2 ha2]]]]]]]]]]]]].
    cbn in en. move/andP: en => [/andP [/andP [ef eA] eB] ea].
    pose proof (dnf := IHh2 _ _ _ _ hf2 ef).
    pose proof (cA := IHh3 _ _ _ hA0 eA).
    pose proof (ca := IHh5.2 _ _ _ _ _ ha2 ea cA).
    destruct (validity_sort_full (normal_derivation_source_typing _ h2)) as [sP hP].
    exact (dne_App Σ Γ f f2 a a2 na A B sP hP dnf ca h1 w2).
  - (* dn_neutral_proj *)
    intros u2 m B0 s' hu en. cbn [to_conv_prop] in IHh4.
    destruct m; try nf_discr.
    destruct (neutral_proj_inv hu) as [c2 [T2 [S2 [-> hc2]]]].
    cbn in en. move/andP: en => [/andP [/andP [ep _] _] enc].
    apply eqb_eq in ep. subst projection.
    exact (dne_Proj Σ Γ p c c2 u mdecl idecl cdecl pdecl args sf d e
             (deep_type_typing _ _ _ _ _ h3) (IHh4 _ _ _ _ hc2 enc)).
  - (* dn_neutral_case *)
    intros u m B0 s' hu en. cbn [to_conv_prop] in IHh2, IHh4, IHh5, IHh6.
    destruct m as [| | | | | | | | |ind npar r ni np2 nctx2 nret2 nbs2 nc2 ts2| | | | | | | | | |]; try nf_discr.
    cbn in en.
    move/andP: en => [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [ei enp] er] eu] epar] ectx] eret] ebrs] ec] ets].
    destruct ts2; try discriminate ets.
    apply eqb_eq in ei. apply eqb_eq in enp. apply eqb_eq in er. subst ind npar r.
    destruct (neutral_case_rel_inv e hu)
      as [ci2 [p2 [c2 [brs2 [mdecl2 [idecl2 [indices2 [ps2 [si2 [T2
          [-> [eci [enpar [erel [eni [d2 [t2 [hsp2 [hret2 [hbr2 hc2]]]]]]]]]]]]]]]]]]]].
    destruct ci as [ind npar r], ci2 as [ind2 npar2 r2]; cbn in *. subst ind2 npar2 r2.
    set (ci := {| ci_ind := ind; ci_npar := npar; ci_relevance := r |}) in *.
    subst ni. apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
    destruct (declared_inductive_uniq d d2) as [<- <-].
    pose proof (w := typing_wf_local t).
    destruct (PCUICIotaTyping.inversion_Case t)
      as [indI [psI [mdI [idI [dI [hretI [hcI [cscI [cbtI _]]]]]]]]].
    destruct (declared_inductive_uniq d dI) as [<- <-].
    destruct (PCUICIotaTyping.inversion_Case t2)
      as [indI2 [psI2 [mdI2 [idI2 [dI2 [hretI2 [hcI2 [cscI2 [cbtI2 _]]]]]]]]].
    destruct (declared_inductive_uniq d dI2) as [<- <-].
    pose proof cscI as [_ _ consI _ epctx _ _ _ _ _].
    pose proof cscI2 as [_ _ consI2 _ epctx2 _ _ _ _ _].
    destruct (ind_type_conv w d consI consI2 eu) as [sI [hI [hI2 cI]]].
    destruct (IHh2 _ _ _ _ _ hsp2 epar hI hI2 cI) as [srp _].
    destruct (spine_rel_all3 srp) as [pty hpars].
    destruct (case_contexts_conv_gen gaps hInj hAg hIndLF hCtorLF (ci := ci) (ctx_move_refl w) d cscI cscI2 hpars eu)
      as [hmP hmB].
    (* the return types *)
    pose proof (epc := case_predicate_context_eq epctx).
    pose proof (epc2 := case_predicate_context_eq epctx2).
    pose proof (hretI0 := hretI).
    rewrite epc2 in hret2.
    pose proof (hret2' := move_deriv (j := nj_type _ _ _ _) hmP eq_refl hret2). cbn [nj_move] in hret2'.
    rewrite epc in IHh4. rewrite epc in hretI0.
    pose proof (cret := spec_align gaps hAg hretI0 (IHh4 _ _ _ hret2' eret)).
    pose proof (ctxeq := alpha_eq_trans _ _ _ epctx (PCUICChainProdInj.eq_context_upto_names_sym epctx2)).
    pose proof (cpred := (hpars, (eu, (ctxeq, cret)))
      : cumul_predicate (fun Δ t v A => spec Δ t v A) (compare_universe Σ Conv) Γ p p2 pty psI).
    (* the branches *)
    pose proof cbtI as [_ brty].
    pose proof cbtI2 as [_ brty2].
    assert (hmB' : forall k' cdecl br br2, 0 <= k' ->
              nth_error (ind_ctors idecl) (k' - 0) = Some cdecl ->
              nth_error brs (k' - 0) = Some br -> nth_error brs2 (k' - 0) = Some br2 ->
              ctx_move Σ (Γ ,,, (case_branch_type ci mdecl idecl p br
                                   (case_predicate_term ci mdecl idecl p) k' cdecl).1)
                         (Γ ,,, (case_branch_type ci mdecl idecl p2 br2
                                   (case_predicate_term ci mdecl idecl p2) k' cdecl).1)).
    { intros k' cd b b2 _ hc hb hb2. rewrite Nat.sub_0_r in hc, hb, hb2.
      pose proof (x1 := All2i_nth_error brty hc hb). cbn in x1. destruct x1 as [eb [wfb _]].
      pose proof (x2 := All2i_nth_error brty2 hc hb2). cbn in x2. destruct x2 as [eb2 _].
      assert (wfb' : wf_local Σ (Γ ,,, inst_case_branch_context p b))
        by (rewrite -(case_branch_context_eq eb); exact wfb).
      assert (e1 : (case_branch_type ci mdecl idecl p b (case_predicate_term ci mdecl idecl p) k' cd).1
                   = inst_case_branch_context p b) by exact (case_branch_context_eq eb).
      assert (e2 : (case_branch_type ci mdecl idecl p2 b2 (case_predicate_term ci mdecl idecl p2) k' cd).1
                   = inst_case_branch_context p2 b2) by exact (case_branch_context_eq eb2).
      rewrite e1 e2.
      exact (hmB k' cd b b2 hc eb eb2 wfb'). }
    pose proof (tl := IHh5 _ _ _ hbr2 ebrs hmB').
    destruct (branches_to_cumul (Γ := Γ) (ci := ci) (mdecl := mdecl) (idecl := idecl) (p := p) (p2 := p2) 0 _ brs brs2 tl
                (All2i_impl brty (fun _ _ _ x => x.1)) (All2i_impl brty2 (fun _ _ _ x => x.1)))
      as [typs cbrs].
    (* the scrutinee, at the inversion's indices *)
    pose proof (dc := IHh6 _ _ _ _ hc2 ec).
    pose proof (hcD := normal_derivation_source_typing (wfΣ := wfΣ) _ h6). cbn in hcD.
    destruct (hAg _ _ _ _ _ _ hcD hcI (spec_refl hcD)) as [S1 cS1].
    pose proof (dcI := dne_conv Σ Γ _ _ _ _ _ dc (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cS1).2 cS1).
    (* relevance *)
    destruct (PCUICNormalCaseRelevance.case_inductive_relevance (ci := ci) Relevant d w cscI e) as [sr1 [hr1 rr1]].
    destruct (PCUICNormalCaseRelevance.case_inductive_relevance (ci := ci) Relevant d w cscI2 e) as [sr2 [hr2 rr2]].
    pose proof (dne := dne_Case_rel Σ Γ ci p p2 pty psI psI2 c c2 brs brs2 typs indI indI2
                         mdecl idecl d hretI cscI cbtI hretI2 cscI2 cbtI2
                         (sr1; (hr1, rr1)) (sr2; (hr2, rr2)) cpred dcI cbrs).
    pose proof (tcI := type_Case Σ Γ ci p c brs indI psI mdecl idecl d hretI hcI cscI cbtI).
    destruct (hAg _ _ _ _ _ _ tcI t (spec_refl tcI)) as [S2 cS2].
    exact (dne_conv Σ Γ _ _ _ _ _ dne (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cS2).2 cS2).
  - (* dn_neutral_case_irrel *)
    intros u m B0 s' hu en. cbn [to_conv_prop] in IHh3, IHh5, IHh6, IHh7.
    pose proof (bl1 := blocked_singleton Σ Γ ci p c brs d nl nr h1 h2 e).
    clear IHh1 IHh2 h1 h2 e.
    destruct m as [| | | | | | | | |ind npar r ni np2 nctx2 nret2 nbs2 nc2 ts2| | | | | | | | | |]; try nf_discr.
    cbn in en.
    move/andP: en => [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [ei enp] er] eu] epar] ectx] eret] enbs] ec] ets].
    destruct (nf_two_shape ets) as [nl2 [nr2 ->]].
    apply eqb_eq in ei. apply eqb_eq in enp. apply eqb_eq in er. subst ind npar r.
    destruct (neutral_case_irrel_inv hu)
      as [ci2 [p2 [c2 [brs2 [d2 [ps2 [nI2 [T2
          [-> [eci [enpar [erel [eni [hl2 [hr2 [e2 [hsp2 [hret2 [hbr2 hc2]]]]]]]]]]]]]]]]]]].
    pose proof (bl2 := blocked_singleton Σ Γ ci2 p2 c2 brs2 d2 nl2 nr2 hl2 hr2 e2).
    clear hl2 hr2 e2 ets.
    destruct ci as [ind npar r], ci2 as [ind2 npar2 r2]; cbn in eci, enpar, erel. subst ind2 npar2 r2.
    set (ci := {| ci_ind := ind; ci_npar := npar; ci_relevance := r |}) in *.
    subst ni. apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
    destruct d as [mdecl idecl cdecl indices br sd d erel0 z1 z2 z3 ectors ebrs t z4 z5 z6].
    destruct d2 as [mdecl2 idecl2 cdecl2 indices2 br2 sd2 d2 y0 y1 y2 y3 ectors2 ebrs2 t2 y4 y5 y6].
    cbn [ic_mdecl ic_idecl ic_cdecl ic_indices ic_branch ic_sort] in *.
    subst brs brs2.
    destruct (declared_inductive_uniq d d2) as [<- <-].
    rewrite ectors in ectors2. injection ectors2 as <-.
    pose proof (w := typing_wf_local t).
    destruct (PCUICIotaTyping.inversion_Case t)
      as [indI [psI [mdI [idI [dI [hretI [hcI [cscI [cbtI _]]]]]]]]].
    destruct (declared_inductive_uniq d dI) as [<- <-].
    destruct (PCUICIotaTyping.inversion_Case t2)
      as [indI2 [psI2 [mdI2 [idI2 [dI2 [hretI2 [hcI2 [cscI2 [cbtI2 _]]]]]]]]].
    destruct (declared_inductive_uniq d dI2) as [<- <-].
    pose proof cscI as [_ _ consI _ epctx _ _ _ _ _].
    pose proof cscI2 as [_ _ consI2 _ epctx2 _ _ _ _ _].
    destruct (ind_type_conv w d consI consI2 eu) as [sI [hI [hI2 cI]]].
    destruct (IHh3 _ _ _ _ _ hsp2 epar hI hI2 cI) as [srp _].
    destruct (spine_rel_all3 srp) as [pty hpars].
    destruct (case_contexts_conv_gen gaps hInj hAg hIndLF hCtorLF (ci := ci) (ctx_move_refl w) d cscI cscI2 hpars eu)
      as [hmP hmB].
    (* the return types *)
    pose proof (epc := case_predicate_context_eq epctx).
    pose proof (epc2 := case_predicate_context_eq epctx2).
    pose proof (hretI0 := hretI).
    rewrite epc2 in hret2.
    pose proof (hret2' := move_deriv (j := nj_type _ _ _ _) hmP eq_refl hret2). cbn [nj_move] in hret2'.
    rewrite epc in IHh5. rewrite epc in hretI0.
    pose proof (cret := spec_align gaps hAg hretI0 (IHh5 _ _ _ hret2' eret)).
    pose proof (ctxeq := alpha_eq_trans _ _ _ epctx (PCUICChainProdInj.eq_context_upto_names_sym epctx2)).
    pose proof (cpred := (hpars, (eu, (ctxeq, cret)))
      : cumul_predicate (fun Δ t v A => spec Δ t v A) (compare_universe Σ Conv) Γ p p2 pty psI).
    (* the branches *)
    pose proof cbtI as [_ brty].
    pose proof cbtI2 as [_ brty2].
    rewrite ectors in brty brty2 hmB.
    assert (hmB' : forall k' cd b b2, 0 <= k' ->
              nth_error [cdecl] (k' - 0) = Some cd ->
              nth_error [br] (k' - 0) = Some b -> nth_error [br2] (k' - 0) = Some b2 ->
              ctx_move Σ (Γ ,,, (case_branch_type ci mdecl idecl p b
                                   (case_predicate_term ci mdecl idecl p) k' cd).1)
                         (Γ ,,, (case_branch_type ci mdecl idecl p2 b2
                                   (case_predicate_term ci mdecl idecl p2) k' cd).1)).
    { intros k' cd b b2 _ hc hb hb2. rewrite Nat.sub_0_r in hc, hb, hb2.
      pose proof (x1 := All2i_nth_error brty hc hb). cbn in x1. destruct x1 as [eb [wfb _]].
      pose proof (x2 := All2i_nth_error brty2 hc hb2). cbn in x2. destruct x2 as [eb2 _].
      assert (wfb' : wf_local Σ (Γ ,,, inst_case_branch_context p b))
        by (rewrite -(case_branch_context_eq eb); exact wfb).
      assert (e1 : (case_branch_type ci mdecl idecl p b (case_predicate_term ci mdecl idecl p) k' cd).1
                   = inst_case_branch_context p b) by exact (case_branch_context_eq eb).
      assert (e2 : (case_branch_type ci mdecl idecl p2 b2 (case_predicate_term ci mdecl idecl p2) k' cd).1
                   = inst_case_branch_context p2 b2) by exact (case_branch_context_eq eb2).
      rewrite e1 e2.
      exact (hmB k' cd b b2 hc eb eb2 wfb'). }
    pose proof (tl := IHh6 _ _ _ hbr2 enbs hmB').
    destruct (branches_to_cumul (Γ := Γ) (ci := ci) (mdecl := mdecl) (idecl := idecl) (p := p) (p2 := p2) 0 _ [br] [br2] tl
                (All2i_impl brty (fun _ _ _ x => x.1)) (All2i_impl brty2 (fun _ _ _ x => x.1)))
      as [typs cbrs].
    (* the scrutinee types *)
    pose proof (hcD := normal_derivation_source_typing (wfΣ := wfΣ) _ h7). cbn in hcD.
    pose proof (hcD2 := normal_derivation_source_typing (wfΣ := wfΣ) _ hc2). cbn in hcD2.
    pose proof (enc := normal_sprop_proof h7). pose proof (enc2 := normal_sprop_proof hc2).
    subst nc nc2. cbn in ec.
    pose proof (cT := IHh7.1 _ _ _ (normal_derivation_boundary Σ _ hc2) ec).
    destruct (hAg _ _ _ _ _ _ hcD hcI (spec_refl hcD)) as [S1 cS1].
    destruct (hAg _ _ _ _ _ _ hcD2 hcI2 (spec_refl hcD2)) as [S3 cS3].
    pose proof (hTI := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cS1).2).
    pose proof (cII := spec_trans_align gaps hAg hTI (spec_sym cS1) (spec_trans_align gaps hAg
                         (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cS1).1 cT cS3)).
    pose proof (hc2I := typing_retype hcI2 hTI (spec_sym cII)).
    (* relevance *)
    destruct (PCUICNormalCaseRelevance.case_inductive_relevance (ci := ci) Irrelevant d w cscI erel0) as [sr1 [hr1 rr1]].
    pose proof (dne := dne_Case_irrel Σ Γ ci p p2 pty psI psI2 c c2 [br] [br2] typs indI indI2
                         mdecl idecl d hretI cscI cbtI hretI2 cscI2 cbtI2 bl1 bl2
                         (sr1; (hr1, rr1)) hcI hc2I cpred cbrs).
    pose proof (tcI := type_Case Σ Γ ci p c [br] indI psI mdecl idecl d hretI hcI cscI cbtI).
    destruct (hAg _ _ _ _ _ _ tcI t (spec_refl tcI)) as [S2 cS2].
    exact (dne_conv Σ Γ _ _ _ _ _ dne (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cS2).2 cS2).
  - (* dn_neutral_case_empty *)
    intros u m B0 s' hu en. cbn [to_conv_prop] in IHh1, IHh3, IHh4.
    destruct m as [| | | | | | | | |ind npar r ni np2 nctx2 nret2 nbs2 nc2 ts2| | | | | | | | | |]; try nf_discr.
    cbn in en.
    move/andP: en => [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [ei enp] er] eu] epar] ectx] eret] ebrs] ec] ets].
    destruct ts2; try discriminate ets.
    apply eqb_eq in ei. apply eqb_eq in enp. apply eqb_eq in er. subst ind npar r.
    destruct (neutral_case_empty_inv e0 hu)
      as [ci2 [p2 [c2 [mdecl2 [idecl2 [indices2 [ps2 [nI2 [T2
          [-> [eci [enpar [erel [eni [d2 [ectors2 [t2 [hsp2 [hret2 hc2]]]]]]]]]]]]]]]]]]].
    destruct ci as [ind npar r], ci2 as [ind2 npar2 r2]; cbn in *. subst ind2 npar2 r2.
    set (ci := {| ci_ind := ind; ci_npar := npar; ci_relevance := r |}) in *.
    subst ni. apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
    destruct (declared_inductive_uniq d d2) as [<- <-].
    pose proof (w := typing_wf_local t).
    destruct (PCUICIotaTyping.inversion_Case t)
      as [indI [psI [mdI [idI [dI [hretI [hcI [cscI [cbtI _]]]]]]]]].
    destruct (declared_inductive_uniq d dI) as [<- <-].
    destruct (PCUICIotaTyping.inversion_Case t2)
      as [indI2 [psI2 [mdI2 [idI2 [dI2 [hretI2 [hcI2 [cscI2 [cbtI2 _]]]]]]]]].
    destruct (declared_inductive_uniq d dI2) as [<- <-].
    pose proof cscI as [_ _ consI _ epctx _ _ _ _ _].
    pose proof cscI2 as [_ _ consI2 _ epctx2 _ _ _ _ _].
    destruct (ind_type_conv w d consI consI2 eu) as [sI [hI [hI2 cI]]].
    destruct (IHh1 _ _ _ _ _ hsp2 epar hI hI2 cI) as [srp _].
    destruct (spine_rel_all3 srp) as [pty hpars].
    destruct (case_contexts_conv_gen gaps hInj hAg hIndLF hCtorLF (ci := ci) (ctx_move_refl w) d cscI cscI2 hpars eu)
      as [hmP _].
    (* the return types *)
    pose proof (epc := case_predicate_context_eq epctx).
    pose proof (epc2 := case_predicate_context_eq epctx2).
    pose proof (hretI0 := hretI).
    rewrite epc2 in hret2.
    pose proof (hret2' := move_deriv (j := nj_type _ _ _ _) hmP eq_refl hret2). cbn [nj_move] in hret2'.
    rewrite epc in IHh3. rewrite epc in hretI0.
    pose proof (cret := spec_align gaps hAg hretI0 (IHh3 _ _ _ hret2' eret)).
    pose proof (ctxeq := alpha_eq_trans _ _ _ epctx (PCUICChainProdInj.eq_context_upto_names_sym epctx2)).
    pose proof (cpred := (hpars, (eu, (ctxeq, cret)))
      : cumul_predicate (fun Δ t v A => spec Δ t v A) (compare_universe Σ Conv) Γ p p2 pty psI).
    (* the scrutinee types *)
    pose proof (hcD := normal_derivation_source_typing (wfΣ := wfΣ) _ h4). cbn in hcD.
    pose proof (hcD2 := normal_derivation_source_typing (wfΣ := wfΣ) _ hc2). cbn in hcD2.
    pose proof (enc := normal_sprop_proof h4). pose proof (enc2 := normal_sprop_proof hc2).
    subst nc nc2. cbn in ec.
    pose proof (cT := IHh4.1 _ _ _ (normal_derivation_boundary Σ _ hc2) ec).
    destruct (hAg _ _ _ _ _ _ hcD hcI (spec_refl hcD)) as [S1 cS1].
    destruct (hAg _ _ _ _ _ _ hcD2 hcI2 (spec_refl hcD2)) as [S3 cS3].
    pose proof (hTI := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cS1).2).
    pose proof (hTI2 := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cS3).2).
    pose proof (cII := spec_trans_align gaps hAg hTI (spec_sym cS1) (spec_trans_align gaps hAg
                         (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cS1).1 cT cS3)).
    pose proof (hc2I := typing_retype hcI2 hTI (spec_sym cII)).
    (* relevance and blocking *)
    destruct (PCUICNormalCaseRelevance.case_inductive_relevance (ci := ci) Irrelevant d w cscI e0) as [sr1 [hr1 rr1]].
    pose proof (bl1 := blocked_empty Σ Γ ci p c mdecl idecl indI d e hcI e0).
    pose proof (bl2 := blocked_empty Σ Γ ci p2 c2 mdecl idecl indI2 d e hcI2 e0).
    pose proof (dne := dne_Case_irrel Σ Γ ci p p2 pty psI psI2 c c2 [] [] [] indI indI2
                         mdecl idecl d hretI cscI cbtI hretI2 cscI2 cbtI2 bl1 bl2
                         (sr1; (hr1, rr1)) hcI hc2I cpred (All3_nil)).
    pose proof (tcI := type_Case Σ Γ ci p c [] indI psI mdecl idecl d hretI hcI cscI cbtI).
    destruct (hAg _ _ _ _ _ _ tcI t (spec_refl tcI)) as [S2 cS2].
    exact (dne_conv Σ Γ _ _ _ _ _ dne (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cS2).2 cS2).
  - (* dn_neutral_fix *)
    intros u m B0 s' hu en. cbn [to_conv_prop] in IHh2, IHh3.
    destruct m; try nf_discr.
    destruct (neutral_fix_inv hu)
      as [mfix2 [decl2 [args2 [A2 [s2 [-> [e2 [t2 [t3 [w2 [hm2 hs2]]]]]]]]]]].
    cbn in en. move/andP: en => [/andP [ei ends] ens]. apply eqb_eq in ei. subst index.
    destruct (IHh2 _ _ _ hm2 ends) as [htys hbods].
    destruct (PCUICCongrRight.typing_spine_inv t) as [S1 [hc1 _]].
    destruct (PCUICCongrRight.typing_spine_inv t2) as [S2 [hc2 _]].
    destruct (inversion_Fix_data hc1) as [wfΓ [g1 [tys1 [bods1 wf1]]]].
    destruct (inversion_Fix_data hc2) as [_ [g2 [tys2 [bods2 wf2]]]].
    destruct (nth_error_all e bods1) as [hb _]. cbn in hb.
    pose proof (cm := mfix_conv_assemble (typing_wf_local hb) htys hbods).
    pose proof (dh := dne_Fix Σ Γ mfix mfix2 idx decl e wfΓ g1 g2 tys1 bods1 tys2 bods2 wf1 wf2 cm).
    destruct (All2_nth_error_Some _ _ htys e) as [d' [e' [[sT cty] _]]].
    rewrite e2 in e'. noconf e'.
    destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cty) as [hty1 hty2].
    destruct (IHh3 _ _ _ _ _ hs2 ens hty1 hty2 cty) as [sr _].
    exact (spine_rel_decl_ne sr _ _ dh (whne_fix_prefix h1) (whne_fix_prefix w2)).
  - (* dn_neutral_conv *)
    intros u m B0 s0 hu e. cbn [to_conv_prop] in IHh.
    exact (dne_conv Σ Γ t u A B s' (IHh _ _ _ _ hu e) t0 c).
  - (* dn_branches_nil *)
    intros p2 brs2 n2 hr e hm. depelim hr; try nf_discr. constructor.
  - (* dn_branches_cons *)
    intros p2 brs2 n2 hr en hm. cbn [to_conv_prop] in IHh2, IHh3, IHh4.
    depelim hr; try nf_discr.
    cbn in en. move/andP: en => [/andP [/andP [ectx ety] eb] etl].
    assert (hn0 : nth_error (cdecl :: ctors) (k - k) = Some cdecl) by (now rewrite Nat.sub_diag).
    pose proof (hm0 := hm k cdecl br br0 (le_n k) hn0
                         ltac:(now rewrite Nat.sub_diag) ltac:(now rewrite Nat.sub_diag)).
    pose proof (hr2' := move_deriv (j := nj_type _ _ _ _) hm0 eq_refl hr2). cbn [nj_move] in hr2'.
    pose proof (cty := IHh2 _ _ _ hr2' ety).
    pose proof (hr3' := move_deriv (j := nj_normal _ _ _ _ _ _) hm0 eq_refl hr3).
    cbn [nj_move] in hr3'.
    pose proof (cbody := IHh3.2 _ _ _ _ _ hr3' eb cty).
    assert (hm' : forall k' cdecl' b b2, S k <= k' -> nth_error ctors (k' - S k) = Some cdecl' ->
              nth_error brs (k' - S k) = Some b -> nth_error brs0 (k' - S k) = Some b2 ->
              ctx_move Σ (Γ ,,, (case_branch_type ci mdecl idecl p b
                                   (case_predicate_term ci mdecl idecl p) k' cdecl').1)
                         (Γ ,,, (case_branch_type ci mdecl idecl p2 b2
                                   (case_predicate_term ci mdecl idecl p2) k' cdecl').1)).
    { intros k' cdecl' b b2 hle hn hb hb2. apply hm; [lia| | |];
        replace (k' - k) with (S (k' - S k)) by lia; assumption. }
    pose proof (tl := All2i_lower (IHh4 _ _ _ hr4 etl hm')).
    constructor.
    + exists br0, s. split; [now rewrite Nat.sub_diag|]. exact (cty, cbody).
    + eapply All2i_impl; [exact tl|]. intros k' c' b' [hle [br2 [s2 [hn rest]]]].
      exists br2, s2. split; [|exact rest].
      replace (k' - k) with (S (k' - S k)) by lia. exact hn.
  - (* dn_mfix_nil *)
    intros Ξ2 defs2 n2 hr e. depelim hr; [|nf_discr].
    split; [constructor|intros _ _; constructor].
  - (* dn_mfix_cons *)
    intros Ξ2 defs2 n2 hr en. cbn [to_conv_prop] in IHh1, IHh2, IHh3.
    depelim hr; [nf_discr|].
    cbn in en.
    move/andP: en => [/andP [/andP [/andP [er ea] ety] eb] etl].
    apply eqb_eq in er. apply eqb_eq in ea.
    pose proof (cty := IHh1 _ _ _ hr1 ety).
    destruct (IHh3 _ _ _ hr3 etl) as [htl btl].
    split.
    + constructor; [|exact htl]. exact ((s; cty), (ea, er)).
    + intros hlen hm. constructor; [|exact (btl hlen hm)].
      pose proof (hr2' := move_deriv (j := nj_normal _ _ _ _ _ _) hm eq_refl hr2). cbn [nj_move] in hr2'.
      pose proof (w := hm.2.1).
      pose proof (hcl := wf_local_closed_context (All_local_env_app_inv w).1).
      pose proof (cl := weakening_cumulSpec0_0 w hcl cty).
      rewrite -hlen in hr2'.
      exact (IHh2.2 _ _ _ _ _ hr2' eb cl).
Qed.
(** ** From binary normalization to the inversion properties *)

Context (hTest : IrrelevantCaseTestConsistent Σ) (hCoFixPi : CoFixTypesPiStatement Σ).
Context {norm : DeepNormalizationIn Σ}.

Local Notation rigid_rec T := (forall i v params mdecl idecl, T = mkApps (tInd i v) params ->
  declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = []).

Lemma spine_rel_conv_spine {Γ T l l' T'} :
  spine_rel Γ T l l' T' ->
  forall T0 s, rigid_pi_telescope T0 = true ->
  typing Σ Γ T (tSort s) -> typing Σ Γ T0 (tSort s) -> spec Γ T T0 (tSort s) ->
  ∑ T1 s1, conv_spine (fun Δ t v A => spec Δ t v A) (typing Σ) Γ T0 l l' T1
    × spec Γ T' T1 (tSort s1).
Proof using wfΣ gaps hInj hAg.
  induction 1 as [T|na A B a a' args args' T s hP ca sr IH|T U s args args' T' hT hU c sr IH].
  - intros T0 s hr hT hT0 cT. exists T0, s. split; [constructor|exact cT].
  - intros T0 s1 hr hT hT0 cT.
    destruct (rigid_pi_view hr) as [[na0 [A0 [B0 [-> hB0]]]]|[[s0 ->]|[i [u [args0 ->]]]]].
    + pose proof (agree := hInj Γ Conv _ _ s1 s1 s1 (dn_whnf_prod Σ Γ _ _ _)
                             (dn_whnf_prod Σ Γ _ _ _) hT hT0 cT).
      destruct (deep_product_agreement agree) as [[ena [sA cA]] [sB cB]].
      pose proof (hA0 := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cA).2).
      pose proof (carg := cumul_Cumul typing Σ Γ Conv a a' A A0 sA ca hA0 cA).
      pose proof (ha := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ ca).1).
      pose proof (cBa := cumulSpec0_subst0_sort gaps cB (spec_refl ha)).
      destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cBa) as [hBa hB0a].
      destruct (IH _ _ (rigid_pi_subst _ _ _ hB0) hBa hB0a cBa) as [T1 [sT [cs cT1]]].
      exists T1, sT. split; [|exact cT1].
      eapply cs_cons; [exact hT0|exact carg|exact cs].
    + exfalso.
      pose proof (agree := hInj Γ Conv _ _ s1 s1 s1 (dn_whnf_prod Σ Γ _ _ _)
                             (dn_whnf_sort Σ Γ _) hT hT0 cT).
      destruct (deep_product_agreement_left agree) as [? [? [? [[[e _] _] _]]]].
      discriminate e.
    + pose proof (agree := hInj Γ Conv _ _ s1 s1 s1 (dn_whnf_prod Σ Γ _ _ _)
                             (dn_whnf_ind Σ Γ _ _ _) hT hT0 cT).
      destruct (deep_product_agreement_left agree) as [? [? [? [[[e _] _] _]]]].
      bad_mkApps.
  - intros T0 s1 hr hT1 hT0 cT.
    pose proof (c' := spec_trans_align gaps hAg hU (spec_sym c) cT).
    exact (IH _ _ hr hU (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ c').2 c').
Qed.

Lemma whnf_red_refl {Γ t v} : whnf Σ Γ t -> normal_derivation Σ (nj_red Γ t v) -> v = t.
Proof using wfΣ hTest.
  intros w h. depelim h; [reflexivity|].
  exfalso. exact (deep_whnf_nostep hTest w h1).
Qed.

Lemma deep_normal_to_whnf {Γ t n T nT s} :
  deep_normal Σ Γ t n T nT s -> whnf Σ Γ T -> whnf Σ Γ t -> Sort.is_prop s = false ->
  deep_normal_whnf Σ Γ t n T nT s.
Proof using wfΣ hTest.
  intros h wT wt hs. unfold deep_normal in h. depelim h; [discriminate|].
  depelim h1. depelim h2.
  pose proof (eA := whnf_red_refl wT h1_1). pose proof (et := whnf_red_refl wt h2_1).
  subst A' t'. exact h3.
Qed.

Lemma relevant_sort_not_prop {Γ T s} :
  typing Σ Γ T (tSort s) -> (is_irrelevant typing Σ Γ T -> False) ->
  Sort.is_prop s = false.
Proof using Type.
  intros hT hirr. destruct (Sort.is_prop s) eqn:e; [|reflexivity].
  exfalso. apply hirr. exists s. split; [exact hT|].
  destruct s; cbn in e |- *; try congruence. reflexivity.
Qed.

Lemma record_not_rigid {p mdecl idecl cdecl pdecl u args} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  rigid_rec (mkApps (tInd p.(proj_ind) u) args) -> False.
Proof using Type.
  intros d hrec. destruct d as [[hdi _] [hp _]].
  rewrite (hrec _ _ _ _ _ eq_refl hdi) in hp. destruct (proj_arg p); discriminate hp.
Qed.

Lemma whnf_normal_neutral {Γ t n T nT s} :
  deep_normal_whnf Σ Γ t n T nT s -> whne Σ Γ t ->
  (forall na A B, T <> tProd na A B) -> rigid_rec T ->
  normal_derivation Σ (nj_neutral Γ t n T s).
Proof using wfΣ.
  intros h wt hprod hrec. unfold deep_normal_whnf in h. depelim h.
  - exfalso; exact (deep_whne_not_sort _ _ _ wt).
  - exfalso; exact (deep_whne_not_product _ _ _ _ _ wt).
  - exfalso; exact (hprod _ _ _ eq_refl).
  - exfalso. pose proof (deep_whne_not_whnf_former wt) as e.
    rewrite head_mkApps in e. discriminate e.
  - exfalso; exact (deep_whne_tConstruct_False wt).
  - exfalso; exact (record_not_rigid d hrec).
  - exfalso; exact (deep_whne_tCoFix_False wt).
  - assumption.
Qed.

Lemma whnf_normal_construct_syntax {Γ i k w args n T nT s} :
  deep_normal_whnf Σ Γ (mkApps (tConstruct i k w) args) n T nT s ->
  (forall na A B, T <> tProd na A B) -> rigid_rec T ->
  ∑ mdecl idecl cdecl ns T', (n = nfConstruct i k (normal_instance w) ns)
    × declared_constructor Σ (i, k) mdecl idecl cdecl
    × typing Σ Γ (mkApps (tConstruct i k w) args) T
    × normal_derivation Σ (nj_spine Γ (type_of_constructor mdecl cdecl (i, k) w) args ns T').
Proof using wfΣ.
  intros h hprod hrec. unfold deep_normal_whnf in h.
  remember (mkApps (tConstruct i k w) args) as tt eqn:et. depelim h.
  - bad_mkApps.
  - bad_mkApps.
  - exfalso; exact (hprod _ _ _ eq_refl).
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh _]. discriminate eh.
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh ->]. noconf eh.
    do 5 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. eassumption.
  - exfalso; exact (record_not_rigid d hrec).
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh _]. discriminate eh.
  - exfalso. subst tt.
    match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (X := normal_derivation_neutral_whne hn) end.
    cbn in X. exact (deep_whne_tConstruct_False X).
Qed.

Lemma whnf_normal_construct_nf {Γ u i k ni ns T nT s} :
  deep_normal_whnf Σ Γ u (nfConstruct i k ni ns) T nT s -> rigid_rec T ->
  ∑ w args mdecl idecl cdecl T', (u = mkApps (tConstruct i k w) args)
    × (ni = normal_instance w)
    × declared_constructor Σ (i, k) mdecl idecl cdecl
    × typing Σ Γ u T
    × normal_derivation Σ (nj_spine Γ (type_of_constructor mdecl cdecl (i, k) w) args ns T').
Proof using Type.
  intros h hrec. unfold deep_normal_whnf in h. depelim h; try congruence.
  all: try solve [exfalso; exact (record_not_rigid d hrec)].
  all: try solve [match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf _ hn) as X end; cbn in X; discriminate X].
  all: match goal with H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
      injection H as -> -> -> -> end.
  do 6 eexists. split; [reflexivity|]. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. eassumption.
Qed.

Lemma whnf_normal_cofix_syntax {Γ mfix idx args n T nT s} :
  deep_normal_whnf Σ Γ (mkApps (tCoFix mfix idx) args) n T nT s ->
  (forall na A B, T <> tProd na A B) -> rigid_rec T ->
  ∑ decl nds ns T', (n = nfCoFix idx nds ns) × (nth_error mfix idx = Some decl)
    × typing Σ Γ (mkApps (tCoFix mfix idx) args) T
    × normal_derivation Σ (nj_mfix Γ (fix_context mfix) mfix nds)
    × normal_derivation Σ (nj_spine Γ decl.(dtype) args ns T').
Proof using wfΣ.
  intros h hprod hrec. unfold deep_normal_whnf in h.
  remember (mkApps (tCoFix mfix idx) args) as tt eqn:et. depelim h.
  - bad_mkApps.
  - bad_mkApps.
  - exfalso; exact (hprod _ _ _ eq_refl).
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh _]. discriminate eh.
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh _]. discriminate eh.
  - exfalso; exact (record_not_rigid d hrec).
  - destruct (mkApps_eq_inj et eq_refl eq_refl) as [eh ->]. noconf eh.
    do 4 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|].
    split; eassumption.
  - exfalso. subst tt.
    match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (X := normal_derivation_neutral_whne hn) end.
    cbn in X. exact (deep_whne_tCoFix_False X).
Qed.

Lemma whnf_normal_cofix_nf {Γ u idx nds ns T nT s} :
  deep_normal_whnf Σ Γ u (nfCoFix idx nds ns) T nT s -> rigid_rec T ->
  ∑ mfix args decl T', (u = mkApps (tCoFix mfix idx) args)
    × (nth_error mfix idx = Some decl)
    × typing Σ Γ u T
    × normal_derivation Σ (nj_mfix Γ (fix_context mfix) mfix nds)
    × normal_derivation Σ (nj_spine Γ decl.(dtype) args ns T').
Proof using Type.
  intros h hrec. unfold deep_normal_whnf in h. depelim h; try congruence.
  all: try solve [exfalso; exact (record_not_rigid d hrec)].
  all: try solve [match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf _ hn) as X end; cbn in X; discriminate X].
  all: match goal with H : nfCoFix _ _ _ = nfCoFix _ _ _ |- _ =>
      injection H as -> -> -> end.
  do 4 eexists. split; [reflexivity|]. split; [eassumption|].
  split; [eassumption|]. split; eassumption.
Qed.

Lemma ctor_instance {Γ i k w args mdecl idecl cdecl T} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  typing Σ Γ (mkApps (tConstruct i k w) args) T ->
  consistent_instance_ext Σ mdecl.(ind_universes) w.
Proof using wfΣ.
  intros hd h.
  destruct (PCUICCongrRight.typing_spine_inv h) as [S1 [hc1 _]].
  destruct (PCUICCongrRight.inversion_Construct hc1 _ _ _ eq_refl) as [md1 [id1 [cd1 [hd1 [cu _]]]]].
  destruct (declared_constructor_uniq hd hd1) as [<- [<- <-]].
  exact cu.
Qed.

(** Property 7. *)
Theorem neutral_inversion : NeutralInversionStatement Σ.
Proof using wfΣ norm gaps hInj hAg hProof hIndLF hCtorLF hCtorParams hRecordProjs hTest.
  intros Γ t u T s hT hrig wt wu hc.
  destruct hrig as (wT & hprod & hrec & hirr).
  pose proof (hs := relevant_sort_not_prop hT hirr).
  destruct (deep_conv_normalization_in Γ t u _ s hc hT) as [nT [n [m [ht [hu e]]]]].
  pose proof (nt := whnf_normal_neutral (deep_normal_to_whnf ht wT (dn_whnf_ne _ _ _ wt) hs) wt hprod hrec).
  pose proof (nu := whnf_normal_neutral (deep_normal_to_whnf hu wT (dn_whnf_ne _ _ _ wu) hs) wu hprod hrec).
  exact (normal_derivation_to_conv _ nt u m T s nu e).
Qed.

(** Property 4, no-confusion half. *)
Theorem canonical_neutral : CanonicalNeutralStatement Σ.
Proof using wfΣ norm hTest.
  intros Γ t u i v params s T hT hrig wt wu hc.
  destruct hrig as (wT & hprod & hrec & hirr).
  pose proof (hs := relevant_sort_not_prop hT hirr).
  destruct (deep_conv_normalization_in Γ t u _ s hc hT) as [nT [n [m [ht [hu e]]]]].
  pose proof (nt := whnf_normal_neutral (deep_normal_to_whnf ht wT (dn_whnf_ne _ _ _ wt) hs) wt hprod hrec).
  pose proof (hu' := deep_normal_to_whnf hu wT wu hs).
  pose proof (em := neutral_nf_eqb (normal_derivation_neutral_nf _ nt) e).
  unfold deep_normal_whnf in hu'. depelim hu'; try discriminate em.
  all: try solve [exfalso; exact (hprod _ _ _ eq_refl)].
  all: try solve [exfalso; exact (record_not_rigid d hrec)].
  all: match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (X := normal_derivation_neutral_whne hn) end.
  all: exact X.
Qed.

(** Property 4, constructors. *)
Theorem constructor_inj : ConstructorInjStatement Σ.
Proof using wfΣ norm gaps hInj hAg hProof hIndLF hCtorLF hCtorParams hRecordProjs hTest.
  intros Γ i v params s i' k w args u T hT hrig wu hc.
  destruct hrig as (wT & hprod & hrec & hirr).
  pose proof (hs := relevant_sort_not_prop hT hirr).
  destruct (deep_conv_normalization_in Γ _ u _ s hc hT) as [nT [n [m [ht [hu e]]]]].
  destruct (whnf_normal_construct_syntax
              (deep_normal_to_whnf ht wT (dn_whnf_construct Σ Γ i' k w args) hs) hprod hrec)
    as [mdecl [idecl [cdecl [ns [T' [-> [dc [t1 hsp1]]]]]]]].
  destruct m as [| | | | | | |i2 k2 ni ns2| | | | | | | | | | | |]; try nf_discr.
  cbn in e. move/andP: e => [/andP [/andP [ei ek] eu] ens].
  apply eqb_eq in ei. apply eqb_eq in ek. subst i2 k2.
  destruct (whnf_normal_construct_nf (deep_normal_to_whnf hu wT wu hs) hrec)
    as [w' [args' [md2 [id2 [cd2 [T2' [-> [-> [dc2 [t2 hsp2]]]]]]]]]].
  apply PCUICNormalHeadSound.normal_instance_eqb_spec in eu.
  destruct (declared_constructor_uniq dc dc2) as [<- [<- <-]].
  destruct (ctor_head_conv dc t1 t2 eu) as [sC [hC [hC2 [cC ch]]]].
  destruct (normal_derivation_to_conv _ hsp1 _ _ _ _ _ hsp2 ens hC hC2 cC) as [sr _].
  destruct (spine_rel_conv_spine sr _ _ (ctor_type_rigid (wfΣ := wfΣ) hIndLF hCtorLF dc) hC hC (spec_refl hC))
    as [T1 [s1 [cs cT1]]].
  pose proof (hta := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ (spine_rel_mkApps sr _ _ ch)).1).
  destruct (hAg _ _ _ _ _ _ hta t1 (spec_refl hta)) as [S cTT].
  pose proof (hT1 := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cT1).2).
  exists w', args', mdecl, idecl, cdecl, T1, s1.
  split; [reflexivity|]. split; [exact dc|].
  split; [exact (ctor_instance dc t1)|]. split; [exact (ctor_instance dc t2)|].
  split; [exact eu|]. split; [exact cs|].
  exact (spec_trans_align gaps hAg hT1 (spec_sym cT1) cTT).
Qed.

(** Property 4, cofixpoints. *)
Theorem cofix_inj : CoFixInjStatement Σ.
Proof using wfΣ norm gaps hInj hAg hProof hIndLF hCtorLF hCtorParams hRecordProjs hTest hCoFixPi.
  intros Γ i v params s mfix idx args u T hT hrig wu hc.
  destruct hrig as (wT & hprod & hrec & hirr).
  pose proof (hs := relevant_sort_not_prop hT hirr).
  destruct (deep_conv_normalization_in Γ _ u _ s hc hT) as [nT [n [m [ht [hu e]]]]].
  destruct (whnf_normal_cofix_syntax
              (deep_normal_to_whnf ht wT (dn_whnf_cofix Σ Γ mfix idx args) hs) hprod hrec)
    as [decl [nds [ns [T' [-> [e1 [t1 [hm1 hsp1]]]]]]]].
  destruct m as [| | | | | | | | | | | |idx2 nds2 ns2| | | | | | |]; try nf_discr.
  cbn in e. move/andP: e => [/andP [ei ends] ens]. apply eqb_eq in ei. subst idx2.
  destruct (whnf_normal_cofix_nf (deep_normal_to_whnf hu wT wu hs) hrec)
    as [mfix' [args' [decl' [T2' [-> [e2 [t2 [hm2 hsp2]]]]]]]].
  destruct (normal_derivation_to_conv _ hm1 _ _ _ hm2 ends) as [htys hbods].
  destruct (PCUICCongrRight.typing_spine_inv t1) as [S1 [hc1 _]].
  destruct (PCUICCongrRight.typing_spine_inv t2) as [S2 [hc2 _]].
  destruct (inversion_CoFix_data hc1) as [wfΓ [g1 [tys1 [bods1 wf1]]]].
  destruct (inversion_CoFix_data hc2) as [_ [g2 [tys2 [bods2 wf2]]]].
  destruct (nth_error_all e1 bods1) as [hb _]. cbn in hb.
  pose proof (cm := mfix_conv_assemble (typing_wf_local hb) htys hbods).
  pose proof (hC := cumul_CoFix typing Σ Γ Conv mfix mfix' idx decl e1 wfΓ g1 g2 tys1 bods1
                      tys2 bods2 wf1 wf2 cm).
  destruct (All2_nth_error_Some _ _ htys e1) as [d' [e' [[sT cty] _]]].
  rewrite e2 in e'. noconf e'.
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cty) as [hty1 hty2].
  destruct (normal_derivation_to_conv _ hsp1 _ _ _ _ _ hsp2 ens hty1 hty2 cty) as [sr _].
  pose proof (hr := nth_error_all e1 (hCoFixPi _ _ _ _ hc1)). cbn in hr.
  destruct (spine_rel_conv_spine sr _ _ hr hty1 hty1 (spec_refl hty1)) as [T1 [s1 [cs cT1]]].
  pose proof (hta := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ (spine_rel_mkApps sr _ _ hC)).1).
  destruct (hAg _ _ _ _ _ _ hta t1 (spec_refl hta)) as [S cTT].
  pose proof (hT1 := (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cT1).2).
  exists mfix', args', decl, T1, s1.
  exact (eq_refl, (e1, (g2, (tys2, (bods2, (wf2, (cm, (cs,
           spec_trans_align gaps hAg hT1 (spec_sym cT1) cTT)))))))).
Qed.

End ToConv.

(** ** Coincidence without the inversion hypotheses *)

Section Coincidence.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {norm : DeepNormalizationIn Σ}.
Context (gaps : cumul_typing_gaps Σ).
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (hIndLF : ind_telescope_let_free Σ).
Context (hCtorLF : ctor_args_let_free Σ).
Context (hCoFixPi : CoFixTypesPiStatement Σ).
Context (hCtorParams : @PCUICRecordEta.ctor_param_telescope cf Σ)
        (hRecordProjs : @PCUICRecordEta.record_proj_telescope cf Σ).

(** Consistency of the deep test is derived: the indices of a match are in
    its syntax, and the deep normal forms of the compared types are unique by
    the discriminator match built on the match's own scrutinee
    ([PCUICCaseDiscriminator.irrelevant_case_test_consistent_of]). *)
Let hTest : IrrelevantCaseTestConsistent Σ :=
  irrelevant_case_test_consistent_of hIndLF hCtorLF hInj.

(** Soundness of one raw hybrid step.  Its three residues are discharged:
    beta by injectivity of products along chains, irrelevant iota by
    uniqueness of types, and the deep type test by [toConv]. *)
Theorem hybrid_head_sound_closed : PCUICAlgoConvHybridSound.HybridHeadSound Σ.
Proof using wfΣ norm gaps hInj hIndLF hCtorLF hCtorParams hRecordProjs.
  pose proof (hAg := PCUICDeepTypeJoin.deep_type_agree (wfΣ := wfΣ) hTest hInj gaps hIndLF).
  pose proof (hProof := PCUICDeepTypeJoin.deep_proof_agree (wfΣ := wfΣ) hTest hInj gaps hIndLF).
  assert (hdeep : DeepTypeComparisonSound Σ).
  { intros Γ A B nA nB s hA hB e.
    exact (normal_derivation_to_conv gaps hInj hAg hProof hIndLF hCtorLF hCtorParams hRecordProjs
             (nj_type Γ A nA s) hA B nB s hB e). }
  pose proof (hbeta := PCUICAlgoConvHybridBeta.beta_obligation_of_product_paths (wfΣ := wfΣ)
                 (PCUICAlgoConvHybridBeta.typed_product_path_injectivity_of_chain (wfΣ := wfΣ) gaps
                    (PCUICDeepTypeJoin.chain_tProd_inj_deep (wfΣ := wfΣ) hTest hInj gaps))).
  intros Γ t u A ht hr.
  exact (PCUICAlgoConvHybridReduction.hybrid_head_sound_gen Σ Γ t A ht wfΣ hbeta
           (PCUICDeepTypeJoin.iota_irrel_indices_case_deep (wfΣ := wfΣ) hTest hInj gaps hIndLF)
           hdeep u hr).
Qed.

(** Coincidence of the hybrid algorithm with the declarative conversion.
    Uniqueness of types is [PCUICDeepTypeJoin.deep_type_agree], head-step
    soundness is [hybrid_head_sound_closed], and the inversion properties
    are proved above. *)
Theorem hybrid_coincidence Γ pb t u A :
  (cumulSpec0 typing Σ Γ pb t u A -> hybrid_conv_check Σ Γ pb t u A) ×
  (hybrid_conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A).
Proof.
  pose proof (hHead := hybrid_head_sound_closed).
  pose proof (hAg := PCUICDeepTypeJoin.deep_type_agree (wfΣ := wfΣ) hTest hInj gaps hIndLF).
  pose proof (hProof := PCUICDeepTypeJoin.deep_proof_agree (wfΣ := wfΣ) hTest hInj gaps hIndLF).
  pose proof (hNe := neutral_inversion gaps hInj hAg hProof hIndLF hCtorLF hCtorParams hRecordProjs hTest).
  pose proof (hCN := canonical_neutral (wfΣ := wfΣ) hTest).
  pose proof (hCI := constructor_inj gaps hInj hAg hProof hIndLF hCtorLF hCtorParams hRecordProjs hTest).
  pose proof (hCoI := cofix_inj gaps hInj hAg hProof hIndLF hCtorLF hCtorParams hRecordProjs hTest hCoFixPi).
  split.
  - exact (hybrid_complete gaps hTest hHead hInj hAg hProof hNe hCN hCI hCoI hIndLF hCtorLF
             hCoFixPi hCtorParams hRecordProjs Γ pb t u A).
  - exact (PCUICAlgoConvHybridSound.hybrid_impl_spec (wfΣ := wfΣ) hHead hCtorParams hRecordProjs
             (spec_retype_of_agree gaps hAg) Γ pb t u A).
Qed.

End Coincidence.
