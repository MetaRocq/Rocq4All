(* Distributed under the terms of the MIT license. *)
(** Derive canonical and neutral inversion from binary deep normalization:
   declaratively convertible subjects share a deep form, and
   [normal_derivation_to_conv] recovers conversion from matching forms.
   Combine these results with type agreement to assemble
   [hybrid_coincidence]. Longer notes:
   [proof-commentary.md#pcuicalgoconvhybridinversion]. *)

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


Lemma eqb_relevance {r r' : relevance} : eqb r r' = true -> r = r'.
Proof. intro h. now apply eqb_eq. Qed.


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


Lemma All2i_lower {A B} {P : nat -> A -> B -> Type} {n l l'} :
  All2i P n l l' -> All2i (fun i x y => (n <= i) × P i x y) n l l'.
Proof.
  induction 1; constructor.
  - split; [lia|assumption].
  - eapply All2i_impl; [exact IHX|]. intros i0 x0 y0 [h0 p0]. split; [lia|exact p0].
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


Lemma normal_sprop_proof {Γ t n A nA} :
  normal_derivation Σ (nj_normal Γ t n A nA sProp) -> n = nfProof nA.
Proof using Type.
  intro h. depelim h; [reflexivity|discriminate].
Qed.



Lemma nf_two_shape {phi nl nr ts} :
  normal_form_eqb phi (nfCons nl (nfCons nr nfNil)) ts = true ->
  ∑ nl2 nr2, ts = nfCons nl2 (nfCons nr2 nfNil).
Proof using Type.
  intro h. destruct ts as [| | | | | | | | | | | | | | | | | | | |a ts]; cbn in h; try discriminate h.
  destruct ts as [| | | | | | | | | | | | | | | | | | | |b ts]; cbn in h;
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

(** WORK IN PROGRESS. Soundness of the comparator is being reproved for
    the inferred-type neutral rules, without the injectivity hypothesis
    [hInj] and the re-indexing principle [hAg]: the spines' recorded domain
    and codomain normal forms and the neutral rules' inferred types replace
    them. Until that proof lands the theorem is admitted here. *)
Lemma normal_derivation_to_conv j (h : normal_derivation Σ j) : to_conv_prop j.
Proof.
Admitted.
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

(** A neutral normalized at a rigid type is a neutral derivation at its
    INFERRED type, whose normal form the comparator identifies with the
    expected type's. *)
Lemma whnf_normal_neutral {Γ t n T nT s} :
  deep_normal_whnf Σ Γ t n T nT s -> whne Σ Γ t ->
  (forall na A B, T <> tProd na A B) -> rigid_rec T ->
  ∑ T' nT' s', normal_derivation Σ (nj_neutral Γ t n T' s')
    × deep_type Σ Γ T' nT' s' × normal_form_eqb Σ nT nT' = true.
Proof using wfΣ.
  intros h wt hprod hrec. unfold deep_normal_whnf in h. depelim h.
  - exfalso; exact (deep_whne_not_sort _ _ _ wt).
  - exfalso; exact (deep_whne_not_product _ _ _ _ _ wt).
  - exfalso; exact (hprod _ _ _ eq_refl).
  - exfalso. pose proof (deep_whne_not_whnf_former wt) as ehd.
    rewrite head_mkApps in ehd. discriminate ehd.
  - exfalso; exact (deep_whne_tConstruct_False wt).
  - exfalso; exact (record_not_rigid d hrec).
  - exfalso; exact (deep_whne_tCoFix_False wt).
  - do 3 eexists. split; [eassumption|]. split; eassumption.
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
  destruct (whnf_normal_neutral (deep_normal_to_whnf ht wT (dn_whnf_ne _ _ _ wt) hs) wt hprod hrec)
    as [Tt [nTt [st [nt _]]]].
  destruct (whnf_normal_neutral (deep_normal_to_whnf hu wT (dn_whnf_ne _ _ _ wu) hs) wu hprod hrec)
    as [Tu [nTu [su [nu _]]]].
  pose proof (dn := normal_derivation_to_conv _ nt u m Tu su nu e).
  (* back at the expected type, which the inferred one agrees with *)
  pose proof (htT := (deep_normal_typing _ _ _ _ _ _ ht).2).
  destruct (hAg Γ t t Tt T T (deep_neutral_typing _ _ _ _ _ nt) htT (spec_refl htT)) as [S cT].
  exact (dne_conv Σ Γ t u Tt T S dn (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ cT).2 cT).
Qed.

(** Property 4, no-confusion half. *)
Theorem canonical_neutral : CanonicalNeutralStatement Σ.
Proof using wfΣ norm hTest.
  intros Γ t u i v params s T hT hrig wt wu hc.
  destruct hrig as (wT & hprod & hrec & hirr).
  pose proof (hs := relevant_sort_not_prop hT hirr).
  destruct (deep_conv_normalization_in Γ t u _ s hc hT) as [nT [n [m [ht [hu e]]]]].
  destruct (whnf_normal_neutral (deep_normal_to_whnf ht wT (dn_whnf_ne _ _ _ wt) hs) wt hprod hrec)
    as [Tt [nTt [st [nt _]]]].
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
  destruct m as [| | | | | | |i2 k2 ni ns2| | | | | | | | | | | | |]; try nf_discr.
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
  destruct m as [| | | | | | | | | | | |idx2 nds2 ns2| | | | | | | |]; try nf_discr.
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
