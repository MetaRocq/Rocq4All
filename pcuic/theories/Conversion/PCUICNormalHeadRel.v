(* Distributed under the terms of the MIT license. *)
(** Presentation of a weak-head normal closure.

   If the left term of a related pair is weak-head normal, at a rigid type,
   the right term reduces to a weak-head normal form with the same head: an
   equal sort, a product with related domain and codomain, or a neutral
   spine with related arguments ([COMPLETENESS_PLAN.md], section 3.2). This
   is the second instance of the closure analysis of
   [PCUICNormalSimTerm.v]; the deep lemma consumes it rule by rule. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec
  PCUICInstTyp PCUICConvStatements PCUICCumulTypingCore PCUICTypeJoin.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalFormEquality PCUICNormalReduction PCUICNormalDet PCUICNormalSound
  PCUICNormalRename PCUICNormalInjectivity PCUICNormalComplete PCUICAlgoConvSound
  PCUICNormalTransport PCUICNormalInst PCUICNormalClosure
  PCUICNormalSource PCUICNormalEta PCUICNormalSim PCUICNormalSimTyping
  PCUICNormalSimTerm.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

(** The normal forms of neutrals. *)
Definition neutral_nf (n : normal_form) : bool :=
  match n with
  | nfRel _ | nfConst _ _ | nfApp _ _ _ _ | nfCase _ _ _ _ _ _ _ _ _ _ | nfProj _ _ _ _
  | nfFix _ _ _ => true
  | _ => false
  end.

Section NeutralShape.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma neutral_nf_shape {j} (h : normal_derivation Σ j) :
  forall Γ t n A s, j = nj_neutral Γ t n A s -> neutral_nf n = true.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: first [reflexivity|eauto].
Qed.

End NeutralShape.

(** The canonical typing of a sort. *)
Lemma sort_typing_canon {cf : checker_flags} {Σ : global_env_ext} {Γ s T} :
  typing Σ Γ (tSort s) T -> typing Σ Γ (tSort s) (tSort (Sort.super s)).
Proof.
  intro H. depind H.
  - now apply type_Sort.
  - eauto.
Qed.

Section Present.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).
Context (no_records : forall p mdecl idecl cdecl pdecl,
  declared_projection Σ p mdecl idecl cdecl pdecl -> False).

(** A sort is not a function. *)
Lemma sort_not_function {Γ s na A B} : typing Σ Γ (tSort s) (tProd na A B) -> False.
Proof using wfΣ norm hInj gaps htel.
  intro h.
  destruct (product_type_unique hInj gaps htel h (sort_typing_canon h) whred_refl)
    as (na' & D' & C' & r & _).
  pose proof (whred_tSort r) as e. discriminate e.
Qed.

(** The right source of a sort reduces to a sort, equal for the comparator. *)
Lemma related_sort {Ξ Ξ' s g'} :
  nf_related Σ Ξ Ξ' (tSort s) g' ->
  ∑ s', whred Σ Ξ' g' (tSort s') × (normal_sort_eqb Σ s s' = true).
Proof using wfΣ norm hInj gaps htel no_records.
  intros [A A' n n' nA nA' srt srt' p p' h h' e eA|n n' srt srt' h h' e|n n' A A' srt srt' h h' e].
  - assert (en : n = nfSort s).
    { unfold deep_normal in h. inversion h; subst; [discriminate p|].
      match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
      match goal with r : normal_derivation _ (nj_red _ (tSort s) ?t) |- _ =>
        pose proof (whred_tSort r) as ee; subst t end.
      match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
      all: try solve [exfalso; solve_discr].
      - reflexivity.
      - exfalso. eapply sort_not_function; eassumption.
      - exfalso. eapply no_records; eassumption.
      - exfalso.
        match goal with H : normal_derivation _ (nj_neutral _ (tSort _) _ _ _) |- _ =>
          exact (deep_whne_not_sort _ _ _ (normal_derivation_neutral_whne H)) end. }
    subst n. destruct n'; try discriminate e. cbn in e.
    unfold deep_normal in h'. inversion h'; subst.
    match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
    match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
    + eexists. split; eassumption.
    + exfalso.
      match goal with H : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
        pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end.
  - assert (en : n = nfSort s).
    { unfold deep_type in h. inversion h; subst.
      match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
      match goal with r : normal_derivation _ (nj_red _ (tSort s) ?t) |- _ =>
        pose proof (whred_tSort r) as ee; subst t end.
      match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
      all: try solve [exfalso; solve_discr].
      - reflexivity.
      - exfalso.
        match goal with H : normal_derivation _ (nj_neutral _ (tSort _) _ _ _) |- _ =>
          exact (deep_whne_not_sort _ _ _ (normal_derivation_neutral_whne H)) end. }
    subst n. destruct n'; try discriminate e. cbn in e.
    unfold deep_type in h'. inversion h'; subst.
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
    + eexists. split; eassumption.
    + exfalso.
      match goal with H : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
        pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end.
  - exfalso. exact (deep_whne_not_sort _ _ _ (normal_derivation_neutral_whne h)).
Qed.

(** The right source of a product reduces to a product, with related domain
    and codomain. *)
Lemma related_prod {Ξ Ξ' na A B g'} :
  nf_related Σ Ξ Ξ' (tProd na A B) g' ->
  ∑ na' A' B', whred Σ Ξ' g' (tProd na' A' B') ×
    (na.(binder_relevance) = na'.(binder_relevance)) ×
    nf_related Σ Ξ Ξ' A A' × nf_related Σ (Ξ ,, vass na A) (Ξ' ,, vass na' A') B B'.
Proof using wfΣ norm hInj gaps htel no_records.
  assert (prod_not_function : forall Γ na0 A0 B0 na1 D C,
    typing Σ Γ (tProd na0 A0 B0) (tProd na1 D C) -> False).
  { intros Γ na0 A0 B0 na1 D C hp.
    destruct (inversion_Prod_principal hp) as (s1 & s2 & _ & _ & hps).
    destruct (product_type_unique hInj gaps htel hp hps whred_refl) as (na' & D' & C' & r & _).
    pose proof (whred_tSort r) as e. discriminate e. }
  (* The right side, once the left normal form is known to be a product. *)
  assert (right_term : forall n'1 n'2 G' nG' srt' r0, Sort.is_prop srt' = false ->
    deep_normal Σ Ξ' g' (nfProd r0 n'1 n'2) G' nG' srt' ->
    ∑ na' A' B' s1' s2', whred Σ Ξ' g' (tProd na' A' B') × (r0 = na'.(binder_relevance)) ×
      deep_type Σ Ξ' A' n'1 s1' × deep_type Σ (Ξ' ,, vass na' A') B' n'2 s2').
  { intros n'1 n'2 G' nG' srt' r0 p' h'. unfold deep_normal in h'. inversion h'; subst.
    match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
    match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
    - eexists _, _, _, _, _. split; [eassumption|]. split; [reflexivity|]. split; eassumption.
    - exfalso.
      match goal with H : normal_derivation _ (nj_neutral _ _ (nfProd _ _ _) _ _) |- _ =>
        pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end. }
  assert (right_type : forall n'1 n'2 srt' r0,
    deep_type Σ Ξ' g' (nfProd r0 n'1 n'2) srt' ->
    ∑ na' A' B' s1' s2', whred Σ Ξ' g' (tProd na' A' B') × (r0 = na'.(binder_relevance)) ×
      deep_type Σ Ξ' A' n'1 s1' × deep_type Σ (Ξ' ,, vass na' A') B' n'2 s2').
  { intros n'1 n'2 srt' r0 h'. unfold deep_type in h'. inversion h'; subst.
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
    - eexists _, _, _, _, _. split; [eassumption|]. split; [reflexivity|]. split; eassumption.
    - exfalso.
      match goal with H : normal_derivation _ (nj_neutral _ _ (nfProd _ _ _) _ _) |- _ =>
        pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end. }
  intros [G G' n n' nG nG' srt srt' p p' h h' e eG|n n' srt srt' h h' e|n n' G G' srt srt' h h' e].
  - assert (en : ∑ nA nB s1 s2, (n = nfProd na.(binder_relevance) nA nB) ×
      deep_type Σ Ξ A nA s1 × deep_type Σ (Ξ,, vass na A) B nB s2).
    { unfold deep_normal in h. inversion h; subst; [discriminate p|].
      match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
      match goal with r : normal_derivation _ (nj_red _ (tProd na A B) ?t) |- _ =>
        pose proof (whred_tProd r) as ee; subst t end.
      match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
      all: try solve [exfalso; solve_discr].
      - eexists _, _, _, _. split; [reflexivity|split; eassumption].
      - exfalso. eapply prod_not_function; eassumption.
      - exfalso. eapply no_records; eassumption.
      - exfalso.
        match goal with H : normal_derivation _ (nj_neutral _ (tProd _ _ _) _ _ _) |- _ =>
          exact (deep_whne_not_product _ _ _ _ _ (normal_derivation_neutral_whne H)) end. }
    destruct en as (nA & nB & s1 & s2 & -> & hA & hB).
    destruct n'; try discriminate e. cbn [normal_form_eqb] in e.
    move/andP: e => [/andP [er eA] eB]. apply eqb_eq in er.
    destruct (right_term _ _ _ _ _ _ p' h') as (na' & A' & B' & s1' & s2' & rr & -> & hA' & hB').
    exists na', A', B'. split; [exact rr|]. split; [exact er|].
    split; [exact (nfr_type Σ _ _ _ _ _ _ _ _ hA hA' eA)|exact (nfr_type Σ _ _ _ _ _ _ _ _ hB hB' eB)].
  - assert (en : ∑ nA nB s1 s2, (n = nfProd na.(binder_relevance) nA nB) ×
      deep_type Σ Ξ A nA s1 × deep_type Σ (Ξ,, vass na A) B nB s2).
    { unfold deep_type in h. inversion h; subst.
      match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
      match goal with r : normal_derivation _ (nj_red _ (tProd na A B) ?t) |- _ =>
        pose proof (whred_tProd r) as ee; subst t end.
      match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
      all: try solve [exfalso; solve_discr].
      - eexists _, _, _, _. split; [reflexivity|split; eassumption].
      - exfalso.
        match goal with H : normal_derivation _ (nj_neutral _ (tProd _ _ _) _ _ _) |- _ =>
          exact (deep_whne_not_product _ _ _ _ _ (normal_derivation_neutral_whne H)) end. }
    destruct en as (nA & nB & s1 & s2 & -> & hA & hB).
    destruct n'; try discriminate e. cbn [normal_form_eqb] in e.
    move/andP: e => [/andP [er eA] eB]. apply eqb_eq in er.
    destruct (right_type _ _ _ _ h') as (na' & A' & B' & s1' & s2' & rr & -> & hA' & hB').
    exists na', A', B'. split; [exact rr|]. split; [exact er|].
    split; [exact (nfr_type Σ _ _ _ _ _ _ _ _ hA hA' eA)|exact (nfr_type Σ _ _ _ _ _ _ _ _ hB hB' eB)].
  - exfalso. exact (deep_whne_not_product _ _ _ _ _ (normal_derivation_neutral_whne h)).
Qed.

End Present.

Section Presentation.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).
Context (hirr : forall Ξ Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst (Σ := Σ) Ξ Δ σ).
Context (no_records : forall p mdecl idecl cdecl pdecl,
  declared_projection Σ p mdecl idecl cdecl pdecl -> False).
Context (hfrag : forall Ξ v, whne Σ Ξ v -> ∑ y, head_var v = Some y).
Context {Δ Δ' : context} (w : wf_local Σ Δ) (w' : wf_local Σ Δ').

(** The function fragment has no inductive data yet (milestone D). *)
Context (no_data : forall Ξ Ξ' v g', nf_related Σ Ξ Ξ' v g' ->
  (∑ i u args, v = mkApps (tInd i u) args) + (∑ i k u args, v = mkApps (tConstruct i k u) args) +
  (∑ mfix idx args, v = mkApps (tCoFix mfix idx) args) -> False).

(** Neutral spines with related arguments. *)
Inductive neutral_rel : term -> term -> Type :=
| nr_rel i : neutral_rel (tRel i) (tRel i)
| nr_app f f' a a' : neutral_rel f f' -> clos_rel Σ Δ Δ' a a' ->
    neutral_rel (tApp f a) (tApp f' a').

(** The same head, with related components. *)
Inductive head_rel : term -> term -> Type :=
| hr_sort s s' : normal_sort_eqb Σ s s' = true -> head_rel (tSort s) (tSort s')
| hr_prod na na' A A' B B' :
    na.(binder_relevance) = na'.(binder_relevance) ->
    clos_rel Σ Δ Δ' A A' -> clos_rel Σ (Δ ,, vass na A) (Δ' ,, vass na' A') B B' ->
    head_rel (tProd na A B) (tProd na' A' B')
| hr_ne N N' : neutral_rel N N' -> head_rel N N'.

Lemma neutral_rel_mkApps {N N' l l'} :
  neutral_rel N N' -> All2 (clos_rel Σ Δ Δ') l l' -> neutral_rel (mkApps N l) (mkApps N' l').
Proof using Type.
  intros hN hl. revert N N' hN. induction hl as [|a a' l l' ha hl IH]; intros N N' hN; [exact hN|].
  cbn. apply IH. now apply nr_app.
Qed.

(** A sort, a product or an abstraction that is weak-head normal is not
    applied. *)
Lemma whnf_former_spine {Γ v l} :
  whnf Σ Γ (mkApps v l) -> PCUICWeakHead.whnf_former v = true -> isApp v = false ->
  (forall i u, v <> tInd i u) -> (forall i k u, v <> tConstruct i k u) ->
  (forall mfix idx, v <> tCoFix mfix idx) -> l = [].
Proof using Type.
  intros h hv ha hi hc hf.
  assert (hd : head (mkApps v l) = v).
  { rw head_mkApps. destruct v; try discriminate ha; reflexivity. }
  unfold whnf in h. inversion h; subst.
  - match goal with X : normal_derivation _ (nj_whne _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former X) as e end.
    rw hd in e. congruence.
  - destruct l as [|a l _] using rev_ind; [reflexivity|].
    match goal with e : _ = mkApps _ (_ ++ _) |- _ => rw mkApps_app in e; discriminate e end.
  - destruct l as [|a l _] using rev_ind; [reflexivity|].
    match goal with e : _ = mkApps _ (_ ++ _) |- _ => rw mkApps_app in e; discriminate e end.
  - destruct l as [|a l _] using rev_ind; [reflexivity|].
    match goal with e : _ = mkApps _ (_ ++ _) |- _ => rw mkApps_app in e; discriminate e end.
  - exfalso. rw head_mkApps in hd.
    match goal with e : mkApps _ _ = mkApps _ _ |- _ =>
      apply (f_equal head) in e; rw !head_mkApps in e; cbn in e; rw hd in e;
      exact (hi _ _ (eq_sym e)) end.
  - exfalso. rw head_mkApps in hd.
    match goal with e : mkApps _ _ = mkApps _ _ |- _ =>
      apply (f_equal head) in e; rw !head_mkApps in e; cbn in e; rw hd in e;
      exact (hc _ _ _ (eq_sym e)) end.
  - exfalso. rw head_mkApps in hd.
    match goal with e : mkApps _ _ = mkApps _ _ |- _ =>
      apply (f_equal head) in e; rw !head_mkApps in e; cbn in e; rw hd in e;
      exact (hf _ _ (eq_sym e)) end.
Qed.

(** The conclusion of the presentation. *)
Definition present_concl (T T' : term) : Type :=
  whnf Σ Δ T -> ∑ W', whred Σ Δ' T' W' × head_rel T W'.

Theorem present {F F'} : clos_rel Σ Δ Δ' F F' ->
  spine_prop (Σ := Σ)
    (fun T T' => sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') T T' -> present_concl T T') Δ Δ' F F'.
Proof using wfΣ norm hInj gaps htel hHead hirr no_records hfrag w w' no_data.
  apply (analysis hInj gaps htel hHead hirr no_records w w' present_concl).
  - intros T T' T1' r q hw. destruct (q hw) as (W' & r1 & hh).
    exists W'. exact (whred_trans r r1, hh).
  - intros T T1 T' st _ hw. exfalso. exact (deep_whnf_nostep_det hw st).
  - (* canonical sources *)
    intros Ξ Ξ' v g' σ σ' l l' hcan hn el hs hs' hr hl hyp hw.
    destruct hcan as [s|na A B|na A b ->|i u args|i k u args|mfix idx args].
    + (* a sort *)
      assert (l = []) as ->.
      { eapply (whnf_former_spine (v := tSort s)); [exact hw|reflexivity|reflexivity|..];
          intros; discriminate. }
      depelim hl.
      destruct (related_sort hInj gaps htel no_records hn) as (s' & r & es).
      exists (tSort s'). split; [exact (whred_inst w' hs' (hirr _ _ _ w' hs') r)|].
      now apply hr_sort.
    + (* a product *)
      assert (l = []) as ->.
      { eapply (whnf_former_spine (v := (tProd na A B).[σ])); [exact hw|reflexivity|reflexivity|..];
          intros; discriminate. }
      depelim hl.
      destruct (related_prod hInj gaps htel no_records hn) as (na' & A' & B' & r & er & hnA & hnB).
      pose proof (whred_inst w' hs' (hirr _ _ _ w' hs') r) as rr.
      destruct hyp as [hrig [AT' hT']]. destruct (rigid_typing hrig) as [AT hT].
      cbn in hT, hT', rr |- *.
      pose proof (whred_typing gaps hHead hT' rr) as hT1'.
      destruct (inversion_Prod_principal hT) as (s1 & s2 & _ & hB & _).
      destruct (inversion_Prod_principal hT1') as (s1' & s2' & _ & hB' & _).
      pose proof (wext := typing_wf_local hB). pose proof (wext' := typing_wf_local hB').
      exists (tProd na' A'.[σ'] B'.[up 1 σ']). split; [exact rr|].
      apply hr_prod; [exact er|exact (cr_clos Σ Δ Δ' Ξ Ξ' A A' σ σ' el hnA hs hs' hr)|].
      replace B.[up 1 σ] with B.[⇑ σ] by (apply inst_ext; symmetry; apply up_Up).
      replace B'.[up 1 σ'] with B'.[⇑ σ'] by (apply inst_ext; symmetry; apply up_Up).
      refine (cr_clos Σ _ _ (Ξ ,, vass na A) (Ξ' ,, vass na' A') B B' (⇑ σ) (⇑ σ') _ hnB
        (well_subst_Up wext hs) (well_subst_Up wext' hs') (clos_sub_up wext wext' hr)).
      cbn. now rw el.
    + (* an unapplied abstraction is at a product type *)
      exfalso. depelim hl. cbn in hyp.
      destruct hn as [G G' n n' nG nG' srt srt' p p' h h' e eG|n n' srt srt' h h' e|n n' G G' srt srt' h h' e].
      * destruct (lambda_term_prod no_records p h) as (na1 & D & C & rG).
        pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
        exact (rigid_not_product hInj gaps htel hyp.1
          (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) rGi).
      * unfold deep_type in h. inversion h; subst.
        match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
        match goal with r : normal_derivation _ (nj_red _ (tLambda na A b) ?t),
          v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
          pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_lambda Σ _ na A b)) as ee;
          subst t end.
        match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
        all: try solve [solve_discr].
        match goal with H : normal_derivation _ (nj_neutral _ (tLambda _ _ _) _ _ _) |- _ =>
          exact (deep_whne_tLambda_False (normal_derivation_neutral_whne H)) end.
      * exact (deep_whne_tLambda_False (normal_derivation_neutral_whne h)).
    + exfalso. apply (no_data _ _ _ _ hn). left; left. now eexists _, _, _.
    + exfalso. apply (no_data _ _ _ _ hn). left; right. now eexists _, _, _, _.
    + exfalso. apply (no_data _ _ _ _ hn). right. now eexists _, _, _.
  - (* a variable of the context heads a neutral spine *)
    intros i l l' hl _ _. exists (mkApps (tRel i) l'). split; [apply whred_refl|].
    apply hr_ne. exact (neutral_rel_mkApps (nr_rel i) hl).
  - exact hfrag.
Qed.

End Presentation.
