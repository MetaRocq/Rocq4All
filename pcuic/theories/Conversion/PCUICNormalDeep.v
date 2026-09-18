(* Distributed under the terms of the MIT license. *)
(** The deep closure lemma: related closures have equal normal forms.

   By induction on the left derivation ([COMPLETENESS_PLAN.md], section
   3.2), using the simulation along a reduction and the presentation of
   weak-head normal forms. This file starts with the relation between the
   two contexts. *)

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
  PCUICNormalTransport PCUICNormalInst PCUICNormalClosure PCUICNormalSource
  PCUICNormalEta PCUICNormalSim
  PCUICNormalSimTyping PCUICNormalSimTerm PCUICNormalHeadRel.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Section Contexts.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Related contexts: the same length, local definitions at the same
    positions with related bodies, and related types of variables. *)
Definition ctx_rel (Δ Δ' : context) : Type :=
  (#|Δ| = #|Δ'|) ×
  (forall i b, option_map decl_body (nth_error Δ i) = Some (Some b) ->
    ∑ b', (option_map decl_body (nth_error Δ' i) = Some (Some b')) ×
      clos_rel Σ Δ Δ' (lift0 (S i) b) (lift0 (S i) b')) ×
  (forall i b', option_map decl_body (nth_error Δ' i) = Some (Some b') ->
    ∑ b, option_map decl_body (nth_error Δ i) = Some (Some b)) ×
  (forall i d d', nth_error Δ i = Some d -> nth_error Δ' i = Some d' ->
    clos_rel Σ Δ Δ' (lift0 (S i) d.(decl_type)) (lift0 (S i) d'.(decl_type))).

Lemma lift0_S_shift i t : lift0 (S (S i)) t = (lift0 (S i) t).[↑].
Proof using Type. now sigma. Qed.

(** Extension by related domains. *)
Lemma ctx_rel_ext {Δ Δ' na na' A A'} :
  ctx_rel Δ Δ' -> wf_local Σ (Δ ,, vass na A) -> wf_local Σ (Δ' ,, vass na' A') ->
  clos_rel Σ Δ Δ' A A' -> ctx_rel (Δ ,, vass na A) (Δ' ,, vass na' A').
Proof using wfΣ.
  intros (el & hb & hb' & ht) w w' hA. repeat split.
  - cbn. now rw el.
  - intros [|i] b e; cbn in e; [discriminate e|].
    destruct (hb i b e) as (b' & e' & hc). exists b'. split; [exact e'|].
    rw !lift0_S_shift. exact (clos_rel_shift w w' hc).
  - intros [|i] b' e; cbn in e; [discriminate e|]. exact (hb' i b' e).
  - intros [|i] d d' e e'; cbn in e, e'.
    + noconf e. noconf e'. cbn.
      replace (lift0 1 A) with A.[↑] by now sigma.
      replace (lift0 1 A') with A'.[↑] by now sigma.
      exact (clos_rel_shift w w' hA).
    + rw !lift0_S_shift. exact (clos_rel_shift w w' (ht i d d' e e')).
Qed.

End Contexts.

Section Tools.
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
Context (no_data : forall Ξ Ξ' v g', nf_related Σ Ξ Ξ' v g' ->
  (∑ i u args, v = mkApps (tInd i u) args) + (∑ i k u args, v = mkApps (tConstruct i k u) args) +
  (∑ mfix idx args, v = mkApps (tCoFix mfix idx) args) -> False).
Context {Δ Δ' : context} (w : wf_local Σ Δ) (w' : wf_local Σ Δ') (hctx : ctx_rel (Σ := Σ) Δ Δ').

Local Abbreviation shyp := (sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ')).

(** A reduction of the left closure to a weak-head normal form is matched by
    a reduction of the right one to the same head. *)
Lemma present_red {T T' W} :
  clos_rel Σ Δ Δ' T T' -> shyp T T' -> whred Σ Δ T W -> whnf Σ Δ W ->
  ∑ W', whred Σ Δ' T' W' × head_rel (Σ := Σ) (Δ := Δ) (Δ' := Δ') W W'.
Proof using wfΣ norm hInj gaps htel hHead hirr no_records hfrag no_data w w' hctx.
  intros hc hyp r hw.
  destruct (sim_red hInj gaps htel hHead hirr no_records w w' hfrag hctx.2.1 r _ _ eq_refl
    T' hc hyp) as (T1' & r1 & hc1 & hyp1).
  destruct (present hInj gaps htel hHead hirr no_records hfrag w w' no_data hc1 [] [] All2_nil
    hyp1 hw) as (W' & r2 & hh).
  exists W'. exact (whred_trans r1 r2, hh).
Qed.

(** What is known of a pair of types. *)
Lemma type_sim_hyp {A A' s s'} :
  typing Σ Δ A (tSort s) -> typing Σ Δ' A' (tSort s') -> shyp A A'.
Proof using wfΣ.
  intros h h'. split; [|now exists (tSort s')].
  destruct (PCUICValidityFull.validity_sort_full h) as [S hS].
  exists (tSort s), (Sort.super s). split; [exact h|]. split; [exact (sort_typing_canon hS)|].
  split; [now destruct s|].
  intros na D C r. pose proof (whred_tSort r) as e. discriminate e.
Qed.

(** What is known of a pair of relevant terms, the left one at a type whose
    weak-head normal form is not a product. *)
Lemma term_sim_hyp {T T' A A0 A' s} :
  typing Σ Δ T A -> typing Σ Δ A (tSort s) -> Sort.is_prop s = false ->
  whred Σ Δ A A0 -> whnf Σ Δ A0 -> (forall na D C, A0 <> tProd na D C) ->
  typing Σ Δ' T' A' -> shyp T T'.
Proof using wfΣ.
  intros hT hA p r hw hn hT'. split; [|now exists A'].
  exists A, s. split; [exact hT|]. split; [exact hA|]. split; [exact p|].
  intros na D C r'.
  exact (hn _ _ _ (deep_whnf_unique_det r hw r' (dn_whnf_prod Σ Δ na D C))).
Qed.

End Tools.

Section Deep.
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
Context (no_data : forall Ξ Ξ' v g', nf_related Σ Ξ Ξ' v g' ->
  (∑ i u args, v = mkApps (tInd i u) args) + (∑ i k u args, v = mkApps (tConstruct i k u) args) +
  (∑ mfix idx args, v = mkApps (tCoFix mfix idx) args) -> False).

Local Abbreviation hrel Δ Δ' := (head_rel (Σ := Σ) (Δ := Δ) (Δ' := Δ')).
Local Abbreviation nrel Δ Δ' := (neutral_rel (Σ := Σ) (Δ := Δ) (Δ' := Δ')).

(** The conclusion for types: equal normal forms, and equal sorts. *)
Definition type_concl (n n' : normal_form) (s s' : sort) : Type :=
  (normal_form_eqb Σ n n' = true) × (normal_sort_eqb Σ s s' = true).

(** The inferred types of related neutrals: the right one is known up to
    weak-head reduction, since [dn_neutral_red] may have reduced it. *)
Definition type_link (Δ Δ' : context) (A A' : term) : Type :=
  ∑ A'' S, clos_rel Σ Δ Δ' A A'' × whred_joinable Σ Δ' A'' A' × typing Σ Δ' A'' (tSort S).

(** The motive of the deep lemma. The subject of a type or term derivation
    is a reduct of the left term of the closure. *)
Definition K_prop (j : normalization_judgment) : Type :=
  match j with
  | nj_type Δ T0 n s => forall Δ' T T' n' s',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      clos_rel Σ Δ Δ' T T' -> whred Σ Δ T T0 -> typing Σ Δ T (tSort s) ->
      deep_type Σ Δ' T' n' s' -> type_concl n n' s s'
  | nj_type_whnf Δ W n s => forall Δ' W' n' s',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      hrel Δ Δ' W W' -> deep_type Σ Δ' W' n' s' -> type_concl n n' s s'
  | nj_normal Δ T0 n A nA s => forall Δ' T T' A' n' nA' s',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      clos_rel Σ Δ Δ' T T' -> whred Σ Δ T T0 -> typing Σ Δ T A ->
      clos_rel Σ Δ Δ' A A' -> deep_normal Σ Δ' T' n' A' nA' s' ->
      (normal_form_eqb Σ n n' = true) × (normal_form_eqb Σ nA nA' = true)
  | nj_normal_whnf Δ W n A0 nA s => forall Δ' T T' A A' n' nA' s',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      clos_rel Σ Δ Δ' T T' -> whred Σ Δ T W -> whnf Σ Δ W -> typing Σ Δ T A ->
      typing Σ Δ A (tSort s) -> whred Σ Δ A A0 -> whnf Σ Δ A0 ->
      clos_rel Σ Δ Δ' A A' -> Sort.is_prop s = false ->
      deep_normal Σ Δ' T' n' A' nA' s' ->
      (normal_form_eqb Σ n n' = true) × (normal_form_eqb Σ nA nA' = true)
  | nj_neutral Δ N n A s => forall Δ' N' n' A' s',
      wf_local Σ Δ -> wf_local Σ Δ' -> ctx_rel (Σ := Σ) Δ Δ' ->
      nrel Δ Δ' N N' -> normal_derivation Σ (nj_neutral Δ' N' n' A' s') ->
      (normal_form_eqb Σ n n' = true) × type_link Δ Δ' A A'
  | _ => unit
  end.

(** Types: the reduction phase. *)
Lemma K_type_red {Γ A A0 nA s} :
  normal_derivation Σ (nj_red_type Γ A A0 s) -> K_prop (nj_type_whnf Γ A0 nA s) ->
  K_prop (nj_type Γ A nA s).
Proof using wfΣ norm hInj gaps htel hHead hirr no_records hfrag no_data.
  intros hr IH Δ' T T' n' s' w w' hctx hc rT hT D'.
  inversion hr; subst.
  pose proof (deep_type_typing _ _ _ _ _ D') as hT'.
  match goal with r : normal_derivation _ (nj_red _ A A0), v : normal_derivation _ (nj_whnf _ A0) |- _ =>
    destruct (present_red hInj gaps htel hHead hirr no_records hfrag no_data w w' hctx hc
      (type_sim_hyp hT hT') (whred_trans rT r) v) as (W' & r' & hh) end.
  exact (IH Δ' W' n' s' w w' hctx hh
    (deep_type_reduct gaps (whred_typing gaps hHead hT' r') r' D')).
Qed.

(** The right derivation of a sort. *)
Lemma deep_type_sort_inv {Γ s n S} :
  deep_type Σ Γ (tSort s) n S -> (n = nfSort s) × (normal_sort_eqb Σ S (Sort.super s) = true).
Proof using wfΣ.
  intro h. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ (tSort s) ?t) |- _ =>
    pose proof (whred_tSort r) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - split; [reflexivity|assumption].
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (tSort _) _ _ _) |- _ =>
      exact (deep_whne_not_sort _ _ _ (normal_derivation_neutral_whne H)) end.
Qed.

(** The right derivation of a product. *)
Lemma deep_type_prod_inv {Γ na A B n S} :
  deep_type Σ Γ (tProd na A B) n S ->
  ∑ nA nB s1 s2, (n = nfProd na.(binder_relevance) nA nB) ×
    (normal_sort_eqb Σ S (Sort.sort_of_product s1 s2) = true) ×
    deep_type Σ Γ A nA s1 × deep_type Σ (Γ ,, vass na A) B nB s2.
Proof using wfΣ.
  intro h. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ (tProd na A B) ?t) |- _ =>
    pose proof (whred_tProd r) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - eexists _, _, _, _. split; [reflexivity|]. split; [eassumption|]. split; eassumption.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (tProd _ _ _) _ _ _) |- _ =>
      exact (deep_whne_not_product _ _ _ _ _ (normal_derivation_neutral_whne H)) end.
Qed.

(** Types: a sort. *)
Lemma K_type_sort {Γ s S} :
  normal_sort_eqb Σ S (Sort.super s) = true -> K_prop (nj_type_whnf Γ (tSort s) (nfSort s) S).
Proof using wfΣ.
  intros eS Δ' W' n' s' w w' hctx hh D'.
  inversion hh as [s0 s0' es| |N N' hN]; subst.
  - destruct (deep_type_sort_inv D') as [-> eS']. split; [exact es|].
    eapply normal_sort_eqb_trans; [exact eS|].
    eapply normal_sort_eqb_trans; [exact (normal_sort_eqb_super es)|].
    now apply normal_sort_eqb_sym.
  - inversion hN.
Qed.

(** Types: a product. *)
Lemma K_type_prod {Γ na A B s1 s2 S nA nB} :
  normal_sort_eqb Σ S (Sort.sort_of_product s1 s2) = true ->
  deep_type Σ Γ A nA s1 -> deep_type Σ (Γ ,, vass na A) B nB s2 ->
  K_prop (nj_type Γ A nA s1) -> K_prop (nj_type (Γ ,, vass na A) B nB s2) ->
  K_prop (nj_type_whnf Γ (tProd na A B) (nfProd na.(binder_relevance) nA nB) S).
Proof using wfΣ.
  intros eS hA hB IHA IHB Δ' W' n' s' w w' hctx hh D'.
  inversion hh as [|na0 na' A0 A' B0 B' er hcA hcB|N N' hN]; subst.
  - destruct (deep_type_prod_inv D') as (nA' & nB' & s1' & s2' & -> & eS' & hA' & hB').
    destruct (IHA Δ' A A' nA' s1' w w' hctx hcA whred_refl (deep_type_typing _ _ _ _ _ hA) hA')
      as [eA e1].
    pose proof (wext := typing_wf_local (deep_type_typing _ _ _ _ _ hB)).
    pose proof (wext' := typing_wf_local (deep_type_typing _ _ _ _ _ hB')).
    destruct (IHB _ B B' nB' s2' wext wext' (ctx_rel_ext hctx wext wext' hcA) hcB whred_refl
      (deep_type_typing _ _ _ _ _ hB) hB') as [eB e2].
    split.
    + cbn [normal_form_eqb]. rw er eA eB. now rw eqb_refl.
    + eapply normal_sort_eqb_trans; [exact eS|].
      eapply normal_sort_eqb_trans; [exact (normal_sort_eqb_sort_of_product e1 e2)|].
      now apply normal_sort_eqb_sym.
  - inversion hN.
Qed.

(** ** Neutrals *)

Lemma neutral_rel_head_var {Δ Δ' N N'} :
  nrel Δ Δ' N N' -> ∑ i, (head_var N = Some i) × (head_var N' = Some i).
Proof using Type.
  induction 1 as [i|f f' a a' hf IH ha]; [now exists i|exact IH].
Qed.

(** A neutral on the left is one on the right: the two contexts have their
    local definitions at the same positions. *)
Lemma neutral_rel_whne {Δ Δ' N N'} :
  ctx_rel (Σ := Σ) Δ Δ' -> nrel Δ Δ' N N' -> whne Σ Δ N -> whne Σ Δ' N'.
Proof using Type.
  intros (el & hb & hb' & ht). induction 1 as [i|f f' a a' hf IH ha]; intro hne.
  - unfold whne in hne. inversion hne; subst; try solve [solve_discr].
    apply dn_whne_rel.
    match goal with e : option_map decl_body (nth_error Δ i) = Some None |- _ => rename e into e0 end.
    destruct (nth_error Δ i) as [d|] eqn:ed; [|discriminate e0].
    assert (hi : i < #|Δ'|) by (rw -el; apply nth_error_Some; congruence).
    destruct (nth_error Δ' i) as [d'|] eqn:ed'; [|apply nth_error_None in ed'; lia].
    cbn. destruct (decl_body d') as [b'|] eqn:eb'; [|reflexivity].
    exfalso. destruct (hb' i b') as [b eb]; [now rw ed' /= eb'|].
    rw ed in eb. cbn in eb, e0. congruence.
  - destruct (neutral_rel_head_var hf) as (i & ei & ei').
    unfold whne in hne. inversion hne; subst.
    + apply dn_whne_app; [now apply IH|exact (head_var_not_fix ei')].
    + exfalso. match goal with e : mkApps _ _ = tApp _ _ |- _ =>
        apply (f_equal head_var) in e; rw head_var_mkApps in e; cbn in e; congruence end.
    + exfalso. match goal with e : mkApps _ _ = tApp _ _ |- _ =>
        apply (f_equal head_var) in e; rw head_var_mkApps in e; cbn in e; congruence end.
    + exfalso. match goal with e : mkApps _ _ = tApp _ _ |- _ =>
        apply (f_equal head_var) in e; rw head_var_mkApps in e; cbn in e; congruence end.
    + exfalso. match goal with e : mkApps _ _ = tApp _ _ |- _ =>
        apply (f_equal head_var) in e; rw head_var_mkApps in e; cbn in e; congruence end.
Qed.

(** The right derivation of a variable. *)
Lemma neutral_var_right {j} (h : normal_derivation Σ j) :
  forall Γ i n A s, j = nj_neutral Γ (tRel i) n A s ->
  (n = nfRel i) × ∑ decl U, (nth_error Γ i = Some decl) ×
    whred Σ Γ (lift0 (S i) decl.(decl_type)) A × typing Σ Γ (lift0 (S i) decl.(decl_type)) (tSort U).
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: try solve [solve_discr].
  - split; [reflexivity|]. eexists _, _. split; [eassumption|]. split; [apply whred_refl|eassumption].
  - match goal with IH : forall Γ i n A s, nj_neutral _ _ _ _ _ = _ -> _ |- _ =>
      destruct (IH _ _ _ _ _ eq_refl) as [-> (decl & U & e & r & ht)] end.
    split; [reflexivity|]. exists decl, U. split; [exact e|]. split; [|exact ht].
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    eapply whred_trans; eassumption.
Qed.

Lemma K_neutral_rel {Γ i decl s} :
  nth_error Γ i = Some decl ->
  K_prop (nj_neutral Γ (tRel i) (nfRel i) (lift0 (S i) decl.(decl_type)) s).
Proof using Type.
  intros e Δ' N' n' A' s' w w' hctx hN D'. inversion hN; subst.
  destruct (neutral_var_right D' _ _ _ _ _ eq_refl) as [-> (decl' & U & e' & r & ht)].
  split; [cbn; apply eqb_refl|].
  exists (lift0 (S i) decl'.(decl_type)), U. split; [exact (hctx.2.2.2 i decl decl' e e')|].
  split; [|exact ht]. exists A'. split; [exact r|apply whred_refl].
Qed.

Lemma K_neutral_red {Γ t A A1 s n} :
  normal_derivation Σ (nj_red_type Γ A A1 s) ->
  K_prop (nj_neutral Γ t n A s) -> K_prop (nj_neutral Γ t n A1 s).
Proof using wfΣ norm hInj gaps htel hHead hirr no_records hfrag.
  intros hr IH Δ' N' n' A' s' w w' hctx hN D'.
  destruct (IH Δ' N' n' A' s' w w' hctx hN D') as [en (A'' & U & hc & hj & ht)].
  split; [exact en|]. inversion hr; subst.
  match goal with r : normal_derivation _ (nj_red _ A A1), hA : typing _ _ A (tSort s) |- _ =>
    destruct (sim_red hInj gaps htel hHead hirr no_records w w' hfrag hctx.2.1 r _ _ eq_refl
      A'' hc (type_sim_hyp hA ht)) as (Y & r' & hc1 & _) end.
  exists Y, U. split; [exact hc1|]. split; [exact (whred_joinable_red_l r' hj)|].
  exact (whred_typing gaps hHead ht r').
Qed.

End Deep.
