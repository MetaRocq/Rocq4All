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

Section Present.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).

(** Inductive types and their normal forms. *)
Lemma deep_type_ind_inv {Γ i u args n s} :
  deep_type Σ Γ (mkApps (tInd i u) args) n s -> ∑ ns, n = nfInd i (normal_instance u) ns.
Proof using wfΣ.
  intro h. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ _ ?t), v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_ind Σ Γ i u args)) as ee;
    subst t end.
  match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - match goal with e : mkApps (tInd _ _) _ = mkApps (tInd i u) args |- _ =>
      apply (f_equal head) in e; rw !head_mkApps in e; cbn in e; injection e as -> -> end.
    now eexists.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (mkApps (tInd _ _) _) _ _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee;
      rw head_mkApps in ee; discriminate ee end.
Qed.

Lemma type_whnf_nfInd_inv {Γ A i nu ns s} :
  normal_derivation Σ (nj_type_whnf Γ A (nfInd i nu ns) s) -> ∑ u args, A = mkApps (tInd i u) args.
Proof using Type.
  intro h. inversion h; subst.
  - now eexists _, _.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ _ (nfInd _ _ _) _ _) |- _ =>
      pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee; discriminate ee end.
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
Proof using wfΣ norm hInj gaps htel.
  intros [A A' n n' nA nA' srt srt' p p' h h' e eA|n n' srt srt' h h' e].
  - assert (en : n = nfSort s).
    { unfold deep_normal in h. inversion h; subst; [discriminate p|].
      match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
      match goal with r : normal_derivation _ (nj_red _ (tSort s) ?t) |- _ =>
        pose proof (whred_tSort r) as ee; subst t end.
      match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
      all: try solve [exfalso; solve_discr].
      - reflexivity.
      - exfalso. eapply sort_not_function; eassumption.
      - exfalso. eapply (sort_not_in_inductive hInj gaps htel); eassumption.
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
Qed.

(** The right source of a product reduces to a product, with related domain
    and codomain. *)
Lemma related_prod {Ξ Ξ' na A B g'} :
  nf_related Σ Ξ Ξ' (tProd na A B) g' ->
  ∑ na' A' B', whred Σ Ξ' g' (tProd na' A' B') ×
    (na.(binder_relevance) = na'.(binder_relevance)) ×
    nf_related Σ Ξ Ξ' A A' × nf_related Σ (Ξ ,, vass na A) (Ξ' ,, vass na' A') B B'.
Proof using wfΣ norm hInj gaps htel.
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
  intros [G G' n n' nG nG' srt srt' p p' h h' e eG|n n' srt srt' h h' e].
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
      - exfalso. eapply (prod_not_in_inductive hInj gaps htel); eassumption.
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
Context {Δ Δ' : context} (w : wf_local Σ Δ) (w' : wf_local Σ Δ').

(** Rigid sources: weak-head normal forms whose former an instantiation
    keeps. Data ([data_src]), and the neutrals whose head is neither a
    variable nor a constant. *)
Variant rigid_src (Ξ : context) (v : term) : Type :=
| rs_data : data_src v -> rigid_src Ξ v
| rs_stuck : whne Σ Ξ v -> atom_head v = false -> rigid_src Ξ v.

(** Neutral spines with related arguments. *)
(** The head is a variable, or a constant without a body, with equal
    instances. The application of a bare constant carries the related domain
    and codomain of its type, which the two instances of the declared type do
    not provide by themselves; so a bare constant is not the function of a
    plain application. *)
Inductive neutral_rel : term -> term -> Type :=
| nr_rel i : neutral_rel (tRel i) (tRel i)
| nr_const c u u' decl : declared_constant Σ c decl -> decl.(cst_body) = None ->
    normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
    neutral_rel (tConst c u) (tConst c u')
| nr_capp c u u' decl a a' : declared_constant Σ c decl -> decl.(cst_body) = None ->
    normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
    prod_rel (Σ := Σ) Δ Δ' (decl.(cst_type)@[u]) (decl.(cst_type)@[u']) ->
    clos_rel Σ Δ Δ' a a' -> neutral_rel (tApp (tConst c u) a) (tApp (tConst c u') a')
| nr_app f f' a a' : neutral_rel f f' -> (forall c u, f <> tConst c u) ->
    clos_rel Σ Δ Δ' a a' -> neutral_rel (tApp f a) (tApp f' a').

Lemma neutral_rel_atom {N N'} : neutral_rel N N' -> (atom_head N = true) × (atom_head N' = true).
Proof using Type. induction 1; cbn; try (split; reflexivity). exact IHX. Qed.

(** The same head, with related components. *)
Inductive head_rel : term -> term -> Type :=
| hr_sort s s' : normal_sort_eqb Σ s s' = true -> head_rel (tSort s) (tSort s')
| hr_prod na na' A A' B B' :
    na.(binder_relevance) = na'.(binder_relevance) ->
    clos_rel Σ Δ Δ' A A' -> clos_rel Σ (Δ ,, vass na A) (Δ' ,, vass na' A') B B' ->
    head_rel (tProd na A B) (tProd na' A' B')
| hr_ne N N' : neutral_rel N N' -> head_rel N N'
(* Instances of rigid sources with equal normal forms; the right instance is
   weak-head normal. *)
| hr_inst Ξ Ξ' v v' σ σ' :
    rigid_src Ξ v -> rigid_src Ξ' v' -> nf_related Σ Ξ Ξ' v v' -> #|Ξ| = #|Ξ'| ->
    Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
    whnf Σ Δ' v'.[σ'] -> head_rel v.[σ] v'.[σ'].

(** An instance of a rigid source is not a sort, not a product, and its head
    is not a variable. *)
Lemma atom_head_inst_false {v} σ : atom_head v = false -> atom_head v.[σ] = false.
Proof using Type.
  induction v; cbn; try reflexivity; try discriminate. exact IHv1.
Qed.

Lemma rigid_src_inst {Ξ v} σ : rigid_src Ξ v ->
  (atom_head v.[σ] = false) × (forall s, v.[σ] <> tSort s) × (forall na A B, v.[σ] <> tProd na A B).
Proof using Type.
  intros [hd|hne ev].
  - destruct hd; rw inst_mkApps; cbn; (split; [now rw atom_head_mkApps|split; intros; intro e; solve_discr]).
  - split; [exact (atom_head_inst_false σ ev)|].
    split; intros; intro e; destruct v; try discriminate ev; try discriminate e.
    + exact (deep_whne_not_sort _ _ _ hne).
    + exact (deep_whne_not_product _ _ _ _ _ hne).
Qed.

(** Inversions of a presentation by the shape of the left term. *)
Lemma head_rel_sort_inv {s W'} :
  head_rel (tSort s) W' -> ∑ s', (W' = tSort s') × (normal_sort_eqb Σ s s' = true).
Proof using Type.
  intro hh. remember (tSort s) as W eqn:eW. destruct hh as [sa sb es| |N N' hN|Ξ Ξ' v v' σ σ' hv];
    try discriminate eW.
  - noconf eW. now exists sb.
  - subst. inversion hN.
  - exfalso. exact ((rigid_src_inst σ hv).2.1 _ eW).
Qed.

Lemma head_rel_prod_inv {na A B W'} :
  head_rel (tProd na A B) W' ->
  ∑ na' A' B', (W' = tProd na' A' B') × (na.(binder_relevance) = na'.(binder_relevance)) ×
    clos_rel Σ Δ Δ' A A' × clos_rel Σ (Δ ,, vass na A) (Δ' ,, vass na' A') B B'.
Proof using Type.
  intro hh. remember (tProd na A B) as W eqn:eW.
  destruct hh as [|na0 na' A0 A' B0 B' er hcA hcB|N N' hN|Ξ Ξ' v v' σ σ' hv]; try discriminate eW.
  - noconf eW. exists na', A', B'. exact (eq_refl, (er, (hcA, hcB))).
  - subst. inversion hN.
  - exfalso. exact ((rigid_src_inst σ hv).2.2 _ _ _ eW).
Qed.

Lemma head_rel_right_prod {W na D C} :
  head_rel W (tProd na D C) -> ∑ na0 A0 B0, W = tProd na0 A0 B0.
Proof using Type.
  intro hh. remember (tProd na D C) as W' eqn:eW.
  destruct hh as [| |N N' hN|Ξ Ξ' v v' σ σ' hv hv']; try discriminate eW.
  - now eexists _, _, _.
  - subst. inversion hN.
  - exfalso. exact ((rigid_src_inst σ' hv').2.2 _ _ _ eW).
Qed.

Lemma head_rel_atom_inv {W W'} : head_rel W W' -> atom_head W = true -> neutral_rel W W'.
Proof using Type.
  intros hh ei. destruct hh as [| |N N' hN|Ξ Ξ' v v' σ σ' hv]; try discriminate ei; [exact hN|].
  rw (rigid_src_inst σ hv).1 in ei. discriminate ei.
Qed.

Lemma neutral_rel_mkApps {N N' l l'} :
  neutral_rel N N' -> (forall c u, N <> tConst c u) -> All2 (clos_rel Σ Δ Δ') l l' ->
  neutral_rel (mkApps N l) (mkApps N' l').
Proof using Type.
  intros hN hc hl. revert N N' hN hc.
  induction hl as [|a a' l l' ha hl IH]; intros N N' hN hc; [exact hN|].
  cbn. apply IH; [now apply nr_app|intros; discriminate].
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

Definition present_stmt (T T' : term) : Type :=
  whnf Σ Δ T -> ∑ W', whred Σ Δ' T' W' × head_rel T W'.

(** A term at a sort is not applied. *)
Lemma sort_typed_not_applied {Γ t a l srt T} :
  typing Σ Γ t (tSort srt) -> typing Σ Γ (mkApps t (a :: l)) T -> False.
Proof using wfΣ norm hInj gaps htel.
  intros ht hT. cbn in hT. destruct (typing_mkApps_head hT) as [A1 hA1].
  destruct (PCUICValueShape.inversion_App hA1) as (na0 & D0 & C0 & hf & _).
  destruct (product_type_unique hInj gaps htel hf ht whred_refl) as (na' & D' & C' & r & _).
  pose proof (whred_tSort r) as e. discriminate e.
Qed.

(** Only an inductive type is data and a type. *)
Lemma deep_type_data {Ξ v n srt} :
  data_src v -> deep_type Σ Ξ v n srt ->
  ∑ i u args ns, (v = mkApps (tInd i u) args) × (n = nfInd i (normal_instance u) ns).
Proof using wfΣ.
  intros hd h.
  assert (hw : whnf Σ Ξ v) by (destruct hd; [apply dn_whnf_ind|apply dn_whnf_construct|apply dn_whnf_cofix]).
  unfold deep_type in h. destruct hd; inversion h; subst.
  all: match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  all: match goal with r : normal_derivation _ (nj_red _ _ ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) hw) as ee; subst t end.
  all: match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  all: try solve [exfalso;
    match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee;
      rw head_mkApps in ee; discriminate ee end].
  all: try solve [exfalso; match goal with e : mkApps _ _ = mkApps _ _ |- _ =>
    apply (f_equal head) in e; rw !head_mkApps in e; discriminate e end].
  match goal with e : mkApps (tInd _ _) _ = mkApps (tInd _ _) _ |- _ =>
    pose proof e as e0; apply (f_equal head) in e0; rw !head_mkApps in e0; cbn in e0;
    injection e0 as -> -> end.
  eexists _, _, _, _. split; reflexivity.
Qed.

(** The presentation of an inductive type: the right source reduces to the
    same inductive, applied, with an equal normal form. *)
Lemma present_data_type {Ξ Ξ' v g' σ σ' l l' n n' srt srt'} :
  data_src v -> deep_type Σ Ξ v n srt -> deep_type Σ Ξ' g' n' srt' ->
  normal_form_eqb Σ n n' = true -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  All2 (clos_rel Σ Δ Δ') l l' ->
  sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') (mkApps v.[σ] l) (mkApps g'.[σ'] l') ->
  present_stmt (mkApps v.[σ] l) (mkApps g'.[σ'] l').
Proof using wfΣ norm hInj gaps htel hHead hirr w w'.
  intros hd h h' e el hs hs' hr hl hyp _.
  destruct hl as [|a a' l l' ha hl].
  2:{ exfalso. destruct (rigid_typing hyp.1) as [AT hT].
      exact (sort_typed_not_applied (type_inst w hs (deep_type_typing _ _ _ _ _ h)) hT). }
  destruct (deep_type_data hd h) as (i & u & args & ns & -> & ->).
  destruct (type_whnf_red h') as (v' & r' & hv').
  pose proof (deep_type_reduct gaps (whred_typing gaps hHead (deep_type_typing _ _ _ _ _ h') r') r' h')
    as h1'.
  destruct n'; try discriminate e.
  assert (ev : ∑ u' args', v' = mkApps (tInd name u') args').
  { pose proof h1' as h2. unfold deep_type in h2. inversion h2; subst.
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    match goal with r : normal_derivation _ (nj_red _ v' ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
      pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) hv') as ee; subst t end.
    match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ =>
      exact (type_whnf_nfInd_inv H) end. }
  destruct ev as (u' & args' & ->). cbn.
  exists (mkApps (tInd name u') args').[σ']. split; [exact (whred_inst w' hs' (hirr _ _ _ w' hs') r')|].
  apply (hr_inst Ξ Ξ'); [apply rs_data; constructor|apply rs_data; constructor| |exact el|exact hs|exact hs'|exact hr|].
  - exact (nfr_type Σ _ _ _ _ _ _ _ _ h h1' e).
  - rw inst_mkApps. cbn. apply dn_whnf_ind.
Qed.

(** The shape of the normal form of data. *)
Definition data_nf (n : normal_form) : bool :=
  match n with nfInd _ _ _ | nfConstruct _ _ _ _ | nfCoFix _ _ _ => true | _ => false end.

(** A relevant data source, at a type that does not reduce to a product:
    its normal form is one of data, and its type reduces to a sort or to an
    inductive type. *)
Lemma data_term_inv {Ξ v n G nG srt} :
  data_src v -> Sort.is_prop srt = false -> deep_normal Σ Ξ v n G nG srt ->
  (forall na D C, whred Σ Ξ G (tProd na D C) -> False) ->
  (data_nf n = true) ×
  ((∑ S, whred Σ Ξ G (tSort S)) + (∑ i u args, whred Σ Ξ G (mkApps (tInd i u) args))).
Proof using wfΣ.
  intros hd p h hnp.
  assert (hw : whnf Σ Ξ v) by (destruct hd; [apply dn_whnf_ind|apply dn_whnf_construct|apply dn_whnf_cofix]).
  assert (hhd : PCUICWeakHead.whnf_former (head v) = true) by (destruct hd; now rw head_mkApps).
  unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ v ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) hw) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  - exfalso. inversion hd; solve_discr.
  - exfalso. inversion hd; solve_discr.
  - exfalso. eapply hnp. eassumption.
  - split; [reflexivity|]. left. eexists. eassumption.
  - split; [reflexivity|]. right. eexists _, _, _. eassumption.
  - split; [reflexivity|]. right. eexists _, _, _. eassumption.
  - split; [reflexivity|]. right. eexists _, _, _. eassumption.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ v _ _ _) |- _ =>
      pose proof (deep_whne_not_whnf_former (normal_derivation_neutral_whne H)) as ee end.
    congruence.
Qed.

(** A weak-head normal relevant term whose normal form is one of data is
    data, or a term at a record type (normalized by record eta). *)
Lemma data_nf_right {Ξ v n G nG srt} :
  Sort.is_prop srt = false -> deep_normal Σ Ξ v n G nG srt -> whnf Σ Ξ v -> data_nf n = true ->
  data_src v +
  (∑ p mdecl idecl cdecl pdecl u args, declared_projection Σ p mdecl idecl cdecl pdecl ×
    whred Σ Ξ G (mkApps (tInd p.(proj_ind) u) args)).
Proof using wfΣ.
  intros p h hw hn. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ v ?t), vt : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r vt (whred_refl (Σ := Σ)) hw) as ee; subst t end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try discriminate hn.
  - left. constructor.
  - left. constructor.
  - right. eexists _, _, _, _, _, _, _. split; eassumption.
  - left. constructor.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_nf_shape H _ _ _ _ _ eq_refl) as ee end.
    destruct n; discriminate.
Qed.

Lemma data_nf_eqb {n n'} : normal_form_eqb Σ n n' = true -> data_nf n = true -> data_nf n' = true.
Proof using Type. destruct n; try discriminate; destruct n'; try discriminate; reflexivity. Qed.

(** A term at a type whose weak-head normal form is not a product is not
    applied. *)
Lemma nonprod_typed_not_applied {Γ t A A0 a l T} :
  typing Σ Γ t A -> whred Σ Γ A A0 -> whnf Σ Γ A0 -> (forall na D C, A0 <> tProd na D C) ->
  typing Σ Γ (mkApps t (a :: l)) T -> False.
Proof using wfΣ norm hInj gaps htel.
  intros ht r hw hnp hT. cbn in hT. destruct (typing_mkApps_head hT) as [A1 hA1].
  destruct (PCUICValueShape.inversion_App hA1) as (na0 & D0 & C0 & hf & _).
  destruct (product_type_unique hInj gaps htel hf ht whred_refl) as (na' & D' & C' & r' & _).
  exact (hnp _ _ _ (deep_whnf_unique_det r hw r' (dn_whnf_prod Σ Γ na' D' C'))).
Qed.

(** The presentation of relevant data: the right source reduces to data with
    an equal normal form. A right source normalized by record eta would put
    the left term at a record type. *)
Lemma present_data_term {Ξ Ξ' v g' σ σ' l l' n n' G G' nG nG' srt srt'} :
  data_src v -> Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ v n G nG srt -> deep_normal Σ Ξ' g' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  (forall na D C, whred Σ Ξ G (tProd na D C) -> False) ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  All2 (clos_rel Σ Δ Δ') l l' ->
  sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') (mkApps v.[σ] l) (mkApps g'.[σ'] l') ->
  present_stmt (mkApps v.[σ] l) (mkApps g'.[σ'] l').
Proof using wfΣ norm hInj gaps htel hHead hirr w w'.
  intros hd p p' h h' e eG hnp el hs hs' hr hl hyp _.
  destruct (data_term_inv hd p h hnp) as [hdn hG].
  pose proof (hti := type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2).
  destruct hl as [|a a' l l' ha hl].
  2:{ exfalso. destruct (rigid_typing hyp.1) as [AT hT].
      destruct hG as [[S rG]|(i & u & args & rG)];
        pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi.
      - cbn in rGi. refine (nonprod_typed_not_applied hti rGi (dn_whnf_sort Σ Δ S) _ hT).
        intros; discriminate.
      - rw inst_mkApps in rGi. cbn in rGi.
        refine (nonprod_typed_not_applied hti rGi (dn_whnf_ind Σ Δ _ _ _) _ hT).
        intros na D C e0. solve_discr. }
  destruct (term_whnf_red p' h') as (v' & r' & hv').
  pose proof (deep_normal_reduct gaps (whred_typing gaps hHead (deep_normal_typing _ _ _ _ _ _ h').2 r')
    r' h') as h1'.
  destruct (data_nf_right p' h1' hv' (data_nf_eqb e hdn))
    as [hd'|(pr & mdecl & idecl & cdecl & pdecl & u' & args' & hdp & rG')].
  - cbn. exists v'.[σ']. split; [exact (whred_inst w' hs' (hirr _ _ _ w' hs') r')|].
    apply (hr_inst Ξ Ξ'); [now apply rs_data|now apply rs_data| |exact el|exact hs|exact hs'|exact hr|].
    + exact (nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p p' h h1' e eG).
    + destruct hd'; rw inst_mkApps; cbn;
        [apply dn_whnf_ind|apply dn_whnf_construct|apply dn_whnf_cofix].
  - (* the right type is a record type: so is the left one *)
    exfalso.
    pose proof (bd' := deep_normal_boundary _ _ _ _ _ _ _ h').
    pose proof (deep_type_reduct gaps (whred_typing gaps hHead (deep_type_typing _ _ _ _ _ bd') rG')
      rG' bd') as bd1'.
    destruct (deep_type_ind_inv bd1') as [ns' ->].
    pose proof (bd := deep_normal_boundary _ _ _ _ _ _ _ h).
    destruct hG as [[S rG]|(i & u & args & rG)];
      pose proof (deep_type_reduct gaps (whred_typing gaps hHead (deep_type_typing _ _ _ _ _ bd) rG)
        rG bd) as bd1.
    + destruct (deep_type_sort_inv bd1) as [-> _]. discriminate eG.
    + destruct (deep_type_ind_inv bd1) as [ns ->]. cbn [normal_form_eqb] in eG.
      move/andP: eG => [/andP [ei _] _]. apply eqb_eq in ei. subst i.
      pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. rw inst_mkApps in rGi. cbn in rGi.
      destruct (record_has_projs hdp) as [hi hne]. apply hne.
      exact (rigid_not_record hInj gaps htel hyp.1 hti rGi hi).
Qed.

(** The presentation of an instance of a stuck source whose head is not a
    variable. The statement is true and not yet proved (milestone D): a
    source stuck on a variable follows the presentation of its entry. *)

Definition PresentStuckObligation : Type :=
  forall Ξ Ξ' v g' σ σ' l l', whne Σ Ξ v -> atom_head v = false ->
  nf_related Σ Ξ Ξ' v g' -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, spine_prop (Σ := Σ)
    (fun T T' => sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') T T' -> present_stmt T T') Δ Δ' (σ y) (σ' y)) ->
  All2 (clos_rel Σ Δ Δ') l l' ->
  sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') (mkApps v.[σ] l) (mkApps g'.[σ'] l') ->
  present_stmt (mkApps v.[σ] l) (mkApps g'.[σ'] l').

(** A bare constant source applied to a spine that does not come from the
    source: the application node that would relate the domain and codomain of
    its type is not there. Relating the two instances of the declared type
    directly compares its universe instances; true, and not yet proved. *)
Definition PresentBareConstObligation : Type :=
  forall c u u' decl a a', declared_constant Σ c decl -> decl.(cst_body) = None ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  clos_rel Σ Δ Δ' a a' ->
  (∑ T, typing Σ Δ (tApp (tConst c u) a) T) -> (∑ T', typing Σ Δ' (tApp (tConst c u') a') T') ->
  prod_rel (Σ := Σ) Δ Δ' (decl.(cst_type)@[u]) (decl.(cst_type)@[u']).

Context (hpstuck : PresentStuckObligation) (hpconst : PresentBareConstObligation).

(** The conclusion of the presentation. *)
Definition present_concl (T T' : term) : Type := present_stmt T T'.

Theorem present {F F'} : clos_rel Σ Δ Δ' F F' ->
  spine_prop (Σ := Σ)
    (fun T T' => sim_hyp (Σ := Σ) (Δ := Δ) (Δ' := Δ') T T' -> present_concl T T') Δ Δ' F F'.
Proof using wfΣ norm hInj gaps htel hHead hirr w w' hpstuck hpconst.
  apply (analysis hInj gaps htel hHead hirr w w' present_concl).
  - intros T T' T1' r q hw. destruct (q hw) as (W' & r1 & hh).
    exists W'. exact (whred_trans r r1, hh).
  - intros T T1 T' st _ hw. exfalso. exact (deep_whnf_nostep_det hw st).
  - (* canonical sources *)
    intros Ξ Ξ' v g' σ σ' l l' hcan hn el hs hs' hr hl hyp hw.
    destruct hcan as [s|na A B|na A b ->].
    + (* a sort *)
      assert (l = []) as ->.
      { eapply (whnf_former_spine (v := tSort s)); [exact hw|reflexivity|reflexivity|..];
          intros; discriminate. }
      depelim hl.
      destruct (related_sort hInj gaps htel hn) as (s' & r & es).
      exists (tSort s'). split; [exact (whred_inst w' hs' (hirr _ _ _ w' hs') r)|].
      now apply hr_sort.
    + (* a product *)
      assert (l = []) as ->.
      { eapply (whnf_former_spine (v := (tProd na A B).[σ])); [exact hw|reflexivity|reflexivity|..];
          intros; discriminate. }
      depelim hl.
      destruct (related_prod hInj gaps htel hn) as (na' & A' & B' & r & er & hnA & hnB).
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
      destruct hn as [G G' n n' nG nG' srt srt' p p' h h' e eG|n n' srt srt' h h' e].
      * destruct (lambda_term_prod hInj gaps htel p h) as (na1 & D & C & rG).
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
  - (* relevant data *)
    intros Ξ Ξ' v g' σ σ' l l' n n' G G' nG nG' srt srt' hd p p' h h' e eG hnp el hs hs' hr hl hyp.
    exact (present_data_term hd p p' h h' e eG hnp el hs hs' hr hl hyp).
  - (* an inductive type *)
    intros Ξ Ξ' v g' σ σ' l l' n n' srt srt' hd h h' e el hs hs' hr hl hyp.
    exact (present_data_type hd h h' e el hs hs' hr hl hyp).
  - (* a variable of the context heads a neutral spine *)
    intros i l l' hl _ _. exists (mkApps (tRel i) l'). split; [apply whred_refl|].
    apply hr_ne. apply (neutral_rel_mkApps (nr_rel i)); [intros; discriminate|exact hl].
  - (* a constant without a body heads a neutral spine *)
    intros c u u' decl l l' hd hb eu info hl hyp _.
    exists (mkApps (tConst c u') l'). split; [apply whred_refl|]. apply hr_ne.
    destruct hl as [|a a' l l' ha hl]; [exact (nr_const c u u' decl hd hb eu)|].
    assert (pr : prod_rel (Σ := Σ) Δ Δ' (decl.(cst_type)@[u]) (decl.(cst_type)@[u'])).
    { destruct info as [pr|_]; [exact pr|].
      destruct hyp as [hrig [AT' hT']]. destruct (rigid_typing hrig) as [AT hT]. cbn in hT, hT'.
      exact (hpconst c u u' decl a a' hd hb eu ha (typing_mkApps_head hT) (typing_mkApps_head hT')). }
    cbn. apply (neutral_rel_mkApps (nr_capp c u u' decl a a' hd hb eu pr ha));
      [intros; discriminate|exact hl].
  - exact hpstuck.
Qed.

End Presentation.
