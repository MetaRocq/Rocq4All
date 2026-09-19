(* Distributed under the terms of the MIT license. *)
(** Simulation for an instance of a term source.

   A weak-head neutral source at a product type absorbs the arguments of the
   spine one by one ([PCUICNormalEta.v]) until its type is not a product;
   there its normal form is a neutral one, the right source reduces to a
   neutral with the same head variable, and [sim_neutral] applies. The
   variable at the head of the source is never an absorbed one, so only the
   entries of the original substitution have to simulate. *)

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
  PCUICNormalSource PCUICNormalEta PCUICNormalSim PCUICNormalSimTyping.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

(** The variable at the head of an applied variable. *)
Fixpoint head_var (t : term) : option nat :=
  match t with
  | tRel i => Some i
  | tApp f _ => head_var f
  | _ => None
  end.

Lemma head_var_mkApps h l : head_var (mkApps h l) = head_var h.
Proof. revert h. induction l as [|a l IH]; intro h; [reflexivity|]. cbn. now rw IH. Qed.

Lemma head_var_not_fix {t y} : head_var t = Some y -> isFixApp t = false.
Proof.
  unfold isFixApp. induction t; cbn; try discriminate; [reflexivity|].
  intro e. rw head_tapp. exact (IHt1 e).
Qed.

Lemma head_var_lift {t y} : head_var t = Some y -> head_var (lift0 1 t) = Some (S y).
Proof.
  induction t; cbn; try discriminate.
  - intro e. noconf e. reflexivity.
  - exact IHt1.
Qed.

(** A term whose head is an atom: a variable or a constant. *)
Fixpoint atom_head (t : term) : bool :=
  match t with
  | tRel _ | tConst _ _ => true
  | tApp f _ => atom_head f
  | _ => false
  end.

Lemma atom_head_mkApps h l : atom_head (mkApps h l) = atom_head h.
Proof. revert h. induction l as [|a l IH]; intro h; [reflexivity|]. cbn. now rw IH. Qed.

Lemma head_var_atom {t y} : head_var t = Some y -> atom_head t = true.
Proof. induction t; cbn; try discriminate; auto. Qed.

Lemma atom_false_head_var {t} : atom_head t = false -> head_var t = None.
Proof. induction t; cbn; try discriminate; auto. Qed.

Lemma atom_head_not_fix {t} : atom_head t = true -> isFixApp t = false.
Proof.
  unfold isFixApp. induction t; cbn; try discriminate; try reflexivity.
  intro e. rw head_tapp. exact (IHt1 e).
Qed.

Lemma atom_head_lift {t} : atom_head (lift0 1 t) = atom_head t.
Proof. induction t; cbn; try reflexivity. exact IHt1. Qed.

Lemma head_var_lift_inv {t y'} :
  head_var (lift0 1 t) = Some y' -> ∑ y, (y' = S y) × (head_var t = Some y).
Proof.
  induction t; cbn; try discriminate.
  - intro e. noconf e. eexists. split; reflexivity.
  - exact IHt1.
Qed.

Section Shapes.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The head variable of a neutral is the one of its normal form. *)
Lemma neutral_head_var {j} (h : normal_derivation Σ j) :
  forall Γ t n A s y, j = nj_neutral Γ t n A s -> head_var t = Some y ->
  nf_head_var n = Some y.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: try match goal with e : head_var _ = Some _ |- _ =>
    first [discriminate e|rw head_var_mkApps in e; discriminate e] end.
  all: cbn in *; eauto.
Qed.

(** The converse, and the same for atoms. *)
Lemma neutral_nf_head_var {j} (h : normal_derivation Σ j) :
  forall Γ t n A s y, j = nj_neutral Γ t n A s -> nf_head_var n = Some y ->
  head_var t = Some y.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: try match goal with e : nf_head_var _ = Some _ |- _ => solve [discriminate e] end.
  all: cbn in *; eauto.
Qed.

Lemma neutral_atom {j} (h : normal_derivation Σ j) :
  forall Γ t n A s, j = nj_neutral Γ t n A s -> atom_head t = true -> nf_atom n = true.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end.
  all: try match goal with e : atom_head _ = true |- _ =>
    first [discriminate e|rw atom_head_mkApps in e; discriminate e] end.
  all: cbn in *; eauto.
Qed.

Lemma nf_atom_eqb {n n'} : normal_form_eqb Σ n n' = true -> nf_atom n = true -> nf_atom n' = true.
Proof using Type.
  revert n'. induction n; intros n' e ea; try discriminate ea;
    destruct n'; try discriminate e; cbn in *; try reflexivity.
  move/andP: e => [/andP [/andP [ef _] _] _]. eauto.
Qed.

Lemma nf_head_var_eqb {n n' y} :
  normal_form_eqb Σ n n' = true -> nf_head_var n = Some y -> nf_head_var n' = Some y.
Proof using Type.
  revert n' y. induction n; intros n' y e ey; try discriminate ey;
    destruct n'; try discriminate e; cbn in *.
  - apply eqb_eq in e. now subst.
  - move/andP: e => [/andP [/andP [ef _] _] _]. eauto.
Qed.

(** A weak-head normal form whose normal form is an applied variable was
    normalized as a neutral. *)
Lemma normal_whnf_neutral {Γ t n A nA s} :
  normal_derivation Σ (nj_normal_whnf Γ t n A nA s) -> nf_atom n = true ->
  ∑ A' s', normal_derivation Σ (nj_neutral Γ t n A' s').
Proof using Type.
  intros h ey. inversion h; subst; try discriminate ey. now eexists _, _.
Qed.

End Shapes.

Section SimTerm.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hHead : HeadSound Σ).

(** Instances of accepted irrelevant-match steps: discharged with the
    irrelevant guards (milestone C). *)
Context (hirr : forall Ξ Δ σ, wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Ξ -> irrel_step_inst (Σ := Σ) Ξ Δ σ).

Context {Δ Δ' : context} (w : wf_local Σ Δ) (w' : wf_local Σ Δ').

(** What the simulation knows of the two terms: the left one is relevant, at
    a type that is not a product, and the right one is typed. *)
Definition sim_hyp (T T' : term) : Type := rigid_at (Σ := Σ) Δ T × (∑ A', typing Σ Δ' T' A').

Lemma whred_typing {Γ t u A} : typing Σ Γ t A -> whred Σ Γ t u -> typing Σ Γ u A.
Proof using wfΣ gaps hHead.
  intros ht r. unfold whred in r. remember (nj_red Γ t u) as j eqn:ej.
  revert t u ej ht. induction r; intros ? ? ej ht; noconf ej; [exact ht|].
  match goal with st : normal_derivation _ (nj_step _ _ _),
    IH : forall t u, nj_red _ _ _ = nj_red _ t u -> _ |- _ =>
    exact (IH _ _ eq_refl (whred1_typing gaps hHead ht st)) end.
Qed.

(** A record type has projections. *)
Lemma record_has_projs {p mdecl idecl cdecl pdecl} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  declared_inductive Σ p.(proj_ind) mdecl idecl × (idecl.(ind_projs) = [] -> False).
Proof using Type.
  intros [[hi _] [hp _]]. split; [exact hi|]. intro e. rw e in hp.
  destruct (proj_arg p); discriminate hp.
Qed.

(** A weak-head neutral source with a variable at its head is at a product
    type, or at a record type, or its normal form is the one of a neutral. *)
Lemma whne_term_cases {Ξ s n G nG srt} :
  whne Σ Ξ s -> atom_head s = true -> Sort.is_prop srt = false ->
  deep_normal Σ Ξ s n G nG srt ->
  (∑ na D C, whred Σ Ξ G (tProd na D C)) +
  (∑ p mdecl idecl cdecl pdecl u args, declared_projection Σ p mdecl idecl cdecl pdecl ×
    whred Σ Ξ G (mkApps (tInd p.(proj_ind) u) args)) +
  (∑ A s0, normal_derivation Σ (nj_neutral Ξ s n A s0)).
Proof using wfΣ.
  intros hne ey p h. unfold deep_normal in h.
  inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ s ?t), v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_ne Σ _ _ hne)) as e; subst t end.
  match goal with H : normal_derivation _ (nj_red_type _ G _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; first [discriminate ey|rw atom_head_mkApps in ey; discriminate ey]].
  - left; left. eexists _, _, _. eassumption.
  - left; right. eexists _, _, _, _, _, _, _. split; eassumption.
  - right. eexists _, _. eassumption.
Qed.

(** A relevant source whose normal form is an applied variable reduces to a
    neutral with that normal form. *)
Lemma term_neutral_red {Ξ s n G nG srt} :
  Sort.is_prop srt = false -> deep_normal Σ Ξ s n G nG srt -> nf_atom n = true ->
  ∑ v A s0, whred Σ Ξ s v × normal_derivation Σ (nj_neutral Ξ v n A s0).
Proof using Type.
  intros p h ey. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ =>
    destruct (normal_whnf_neutral H ey) as (A0 & s0 & hn) end.
  eexists _, _, _. split; eassumption.
Qed.

(** What absorbing an argument provides: the related eta-bodies, which are
    relevant since the term that steps is, and the two extended
    substitutions, typed. *)
Lemma absorb_data {Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt' na D C a a' l l'} :
  Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ s n G nG srt -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  whred Σ Ξ G (tProd na D C) ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' ->
  sim_hyp (mkApps s.[σ] (a :: l)) (mkApps s'.[σ'] (a' :: l')) ->
  ∑ na' D' C' nb nb' nC nC' s2 s2',
    (Sort.is_prop s2 = false) × (Sort.is_prop s2' = false) ×
    deep_normal Σ (Ξ ,, vass na D) (tApp (lift0 1 s) (tRel 0)) nb C nC s2 ×
    deep_normal Σ (Ξ' ,, vass na' D') (tApp (lift0 1 s') (tRel 0)) nb' C' nC' s2' ×
    (normal_form_eqb Σ nb nb' = true) × (normal_form_eqb Σ nC nC' = true) ×
    (Σ ;;; Δ ⊢ (a ⋅ σ) : (Ξ ,, vass na D)) × (Σ ;;; Δ' ⊢ (a' ⋅ σ') : (Ξ' ,, vass na' D')).
Proof using wfΣ norm hInj gaps htel hirr w w'.
  intros p p' h h' e eG rG hs hs' hyp.
  destruct (nf_related_eta gaps p p' h h' e eG rG)
    as [na' D' C' nD nD' s1 s1' rG' hD hD' eD body].
  destruct hyp as [hrig [AT' hT']]. destruct (rigid_typing hrig) as [AT hT].
  cbn in hT, hT'.
  destruct (typing_mkApps_head hT) as [A1 hA1].
  destruct (typing_mkApps_head hT') as [A1' hA1'].
  pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi.
  pose proof (whred_inst w' hs' (hirr _ _ _ w' hs') rG') as rGi'. cbn in rGi, rGi'.
  pose proof (app_arg_typing hInj gaps htel hA1
    (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) rGi) as ha.
  pose proof (app_arg_typing hInj gaps htel hA1'
    (type_inst w' hs' (deep_normal_typing _ _ _ _ _ _ h').2) rGi') as ha'.
  pose proof (hs1 := well_subst_cons (na := na) hs ha).
  pose proof (hs1' := well_subst_cons (na := na') hs' ha').
  destruct body as [(nb & nb' & nC & nC' & s2 & s2' & p2 & p2' & hb & hb' & eb & eC)
                   |(nC & nC' & hb & hb' & eC)].
  - exists na', D', C', nb, nb', nC, nC', s2, s2'.
    exact (p2, (p2', (hb, (hb', (eb, (eC, (hs1, hs1'))))))).
  - (* The codomain is a proposition: the term would be a proof. *)
    exfalso. change (mkApps s.[σ] (a :: l)) with (mkApps (tApp s.[σ] a) l) in hrig.
    rw (absorb_inst s σ a) in hrig, hT.
    destruct (deep_normal_typing _ _ _ _ _ _ hb) as [hCt hbt].
    assert (pf : proof_at Σ Δ (tApp (lift0 1 s) (tRel 0)).[a ⋅ σ])
      by (exists C.[a ⋅ σ]; split; [exact (type_inst w hs1 hbt)|exact (type_inst w hs1 hCt)]).
    exact (rigid_not_proof hInj gaps htel hrig (proof_mkApps hInj gaps htel pf hT)).
Qed.

(** A relevant abstraction is normalized at a product type. *)
Lemma lambda_term_prod {Ξ na A b n G nG srt} :
  Sort.is_prop srt = false -> deep_normal Σ Ξ (tLambda na A b) n G nG srt ->
  ∑ na1 D C, whred Σ Ξ G (tProd na1 D C).
Proof using wfΣ norm hInj gaps htel.
  intros p h. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ (tLambda na A b) ?t),
    v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_lambda Σ _ na A b)) as ee;
    subst t end.
  match goal with H : normal_derivation _ (nj_red_type _ G _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; solve_discr].
  - eexists _, _, _; eassumption.
  - exfalso; eapply (lambda_not_in_inductive hInj gaps htel); eassumption.
  - exfalso.
    match goal with H : normal_derivation _ (nj_neutral _ (tLambda _ _ _) _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_whne H) as hw0; cbn in hw0; inversion hw0 end.
    all: solve_discr.
Qed.

Lemma clos_rel_mkApps {F F' l l'} :
  clos_rel Σ Δ Δ' F F' -> All2 (clos_rel Σ Δ Δ') l l' ->
  clos_rel Σ Δ Δ' (mkApps F l) (mkApps F' l').
Proof using Type.
  intros hF hl. revert F F' hF. induction hl as [|a a' l l' ha hl IH]; intros F F' hF; [exact hF|].
  cbn. apply IH. now apply cr_app.
Qed.

Lemma beta_inst (σ : nat -> term) b a : (b.[up 1 σ]) {0 := a} = b.[a ⋅ σ].
Proof using Type.
  unfold subst1. rw subst0_inst inst_assoc. apply inst_ext.
  rw (up_Up σ) subst_consn_tip. now rw Up_comp.
Qed.

(** A type whose normal form is an applied variable reduces to a neutral
    with that normal form. *)
Lemma type_neutral_red {Ξ s n srt} :
  deep_type Σ Ξ s n srt -> nf_atom n = true ->
  ∑ v A s0, whred Σ Ξ s v × normal_derivation Σ (nj_neutral Ξ v n A s0).
Proof using Type.
  intros h ey. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ =>
    inversion H; subst; try discriminate ey end.
  eexists _, _, _. split; eassumption.
Qed.

(** A step of an applied variable is the unfolding of a local definition. *)
Lemma whred1_mkApps_rel_inv {Γ i l T} :
  whred1 Σ Γ (mkApps (tRel i) l) T ->
  ∑ b, option_map decl_body (nth_error Γ i) = Some (Some b).
Proof using Type.
  revert T. induction l as [|a l IH] using rev_ind; intros T h.
  - cbn in h. unfold whred1 in h. inversion h; subst; try solve [solve_discr].
    now eexists.
  - rw mkApps_app in h. cbn in h.
    destruct (deep_whred1_tApp_inv h) as [[(na & A & b & e)|(mfix & idx & args & narg & fn & e & _)]|[f' h']].
    + solve_discr.
    + apply (f_equal head) in e. rw !head_mkApps in e. discriminate e.
    + exact (IH _ h').
Qed.

Lemma term_whnf_red {Ξ g n G nG srt} :
  Sort.is_prop srt = false -> deep_normal Σ Ξ g n G nG srt -> ∑ v, whred Σ Ξ g v × whnf Σ Ξ v.
Proof using Type.
  intros p h. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  eexists. split; eassumption.
Qed.

Lemma type_whnf_red {Ξ g n srt} : deep_type Σ Ξ g n srt -> ∑ v, whred Σ Ξ g v × whnf Σ Ξ v.
Proof using Type.
  intro h. unfold deep_type in h. inversion h; subst.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  eexists. split; eassumption.
Qed.

(** Data: an inductive type, a constructor or a cofixpoint, applied. *)
Variant data_src : term -> Type :=
| ds_ind i u args : data_src (mkApps (tInd i u) args)
| ds_construct i k u args : data_src (mkApps (tConstruct i k u) args)
| ds_cofix mfix idx args : data_src (mkApps (tCoFix mfix idx) args).

(** The eta-body of data is data. *)
Lemma data_src_eta {s} : data_src s -> data_src (tApp (lift0 1 s) (tRel 0)).
Proof using Type.
  intros []; rw lift_mkApps; cbn;
    match goal with |- data_src (tApp (mkApps ?h ?l) ?a) =>
      change (tApp (mkApps h l) a) with (mkApps (mkApps h l) [a]); rw -mkApps_app end;
    constructor.
Qed.

Lemma is_prod_dec (G0 : term) :
  (∑ na D C, G0 = tProd na D C) + (forall na D C, G0 <> tProd na D C).
Proof using Type.
  destruct G0; try (right; intros; discriminate). left. now eexists _, _, _.
Qed.

(** The type of a relevant term has a weak-head normal form. *)
Lemma term_type_whnf {Ξ g n G nG srt} :
  Sort.is_prop srt = false -> deep_normal Σ Ξ g n G nG srt -> ∑ G0, whred Σ Ξ G G0 × whnf Σ Ξ G0.
Proof using Type.
  intros p h. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  eexists. split; eassumption.
Qed.

(** The source of a canonical leaf: a weak-head normal form that is not a
    neutral, an abstraction being unapplied. *)
Variant canon (l : list term) : term -> Type :=
| can_sort s : canon l (tSort s)
| can_prod na A B : canon l (tProd na A B)
| can_lam na A b : l = [] -> canon l (tLambda na A b).

(** * Analysis of a closure at a rigid type

    The induction on the closure of the head, with the lookup of head
    variables, the absorption of arguments at product types and the reduction
    of sources, for an abstract conclusion [Q] about the two terms. The
    leaves are hypotheses: the left term steps to a related one, the right
    term may be reduced, the head is a variable of the context, or the head
    is an instance of a canonical source. The one-step simulation and the
    presentation of weak-head normal forms are instances. *)
Section Analysis.
Variable Q : term -> term -> Type.
Let P (T T' : term) : Type := sim_hyp T T' -> Q T T'.

Hypothesis Qexp : forall T T' T1', whred Σ Δ' T' T1' -> Q T T1' -> Q T T'.
Hypothesis Qstep : forall T T1 T', whred1 Σ Δ T T1 -> clos_rel Σ Δ Δ' T1 T' -> Q T T'.
Hypothesis Qcanon : forall Ξ Ξ' v g' σ σ' l l', canon l v ->
  nf_related Σ Ξ Ξ' v g' -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  All2 (clos_rel Σ Δ Δ') l l' -> P (mkApps v.[σ] l) (mkApps g'.[σ'] l').
(* A relevant data source at a type that is not a product: at a product type
   it absorbs the arguments of the spine first. *)
Hypothesis Qdata : forall Ξ Ξ' v g' σ σ' l l' n n' G G' nG nG' srt srt', data_src v ->
  Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ v n G nG srt -> deep_normal Σ Ξ' g' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  (forall na D C, whred Σ Ξ G (tProd na D C) -> False) ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  All2 (clos_rel Σ Δ Δ') l l' -> P (mkApps v.[σ] l) (mkApps g'.[σ'] l').
(* A data source that is a type. *)
Hypothesis Qdata_type : forall Ξ Ξ' v g' σ σ' l l' n n' srt srt', data_src v ->
  deep_type Σ Ξ v n srt -> deep_type Σ Ξ' g' n' srt' -> normal_form_eqb Σ n n' = true ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  All2 (clos_rel Σ Δ Δ') l l' -> P (mkApps v.[σ] l) (mkApps g'.[σ'] l').
Hypothesis Qrel : forall i l l', All2 (clos_rel Σ Δ Δ') l l' ->
  P (mkApps (tRel i) l) (mkApps (tRel i) l').
(* A weak-head neutral source whose head is not a variable: a constant
   without a body, a stuck match, projection or fixpoint. The entries of the
   substitution are available, for a source stuck on a variable. *)
(* A constant without a body at the head of a spine. When the constant is
   applied in its source, the application node gives the related domain and
   codomain of its type. *)
Hypothesis Qconst : forall c u u' decl l l', declared_constant Σ c decl ->
  decl.(cst_body) = None ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  prod_rel (Σ := Σ) Δ Δ' (decl.(cst_type)@[u]) (decl.(cst_type)@[u']) + (unit : Type) ->
  All2 (clos_rel Σ Δ Δ') l l' -> P (mkApps (tConst c u) l) (mkApps (tConst c u') l').
Hypothesis Qstuck : forall Ξ Ξ' v g' σ σ' l l', whne Σ Ξ v -> atom_head v = false ->
  nf_related Σ Ξ Ξ' v g' -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, spine_prop (Σ := Σ) P Δ Δ' (σ y) (σ' y)) ->
  All2 (clos_rel Σ Δ Δ') l l' -> P (mkApps v.[σ] l) (mkApps g'.[σ'] l').

Lemma analysis_whne_term : forall l Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt',
  whne Σ Ξ s -> atom_head s = true ->
  Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ s n G nG srt -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, head_var s = Some y -> spine_prop (Σ := Σ) P Δ Δ' (σ y) (σ' y)) ->
  forall l', All2 (clos_rel Σ Δ Δ') l l' -> P (mkApps s.[σ] l) (mkApps s'.[σ'] l').
Proof.
  (* At a type that is not a product the source is a neutral: the right
     source reduces to a neutral with the same head. *)
  assert (HN : forall (l : list term) (Ξ Ξ' : context) (s s' : term) (σ σ' : nat -> term)
    (n n' : normal_form) (G' : term) (nG' : normal_form) (srt' : Sort.t_ Universe.t) A0 s0,
    normal_derivation Σ (nj_neutral Ξ s n A0 s0) -> atom_head s = true ->
    Sort.is_prop srt' = false -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
    normal_form_eqb Σ n n' = true -> #|Ξ| = #|Ξ'| ->
    Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
    (forall y, head_var s = Some y -> spine_prop (Σ := Σ) P Δ Δ' (σ y) (σ' y)) ->
    forall (l' : list term), All2 (clos_rel Σ Δ Δ') l l' ->
    P (mkApps s.[σ] l) (mkApps s'.[σ'] l')).
  { intros l Ξ Ξ' s s' σ σ' n n' G' nG' srt' A0 s0 hn ha p' h' e el hs hs' hr hy
      l' hl [hrig [AT' hT']].
    pose proof (neutral_atom hn _ _ _ _ _ eq_refl ha) as ean.
    destruct (term_neutral_red p' h' (nf_atom_eqb e ean)) as (v & A1 & s1 & rv & hv).
    pose proof (whred_mkApps l' (whred_inst w' hs' (hirr _ _ _ w' hs') rv)) as rr.
    pose proof (sim_neutral P w w' hirr Qconst hn _ _ _ _ _ eq_refl ean _ _ _ _ _ hv e
      σ σ' el hs hs' hr
      (fun y ey => hy y (neutral_nf_head_var hn _ _ _ _ _ _ eq_refl ey))) as sm.
    apply (Qexp _ _ _ rr). exact (sm l l' hl (hrig, (AT'; whred_typing hT' rr))). }
  induction l as [|a l IH];
    intros Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt' hne ha p p' h h' e eG el hs hs' hr hy
      l' hl hyp.
  all: destruct (whne_term_cases hne ha p h)
    as [[(na & D & C & rG)|(pr & mdecl & idecl & cdecl & pdecl & u & args & hd & rG)]|(A0 & s0 & hn)];
    [| |exact (HN _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn ha p' h' e el hs hs' hr hy l' hl hyp)].
  - (* An exhausted spine at a product type: the term has a product type. *)
    exfalso. pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
    exact (rigid_not_product hInj gaps htel hyp.1
      (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) rGi).
  - (* An exhausted spine at a record type: the term has a record type. *)
    exfalso. pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi.
    rw inst_mkApps in rGi. cbn in rGi.
    destruct (record_has_projs hd) as [hi hne0]. apply hne0.
    exact (rigid_not_record hInj gaps htel hyp.1
      (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) rGi hi).
  - (* The source absorbs the first argument. *)
    destruct l' as [|a' l2']; [solve [depelim hl]|].
    assert (ca : clos_rel Σ Δ Δ' a a') by now depelim hl.
    assert (hl2 : All2 (clos_rel Σ Δ Δ') l l2') by now depelim hl.
    destruct (absorb_data p p' h h' e eG rG hs hs' hyp)
      as (na' & D' & C' & nb & nb' & nC & nC' & s2 & s2' & p2 & p2' & hb & hb' & eb & eC & hs1 & hs1').
    pose proof (wΞ1 := typing_wf_local (deep_normal_typing _ _ _ _ _ _ hb).2).
    assert (ha1 : atom_head (tApp (lift0 1 s) (tRel 0)) = true) by (cbn; now rw atom_head_lift).
    assert (hne1 : whne Σ (Ξ,, vass na D) (tApp (lift0 1 s) (tRel 0))).
    { apply dn_whne_app; [|apply atom_head_not_fix; now rw atom_head_lift].
      rw lift_rename.
      exact (normal_derivation_rename hne _ _ (nren_weaken (Γ := Ξ) (Ξ := [vass na D]) wΞ1)). }
    change (mkApps s.[σ] (a :: l)) with (mkApps (tApp s.[σ] a) l) in hyp |- *.
    change (mkApps s'.[σ'] (a' :: l2')) with (mkApps (tApp s'.[σ'] a') l2') in hyp |- *.
    rw (absorb_inst s σ a) in hyp |- *. rw (absorb_inst s' σ' a') in hyp |- *.
    refine (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne1 ha1 p2 p2' hb hb' eb eC _ hs1 hs1'
      (clos_sub_cons ca hr) _ l2' hl2 hyp).
    + cbn. now rw el.
    + intros y' ey'. cbn in ey'. destruct (head_var_lift_inv ey') as (y & -> & ey).
      exact (hy y ey).
  - (* A term at a record type is not applied. *)
    exfalso. destruct hyp as [hrig _]. destruct (rigid_typing hrig) as [AT hT]. cbn in hT.
    destruct (typing_mkApps_head hT) as [A1 hA1].
    destruct (PCUICValueShape.inversion_App hA1) as (na0 & D0 & C0 & hf & _).
    pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi.
    rw inst_mkApps in rGi. cbn in rGi.
    destruct (product_type_unique hInj gaps htel hf
      (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) whred_refl) as (na' & D' & C' & r' & _).
    pose proof (deep_whnf_unique_det r' (dn_whnf_prod Σ Δ _ _ _) rGi (dn_whnf_ind Σ Δ _ _ _)) as e0.
    solve_discr.
Qed.

(** An instance of a relevant data source: at a product type it absorbs the
    first argument of the spine, and its eta-body is data again. *)
Lemma analysis_data_term : forall l Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt',
  data_src s ->
  Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ s n G nG srt -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  forall l', All2 (clos_rel Σ Δ Δ') l l' -> P (mkApps s.[σ] l) (mkApps s'.[σ'] l').
Proof.
  induction l as [|a l IH];
    intros Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt' hd p p' h h' e eG el hs hs' hr l' hl hyp.
  all: destruct (term_type_whnf p h) as (G0 & rG & vG);
    destruct (is_prod_dec G0) as [(na & D & C & ->)|hnp].
  all: try solve [refine (Qdata _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd p p' h h' e eG _ el hs hs' hr hl hyp);
    intros na D C r; exact (hnp _ _ _ (deep_whnf_unique_det rG vG r (dn_whnf_prod Σ _ na D C)))].
  - exfalso. pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
    exact (rigid_not_product hInj gaps htel hyp.1
      (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) rGi).
  - depelim hl.
    destruct (absorb_data p p' h h' e eG rG hs hs' hyp)
      as (na' & D' & C' & nb & nb' & nC & nC' & s2 & s2' & p2 & p2' & hb & hb' & eb & eC & hs1 & hs1').
    change (mkApps s.[σ] (a :: l)) with (mkApps (tApp s.[σ] a) l) in hyp |- *.
    change (mkApps s'.[σ'] (y :: l'0)) with (mkApps (tApp s'.[σ'] y) l'0) in hyp |- *.
    rw (absorb_inst s σ a) in hyp |- *. rw (absorb_inst s' σ' y) in hyp |- *.
    refine (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ (data_src_eta hd) p2 p2' hb hb' eb eC _ hs1 hs1'
      (clos_sub_cons c hr) l'0 hl hyp).
    cbn. now rw el.
Qed.

(** An instance of a relevant term source. The source reduces to a weak-head
    normal form; a step of the source is a step of the instance, unless the
    substitution absorbs it. At its weak-head normal form, an applied
    abstraction takes its beta step, an applied variable hands over
    ([analysis_whne_term]), and the other formers are canonical leaves. The
    function fragment: the neutral weak-head normal forms of the source are
    applied variables. *)
Lemma analysis_term_red {j} (r : normal_derivation Σ j) :
  forall Ξ g v, j = nj_red Ξ g v -> whnf Σ Ξ v ->
  forall Ξ' g' σ σ' n n' G G' nG nG' srt srt',
  Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ g n G nG srt -> deep_normal Σ Ξ' g' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, spine_prop (Σ := Σ) P Δ Δ' (σ y) (σ' y)) ->
  spine_prop (Σ := Σ) P Δ Δ' g.[σ] g'.[σ'].
Proof.
  induction r; intros Ξ0 g0 v0 ej hv; try discriminate ej; noconf ej;
    intros Ξ' g' σ σ' n n' G G' nG nG' srt srt' p p' h h' e eG el hs hs' hr hent
      l l' hl hyp.
  2:{ (* The source steps. *)
    pose proof (deep_normal_reduct gaps (whred1_typing gaps hHead
      (deep_normal_typing _ _ _ _ _ _ h).2 r1) (whred1_whred r1) h) as h1.
    destruct (whred1_inst w hs (hirr _ _ _ w hs) r1) as [st|eq].
    - apply (Qstep _ _ _ (whred1_mkApps l st)). apply clos_rel_mkApps; [|exact hl].
      exact (cr_clos Σ Δ Δ' Γ Ξ' _ _ σ σ' el
        (nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p p' h1 h' e eG) hs hs' hr).
    - rw eq in hyp |- *.
      exact (IHr2 _ _ _ eq_refl hv Ξ' g' σ σ' _ _ _ _ _ _ _ _ p p' h1 h' e eG el
        hs hs' hr hent l l' hl hyp). }
  (* The source is weak-head normal. *)
  pose proof (hnf := nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p p' h h' e eG).
  unfold whnf in hv. inversion hv; subst.
  - match goal with X : normal_derivation _ (nj_whne _ t) |- _ =>
      destruct (atom_head t) eqn:ha;
      [exact (analysis_whne_term l _ _ _ _ _ _ _ _ _ _ _ _ _ _ X ha p p' h h' e eG el hs hs' hr
        (fun y _ => hent y) l' hl hyp)
      |exact (Qstuck _ _ _ _ _ _ _ _ X ha hnf el hs hs' hr hent hl hyp)] end.
  - exact (Qcanon _ _ _ _ _ _ _ _ (can_sort l s) hnf el hs hs' hr hl hyp).
  - exact (Qcanon _ _ _ _ _ _ _ _ (can_prod l na A B) hnf el hs hs' hr hl hyp).
  - (* An abstraction: the step is the beta step, and the body is the
       eta-body of the source after its own beta step. *)
    destruct hl as [|a a' l l' ca hl].
    + exact (Qcanon _ _ _ _ _ _ _ _ (can_lam [] na A t0 eq_refl) hnf el hs hs' hr All2_nil hyp).
    + destruct (lambda_term_prod p h) as (na1 & D & C & rG).
      destruct (absorb_data p p' h h' e eG rG hs hs' hyp)
        as (na' & D' & C' & nb & nb' & nC & nC' & s2 & s2' & p2 & p2' & hb & hb' & eb & eC & hs1 & hs1').
      assert (stb : whred1 Σ (Γ,, vass na1 D) (tApp (lift0 1 (tLambda na A t0)) (tRel 0)) t0).
      { cbn. pose proof (dn_beta Σ (Γ,, vass na1 D) na (lift 1 0 A) (lift 1 1 t0) (tRel 0)) as st.
        rw lift_subst_rel0 in st. exact st. }
      pose proof (deep_normal_reduct gaps (whred1_typing gaps hHead
        (deep_normal_typing _ _ _ _ _ _ hb).2 stb) (whred1_whred stb) hb) as hb1.
      pose proof (whred1_mkApps l (dn_beta Σ Δ na A.[σ] t0.[up 1 σ] a)) as st.
      rw beta_inst in st.
      apply (Qstep _ _ _ st).
      change (mkApps g'.[σ'] (a' :: l')) with (mkApps (tApp g'.[σ'] a') l').
      rw (absorb_inst g' σ' a'). apply clos_rel_mkApps; [|exact hl].
      refine (cr_clos Σ Δ Δ' (Γ,, vass na1 D) (Ξ',, vass na' D') _ _ _ _ _
        (nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p2 p2' hb1 hb' eb eC) hs1 hs1'
        (clos_sub_cons ca hr)).
      cbn. now rw el.
  - exact (analysis_data_term l _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ds_ind i u args) p p' h h' e eG
      el hs hs' hr l' hl hyp).
  - exact (analysis_data_term l _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ds_construct i k u args) p p' h h' e eG
      el hs hs' hr l' hl hyp).
  - exact (analysis_data_term l _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ds_cofix mfix idx args) p p' h h' e eG
      el hs hs' hr l' hl hyp).
Qed.

(** An instance of a type source, as for terms. *)
Lemma analysis_type_red {j} (r : normal_derivation Σ j) :
  forall Ξ g v, j = nj_red Ξ g v -> whnf Σ Ξ v ->
  forall Ξ' g' σ σ' n n' srt srt',
  deep_type Σ Ξ g n srt -> deep_type Σ Ξ' g' n' srt' ->
  normal_form_eqb Σ n n' = true ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, spine_prop (Σ := Σ) P Δ Δ' (σ y) (σ' y)) ->
  spine_prop (Σ := Σ) P Δ Δ' g.[σ] g'.[σ'].
Proof.
  induction r; intros Ξ0 g0 v0 ej hv; try discriminate ej; noconf ej;
    intros Ξ' g' σ σ' n n' srt srt' h h' e el hs hs' hr hent l l' hl hyp.
  2:{ pose proof (deep_type_reduct gaps (whred1_typing gaps hHead
        (deep_type_typing _ _ _ _ _ h) r1) (whred1_whred r1) h) as h1.
    destruct (whred1_inst w hs (hirr _ _ _ w hs) r1) as [st|eq].
    - apply (Qstep _ _ _ (whred1_mkApps l st)). apply clos_rel_mkApps; [|exact hl].
      exact (cr_clos Σ Δ Δ' Γ Ξ' _ _ σ σ' el (nfr_type Σ _ _ _ _ _ _ _ _ h1 h' e) hs hs' hr).
    - rw eq in hyp |- *.
      exact (IHr2 _ _ _ eq_refl hv Ξ' g' σ σ' _ _ _ _ h1 h' e el hs hs' hr hent
        l l' hl hyp). }
  pose proof (hnf := nfr_type Σ _ _ _ _ _ _ _ _ h h' e).
  (* A weak-head normal type that is an applied variable or an abstraction
     can only have been normalized as a neutral. *)
  assert (tyw : atom_head t = true \/ (exists na A b, t = tLambda na A b) ->
    ∑ A0 s0, normal_derivation Σ (nj_neutral Γ t n A0 s0)).
  { intros hy. pose proof h as h0. unfold deep_type in h0. inversion h0; subst.
    match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
    match goal with r : normal_derivation _ (nj_red _ t ?u),
      v : normal_derivation _ (nj_whnf _ ?u) |- _ =>
      pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) hv) as ee; subst u end.
    match goal with H : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ => inversion H; subst end.
    4: now eexists _, _.
    all: exfalso; destruct hy as [hy|(na0 & A0 & b0 & hy)];
      first [discriminate hy|rw atom_head_mkApps in hy; discriminate hy|solve_discr]. }
  unfold whnf in hv. inversion hv; subst.
  - match goal with X : normal_derivation _ (nj_whne _ t) |- _ => rename X into hwne end.
    destruct (atom_head t) eqn:ha;
      [|exact (Qstuck _ _ _ _ _ _ _ _ hwne ha hnf el hs hs' hr hent hl hyp)].
    destruct (tyw (or_introl eq_refl)) as (A0 & s0 & hn).
    destruct hyp as [hrig [AT' hT']].
    pose proof (neutral_atom hn _ _ _ _ _ eq_refl ha) as ean.
    destruct (type_neutral_red h' (nf_atom_eqb e ean)) as (v & A1 & s1 & rv & hv1).
    pose proof (whred_mkApps l' (whred_inst w' hs' (hirr _ _ _ w' hs') rv)) as rr.
    pose proof (sim_neutral P w w' hirr Qconst hn _ _ _ _ _ eq_refl ean _ _ _ _ _ hv1 e
      σ σ' el hs hs' hr (fun y _ => hent y)) as sm.
    apply (Qexp _ _ _ rr). exact (sm l l' hl (hrig, (AT'; whred_typing hT' rr))).
  - exact (Qcanon _ _ _ _ _ _ _ _ (can_sort l s) hnf el hs hs' hr hl hyp).
  - exact (Qcanon _ _ _ _ _ _ _ _ (can_prod l na A B) hnf el hs hs' hr hl hyp).
  - exfalso.
    destruct (tyw (or_intror (ex_intro _ na (ex_intro _ A (ex_intro _ t0 eq_refl)))))
      as (A0 & s0 & hn).
    pose proof (normal_derivation_neutral_whne hn) as hw0. cbn in hw0. inversion hw0.
    all: solve_discr.
  - exact (Qdata_type _ _ _ _ _ _ _ _ _ _ _ _ (ds_ind i u args) h h' e el hs hs' hr hl hyp).
  - exact (Qdata_type _ _ _ _ _ _ _ _ _ _ _ _ (ds_construct i k u args) h h' e el hs hs' hr hl hyp).
  - exact (Qdata_type _ _ _ _ _ _ _ _ _ _ _ _ (ds_cofix mfix idx args) h h' e el hs hs' hr hl hyp).
Qed.

(** By induction on the closure of the head. *)
Theorem analysis {F F'} : clos_rel Σ Δ Δ' F F' -> spine_prop (Σ := Σ) P Δ Δ' F F'.
Proof.
  induction 1 as [i|Ξ Ξ' g g' σ σ' el hn hs hs' hr IH|f f' a a' hf IHf ha IHa|p p' hp hp'].
  - exact (Qrel i).
  - (* an instance of a source *)
    destruct hn as [A A' n n' nA nA' s s' p p' h h' e eA|n n' s s' h h' e].
    + destruct (term_whnf_red p h) as (v & r & hv).
      exact (analysis_term_red r _ _ _ eq_refl hv _ _ _ _ _ _ _ _ _ _ _ _
        p p' h h' e eA el hs hs' hr IH).
    + destruct (type_whnf_red h) as (v & r & hv).
      exact (analysis_type_red r _ _ _ eq_refl hv _ _ _ _ _ _ _ _
        h h' e el hs hs' hr IH).
  - (* an application: the argument joins the spine *)
    intros l l' hl. exact (IHf (a :: l) (a' :: l') (All2_cons ha hl)).
  - (* a proof is not the head of a relevant term *)
    intros l l' hl [hrig _]. exfalso.
    destruct (rigid_typing hrig) as [AT hT].
    exact (rigid_not_proof hInj gaps htel hrig (proof_mkApps hInj gaps htel hp hT)).
Qed.

End Analysis.

(** * The one-step simulation *)

Definition sim_concl (T T' : term) : Type :=
  forall T1, whred1 Σ Δ T T1 -> ∑ T1', whred Σ Δ' T' T1' × clos_rel Σ Δ Δ' T1 T1'.

(** A neutral constant applied to a spine is neutral. *)
Lemma whne_const_spine {Γ c u decl} l :
  declared_constant Σ c decl -> decl.(cst_body) = None -> whne Σ Γ (mkApps (tConst c u) l).
Proof using Type.
  intros hd hb.
  assert (hgen : forall l f, whne Σ Γ f -> atom_head f = true -> whne Σ Γ (mkApps f l)).
  { clear. induction l as [|a l IH]; intros f hf ha; [exact hf|]. cbn. apply IH.
    - apply dn_whne_app; [exact hf|exact (atom_head_not_fix ha)].
    - exact ha. }
  apply hgen; [exact (dn_whne_const Σ Γ c u decl hd hb)|reflexivity].
Qed.

(** The simulation for an instance of a stuck source whose head is neither a
    variable nor a constant. It is true and not yet proved: a match, a
    projection or a fixpoint stuck on a variable steps inside its principal
    argument or fires once the entry is a constructor (milestone D). *)
Definition SimStuckObligation : Type :=
  forall Ξ Ξ' v g' σ σ' l l', whne Σ Ξ v -> atom_head v = false ->
  nf_related Σ Ξ Ξ' v g' -> #|Ξ| = #|Ξ'| ->
  Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  (forall y, spine_prop (Σ := Σ) (fun T T' => sim_hyp T T' -> sim_concl T T') Δ Δ' (σ y) (σ' y)) ->
  All2 (clos_rel Σ Δ Δ') l l' ->
  sim_hyp (mkApps v.[σ] l) (mkApps g'.[σ'] l') -> sim_concl (mkApps v.[σ] l) (mkApps g'.[σ'] l').

Context (hstuck : SimStuckObligation).

(** Local definitions of the two contexts are related. *)
Context (hctx : forall i b, option_map decl_body (nth_error Δ i) = Some (Some b) ->
  ∑ b', (option_map decl_body (nth_error Δ' i) = Some (Some b')) ×
    clos_rel Σ Δ Δ' (lift0 (S i) b) (lift0 (S i) b')).

Theorem sim {F F'} : clos_rel Σ Δ Δ' F F' ->
  spine_prop (Σ := Σ) (fun T T' => sim_hyp T T' -> sim_concl T T') Δ Δ' F F'.
Proof using wfΣ norm hInj gaps htel hHead hirr w w' hstuck hctx.
  apply (analysis sim_concl).
  - intros T T' T1' r q T1 hw. destruct (q T1 hw) as (X & r1 & c).
    exists X. exact (whred_trans r r1, c).
  - intros T T1 T' st hc T2 hw. rw (deep_whred1_det hw st).
    exists T'. exact (whred_refl, hc).
  - (* canonical sources do not step *)
    intros Ξ Ξ' v g' σ σ' l l' hcan _ _ _ _ _ _ _ T1 hw. exfalso.
    destruct hcan as [s|na A B|na A b ->].
    + cbn in hw.
      exact (deep_whred1_mkApps_nostep (f := tSort s) (args := l) eq_refl eq_refl hw).
    + cbn in hw.
      exact (deep_whred1_mkApps_nostep (f := tProd na A.[σ] B.[up 1 σ]) (args := l)
        eq_refl eq_refl hw).
    + cbn in hw. exact (deep_whred1_tLambda hw).
  - (* data does not step *)
    intros Ξ Ξ' v g' σ σ' l l' n n' G G' nG nG' srt srt' hd _ _ _ _ _ _ _ _ _ _ _ _ _ T1 hw.
    exfalso. destruct hd as [i u args|i k u args|mfix idx args];
      rw inst_mkApps -mkApps_app in hw; cbn in hw.
    + exact (deep_whred1_tInd hw).
    + exact (deep_whred1_tConstruct hw).
    + exact (deep_whred1_tCoFix hw).
  - intros Ξ Ξ' v g' σ σ' l l' n n' srt srt' hd _ _ _ _ _ _ _ _ _ T1 hw.
    exfalso. destruct hd as [i u args|i k u args|mfix idx args];
      rw inst_mkApps -mkApps_app in hw; cbn in hw.
    + exact (deep_whred1_tInd hw).
    + exact (deep_whred1_tConstruct hw).
    + exact (deep_whred1_tCoFix hw).
  - (* a variable of the context unfolds its definition *)
    intros i l l' hl _ T1 hw.
    destruct (whred1_mkApps_rel_inv hw) as [b eb].
    destruct (hctx i b eb) as (b' & eb' & hb).
    pose proof (deep_whred1_det hw (whred1_mkApps l (dn_rel Σ Δ i b eb))) as ->.
    exists (mkApps (lift0 (S i) b') l'). split.
    + exact (whred1_whred (whred1_mkApps l' (dn_rel Σ Δ' i b' eb'))).
    + exact (clos_rel_mkApps hb hl).
  - (* a neutral constant applied to a spine does not step *)
    intros c u u' decl l l' hd hb _ _ _ _ T1 hw. exfalso.
    exact (deep_whne_nostep_det (whne_const_spine l hd hb) hw).
  - exact hstuck.
Qed.

(** What is known of the two terms is preserved by reduction. *)
Lemma sim_hyp_red {T T1 T' T1'} :
  sim_hyp T T' -> whred1 Σ Δ T T1 -> whred Σ Δ' T' T1' -> sim_hyp T1 T1'.
Proof using wfΣ gaps hHead.
  intros [(A & s & hA & hs & p & hn & hr) [A' hT']] st r. split.
  - exists A, s. exact (whred1_typing gaps hHead hA st, (hs, (p, (hn, hr)))).
  - exists A'. exact (whred_typing hT' r).
Qed.

(** The simulation along a reduction. *)
Lemma sim_red {j} (r : normal_derivation Σ j) :
  forall T W, j = nj_red Δ T W -> forall T', clos_rel Σ Δ Δ' T T' -> sim_hyp T T' ->
  ∑ T1', whred Σ Δ' T' T1' × clos_rel Σ Δ Δ' W T1' × sim_hyp W T1'.
Proof using wfΣ norm hInj gaps htel hHead hirr w w' hstuck hctx.
  induction r; intros T0 W0 ej; try discriminate ej; noconf ej; intros T' hc hyp.
  - exists T'. exact (whred_refl, (hc, hyp)).
  - destruct (sim hc [] [] All2_nil hyp _ r1) as (T1' & rr & hc1).
    destruct (IHr2 _ _ eq_refl T1' hc1 (sim_hyp_red hyp r1 rr)) as (T2' & rr2 & hc2 & hyp2).
    exists T2'. exact (whred_trans rr rr2, (hc2, hyp2)).
Qed.

End SimTerm.
