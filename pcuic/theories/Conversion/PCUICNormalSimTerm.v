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
  PCUICNormalRename PCUICNormalInjectivity PCUICAlgoConvSound PCUICNormalInst PCUICNormalClosure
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
Lemma normal_whnf_neutral {Γ t n A nA s y} :
  normal_derivation Σ (nj_normal_whnf Γ t n A nA s) -> nf_head_var n = Some y ->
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

(** The function fragment: no record eta yet (milestone D). *)
Context (no_records : forall p mdecl idecl cdecl pdecl,
  declared_projection Σ p mdecl idecl cdecl pdecl -> False).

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

(** A weak-head neutral source with a variable at its head is at a product
    type, or its normal form is the one of a neutral. *)
Lemma whne_term_cases {Ξ s n G nG srt y} :
  whne Σ Ξ s -> head_var s = Some y -> Sort.is_prop srt = false ->
  deep_normal Σ Ξ s n G nG srt ->
  (∑ na D C, whred Σ Ξ G (tProd na D C)) +
  (∑ A s0, normal_derivation Σ (nj_neutral Ξ s n A s0)).
Proof using wfΣ no_records.
  intros hne ey p h. unfold deep_normal in h.
  inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with r : normal_derivation _ (nj_red _ s ?t), v : normal_derivation _ (nj_whnf _ ?t) |- _ =>
    pose proof (deep_whnf_unique_det r v (whred_refl (Σ := Σ)) (dn_whnf_ne Σ _ _ hne)) as e; subst t end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ => inversion H; subst end.
  all: try solve [exfalso; first [discriminate ey|rw head_var_mkApps in ey; discriminate ey]].
  - left.
    match goal with H : normal_derivation _ (nj_red_type _ G _ _) |- _ => inversion H; subst end.
    eexists _, _, _. eassumption.
  - exfalso. eapply no_records; eassumption.
  - right. eexists _, _. eassumption.
Qed.

(** A relevant source whose normal form is an applied variable reduces to a
    neutral with that normal form. *)
Lemma term_neutral_red {Ξ s n G nG srt y} :
  Sort.is_prop srt = false -> deep_normal Σ Ξ s n G nG srt -> nf_head_var n = Some y ->
  ∑ v A s0, whred Σ Ξ s v × normal_derivation Σ (nj_neutral Ξ v n A s0).
Proof using Type.
  intros p h ey. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ =>
    destruct (normal_whnf_neutral H ey) as (A0 & s0 & hn) end.
  eexists _, _, _. split; eassumption.
Qed.

Lemma sim_whne_term : forall l Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt' y,
  whne Σ Ξ s -> head_var s = Some y ->
  Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ s n G nG srt -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nG nG' = true ->
  #|Ξ| = #|Ξ'| -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
  sim_at (Σ := Σ) sim_hyp Δ Δ' (σ y) (σ' y) ->
  forall l' T1, All2 (clos_rel Σ Δ Δ') l l' ->
  sim_hyp (mkApps s.[σ] l) (mkApps s'.[σ'] l') ->
  whred1 Σ Δ (mkApps s.[σ] l) T1 ->
  ∑ T1', whred Σ Δ' (mkApps s'.[σ'] l') T1' × clos_rel Σ Δ Δ' T1 T1'.
Proof using wfΣ norm hInj gaps htel hHead hirr no_records w w'.
  (* At a type that is not a product the source is a neutral: the right
     source reduces to a neutral with the same head variable. *)
  assert (HN : forall (l : list term) (Ξ Ξ' : context) (s s' : term) (σ σ' : nat -> term)
    (n n' : normal_form) (G' : term) (nG' : normal_form) (srt' : Sort.t_ Universe.t)
    (y : nat) A0 s0,
    normal_derivation Σ (nj_neutral Ξ s n A0 s0) -> head_var s = Some y ->
    Sort.is_prop srt' = false -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
    normal_form_eqb Σ n n' = true -> #|Ξ| = #|Ξ'| ->
    Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' -> clos_sub Σ Δ Δ' σ σ' ->
    sim_at (Σ := Σ) sim_hyp Δ Δ' (σ y) (σ' y) ->
    forall (l' : list term) (T1 : term), All2 (clos_rel Σ Δ Δ') l l' ->
    sim_hyp (mkApps s.[σ] l) (mkApps s'.[σ'] l') ->
    whred1 Σ Δ (mkApps s.[σ] l) T1 ->
    ∑ T1' : term, whred Σ Δ' (mkApps s'.[σ'] l') T1' × clos_rel Σ Δ Δ' T1 T1').
  { intros l Ξ Ξ' s s' σ σ' n n' G' nG' srt' y A0 s0 hn ey p' h' e el hs hs' hr hy
      l' T1 hl [hrig [AT' hT']] hw.
    pose proof (neutral_head_var hn _ _ _ _ _ _ eq_refl ey) as eny.
    pose proof (nf_head_var_eqb e eny) as eny'.
    destruct (term_neutral_red p' h' eny') as (v & A1 & s1 & rv & hv).
    pose proof (whred_mkApps l' (whred_inst w' hs' (hirr _ _ _ w' hs') rv)) as rr.
    pose proof (sim_neutral sim_hyp w w' hn _ _ _ _ _ eq_refl y eny _ _ _ _ _ hv e
      σ σ' el hs hs' hr hy) as sm.
    destruct (sm l l' T1 hl (hrig, (AT'; whred_typing hT' rr)) hw) as (T1' & r1 & c1).
    exists T1'. split; [exact (whred_trans rr r1)|exact c1]. }
  induction l as [|a l IH];
    intros Ξ Ξ' s s' σ σ' n n' G G' nG nG' srt srt' y hne ey p p' h h' e eG el hs hs' hr hy
      l' T1 hl hyp hw.
  all: destruct (whne_term_cases hne ey p h) as [(na & D & C & rG)|(A0 & s0 & hn)];
    [|exact (HN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn ey p' h' e el hs hs' hr hy l' T1 hl hyp hw)].
  - (* An exhausted spine at a product type: the term has a product type. *)
    exfalso. pose proof (whred_inst w hs (hirr _ _ _ w hs) rG) as rGi. cbn in rGi.
    exact (rigid_not_product hInj gaps htel hyp.1
      (type_inst w hs (deep_normal_typing _ _ _ _ _ _ h).2) rGi).
  - (* The source absorbs the first argument. *)
    depelim hl.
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
    change (mkApps s.[σ] (a :: l)) with (mkApps (tApp s.[σ] a) l) in hrig.
    rw (absorb_inst s σ a) in hrig, hT.
    destruct body as [(nb & nb' & nC & nC' & s2 & s2' & p2 & p2' & hb & hb' & eb & eC)
                     |(nC & nC' & hb & hb' & eC)].
    + pose proof (wΞ1 := typing_wf_local (deep_normal_typing _ _ _ _ _ _ hb).2).
      assert (hne1 : whne Σ (Ξ,, vass na D) (tApp (lift0 1 s) (tRel 0))).
      { apply dn_whne_app; [|exact (head_var_not_fix (head_var_lift ey))].
        rw lift_rename.
        exact (normal_derivation_rename hne _ _ (nren_weaken (Γ := Ξ) (Ξ := [vass na D]) wΞ1)). }
      cbn [mkApps] in hw |- *. rw (absorb_inst s σ a) in hw.
      rw (absorb_inst s' σ' y0) in hT' |- *.
      assert (ey1 : head_var (tApp (lift0 1 s) (tRel 0)) = Some (S y)) by exact (head_var_lift ey).
      refine (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ (S y) hne1 ey1 p2 p2' hb hb' eb eC _ hs1 hs1'
        (clos_sub_cons c hr) hy l'0 T1 hl (hrig, (AT'; hT')) hw).
      cbn. now rw el.
    + (* The codomain is a proposition: the term would be a proof. *)
      exfalso. destruct (deep_normal_typing _ _ _ _ _ _ hb) as [hCt hbt].
      assert (pf : proof_at Σ Δ (tApp (lift0 1 s) (tRel 0)).[a ⋅ σ])
        by (exists C.[a ⋅ σ]; split; [exact (type_inst w hs1 hbt)|exact (type_inst w hs1 hCt)]).
      exact (rigid_not_proof hInj gaps htel hrig (proof_mkApps hInj gaps htel pf hT)).
Qed.

End SimTerm.
