(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICReflect PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelSound ModelRecursive
  ModelW ModelRel ModelGlobal ConsistencySpec.

(** * The values of a recursive block in [Type] form small sets

    A value of a recursive block in [Type] is a tree: a constructor, the
    values of its arguments that are not recursive, and for each recursive
    argument, a family of values of the block indexed by the tuples of its
    domains.  When no argument depends on a recursive one and the
    parameters are uniform, the constructor and the arguments that are not
    recursive range over a small set that does not depend on the block, and
    so do the tuples: [ModelW] then bounds the block's values by a small
    set.  The small sets come from the typing of the constructors'
    arguments, read in the arities with the block's types made trivial. *)

Module ModelRelBlock (Import Z : IZFU).
Include ModelGlobal.ModelGlobal Z.
Import L.

Set Default Goal Selector "!".

(** ** The shape of a recursive argument's type *)

(** Products with domains free of the block, ending in one of the block's
    [nb] types. *)
Fixpoint rtype (kn : kername) (nb : nat) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A && rtype kn nb B
  | tInd ind _ _ => (ind.(inductive_mind) == kn) && (ind.(inductive_ind) <? nb)
  | _ => false
  end.

Lemma rtype_rshape kn nb t : rtype kn nb t -> rshape t.
Proof.
  induction t; cbn; try discriminate; [|reflexivity].
  intros h. rtoProp. now apply IHt2.
Qed.

Lemma rtype_dom_noocc kn nb t : rtype kn nb t -> dom_noocc kn t.
Proof.
  induction t; cbn; try discriminate; [|reflexivity].
  intros h. rtoProp. now rw IHt2.
Qed.

(** ** What positivity adds to the shape of a recursive argument

    The review surface only asks a recursive argument's type for the
    restrictions positivity does not imply.  The model reads it with the
    rest: domains and indices free of the block, and a conclusion that is
    one of the block's types at its own instance. *)

Fixpoint pos_shape (kn : kername) (nb : nat) (u0 : Instance.t) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A && pos_shape kn nb u0 B
  | tInd ind u l =>
    (ind.(inductive_mind) == kn) && (ind.(inductive_ind) <? nb) && (u == u0) && forallb (no_ind_occ kn) l
  | _ => false
  end.

Fixpoint rec_concl_strong (kn : kername) (mdecl : mutual_inductive_body) (k : nat) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A && rec_concl_strong kn mdecl (S k) B
  | tInd ind u l =>
    (ind.(inductive_mind) == kn) && (ind.(inductive_ind) <? #|mdecl.(ind_bodies)|) &&
    (u == abstract_ind_instance mdecl) && forallb (no_ind_occ kn) l &&
    (firstn (context_assumptions mdecl.(ind_params)) l == to_extended_list_k mdecl.(ind_params) k)
  | _ => false
  end.

Fixpoint rec_args_strong (kn : kername) (mdecl : mutual_inductive_body) (recs : list nat) (k : nat)
    (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    forallb (fun i => noccur_between i 1 d.(decl_type) &&
                      option_default (noccur_between i 1) d.(decl_body) true) recs &&
    let isrec := match d.(decl_body) with
                 | None => negb (no_ind_occ kn d.(decl_type))
                 | Some _ => false
                 end in
    (negb isrec || rec_concl_strong kn mdecl k d.(decl_type)) &&
    rec_args_strong kn mdecl (if isrec then 0 :: map S recs else map S recs) (S k) T
  end.

Lemma rec_concl_strong_of kn mdecl k t :
  rec_concl_ok kn mdecl k t -> pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) t ->
  rec_concl_strong kn mdecl k t.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - intros h1 h2. apply andb_prop in h2 as [h2 h2'].
    rw h2 /=. now apply IHt2.
  - intros h1 h2. rw h2 h1. reflexivity.
Qed.

Lemma rec_args_strong_of kn mdecl recs k T :
  rec_args_ok kn mdecl recs k T ->
  (forall q d, nth_error T q = Some d -> d.(decl_body) = None -> no_ind_occ kn d.(decl_type) = false ->
     pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) d.(decl_type)) ->
  rec_args_strong kn mdecl recs k T.
Proof.
  induction T as [|d T IH] in recs, k |- *; cbn; [reflexivity|]. intros h hp.
  apply andb_prop in h as [h1 h]. apply andb_prop in h as [h2 h3].
  rw h1 /=. apply andb_true_intro. split.
  - destruct (decl_body d) eqn:hb; [exact h2|]. destruct (no_ind_occ kn (decl_type d)) eqn:hno; [reflexivity|].
    cbn in h2 |- *. exact (rec_concl_strong_of _ _ _ _ h2 (hp 0 d eq_refl hb hno)).
  - apply IH; [exact h3|]. intros q d' hq. exact (hp (S q) d' hq).
Qed.

(** The shape of a product ending in an inductive type. *)
Fixpoint pshape (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => pshape B
  | tInd _ _ _ => true
  | _ => false
  end.

Lemma rec_concl_pshape kn mdecl k t : rec_concl_ok kn mdecl k t -> pshape t.
Proof. induction t in k |- *; cbn; try discriminate; [|reflexivity]. intros h. rtoProp. eauto. Qed.

Lemma no_ind_occ_subst_rev kn s k t : no_ind_occ kn (subst s k t) -> no_ind_occ kn t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; intros h; rtoProp;
    unfold test_def in *; try now (repeat split; eauto).
  all: repeat match goal with H : is_true (forallb _ (map _ _)) |- _ => rw forallb_map in H end.
  all: solve [repeat split; eauto; solve_all].
Qed.

Inductive substs_of : term -> term -> Type :=
| so_refl t : substs_of t t
| so_step s k t t' : substs_of (subst s k t) t' -> substs_of t t'.

Lemma pshape_subst s k t : pshape t -> pshape (subst s k t).
Proof. induction t in k |- *; cbn; try discriminate; [apply IHt2|reflexivity]. Qed.

Lemma pos_shape_subst kn nb u0 s k t :
  pshape t -> pos_shape kn nb u0 (subst s k t) -> pos_shape kn nb u0 t.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - intros hs h. apply andb_prop in h as [h1 h2]. apply andb_true_intro.
    split; [exact (no_ind_occ_subst_rev _ _ _ _ h1)|exact (IHt2 _ hs h2)].
  - intros _ h. apply andb_prop in h as [h h4]. rw h /=. rw forallb_map in h4.
    apply forallb_forall. intros x hx. exact (no_ind_occ_subst_rev _ s k _ (proj1 (forallb_forall _ _) h4 x hx)).
Qed.

Lemma pos_shape_substs kn nb u0 t t' :
  substs_of t t' -> pshape t -> pos_shape kn nb u0 t' -> pos_shape kn nb u0 t.
Proof.
  induction 1 as [t|s k t t' _ IH]; intros hs h; [exact h|].
  apply (pos_shape_subst _ _ _ s k _ hs). apply IH; [exact (pshape_subst _ _ _ hs)|exact h].
Qed.

Lemma pos_shape_of_positive kn mdecl Γ t :
  mpos_arg kn mdecl Γ t -> no_ind_occ kn t = false -> pshape t ->
  pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) t.
Proof.
  induction 1 as [Γ ty hty|Γ l ind idecl hl hall [hk hn]|Γ na s b ty ty' T _ IH|Γ na sA sB ty ty' hty _ IH];
    cbn; intros hno hs; try discriminate.
  - congruence.
  - rw hk eqb_refl (proj2 (Nat.ltb_lt _ _) (nth_error_Some_length hn)) eqb_refl /=.
    apply forallb_forall. intros x hx. eapply All_In in hall; [|exact hx]. destruct hall as [h].
    exact h.
  - rw hty /=. rw hty in hno. cbn in hno. exact (IH hno hs).
Qed.

(** The types of a telescope's assumptions are strictly positive, once the
    [let]s before them are substituted. *)
Lemma postel_args kn mdecl i T t :
  postel kn mdecl i T t ->
  forall q d, nth_error T q = Some d -> d.(decl_body) = None ->
  ∑ Γ ty', substs_of d.(decl_type) ty' × mpos_arg kn mdecl Γ ty'.
Proof.
  induction 1 as [Σ0 Γ t hp|Γ d T t hb ha _ IH|d b T t hb _ IH]; intros q d' hq hb'.
  - destruct q; discriminate.
  - destruct q as [|q]; cbn in hq.
    + injection hq as <-. exact (Γ; (_; (so_refl _, ha))).
    + exact (IH q d' hq hb').
  - destruct q as [|q]; cbn in hq; [injection hq as <-; congruence|].
    have hq' : nth_error (subst_telescope [b] 0 T) q = Some (map_decl (subst [b] (q + 0)) d').
    { unfold subst_telescope. rw nth_error_mapi hq. reflexivity. }
    destruct (IH q _ hq' ltac:(cbn; now rw hb')) as [Γ' [ty' [hs hp]]].
    exact (Γ'; (ty'; (so_step [b] (q + 0) _ _ hs, hp))).
Qed.

Lemma noocc_substs kn t t' : substs_of t t' -> no_ind_occ kn t' -> no_ind_occ kn t.
Proof. induction 1 as [t|s k t t' _ IH]; intros h; [exact h|]. exact (no_ind_occ_subst_rev _ _ _ _ (IH h)). Qed.

Lemma pshape_substs t t' : substs_of t t' -> pshape t -> pshape t'.
Proof. induction 1 as [t|s k t t' _ IH]; intros h; [exact h|]. exact (IH (pshape_subst _ _ _ h)). Qed.

Lemma rec_args_pshape kn mdecl recs k T q d :
  rec_args_ok kn mdecl recs k T -> nth_error T q = Some d -> d.(decl_body) = None ->
  no_ind_occ kn d.(decl_type) = false -> pshape d.(decl_type).
Proof.
  induction T as [|d0 T IH] in recs, k, q |- *; [destruct q; discriminate|]. cbn. intros h hq hb hno.
  apply andb_prop in h as [_ h]. apply andb_prop in h as [h2 h3].
  destruct q as [|q]; cbn in hq.
  - injection hq as <-. rw hb hno in h2. cbn in h2. exact (rec_concl_pshape _ _ _ _ h2).
  - exact (IH _ _ _ h3 hq hb hno).
Qed.

(** A recursive block's constructor, checked positive, has recursive
    arguments of the shape the model reads. *)
Lemma rec_args_of_positive kn mdecl i cdecl :
  postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl) ->
  rec_args_ok kn mdecl [] 0 (ctel cdecl) -> rec_args_strong kn mdecl [] 0 (ctel cdecl).
Proof.
  intros hpos h. apply (rec_args_strong_of _ _ _ _ _ h). intros q d hq hb hno.
  have hq' : nth_error (ptel mdecl ++ ctel cdecl) (#|ptel mdecl| + q) = Some d
    by (rw nth_error_app2; [lia|]; now replace (#|ptel mdecl| + q - #|ptel mdecl|) with q by lia).
  destruct (postel_args _ _ _ _ _ hpos _ _ hq' hb) as [Γ [ty' [hs hp]]].
  have hsh := rec_args_pshape _ _ _ _ _ _ _ h hq hb hno.
  apply (pos_shape_substs _ _ _ _ _ hs hsh).
  apply (pos_shape_of_positive _ _ _ _ hp); [|exact (pshape_substs _ _ hs hsh)].
  destruct (no_ind_occ kn ty') eqn:e; [|reflexivity].
  now rw (noocc_substs _ _ _ hs e) in hno.
Qed.


Lemma rec_concl_rtype kn mdecl k t : rec_concl_strong kn mdecl k t -> rtype kn #|mdecl.(ind_bodies)| t.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - intros h. apply andb_prop in h as [h2 h3].
    rw h2 /=. exact (IHt2 _ h3).
  - intros h. now rtoProp.
Qed.

(** ** Inverting the typing of a product *)

Section Inv.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).
Context (hcm : forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcm Σ g Γ pb t u A).

Lemma prod_inv Γ na s1 s2 A B T :
  Σ ;;; Γ |- tProd na s1 s2 A B : T ->
  (Σ ;;; Γ |- A : tSort s1) × (Σ ;;; Γ ,, vass na s1 A |- B : tSort s2) ×
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
         interp g v γ T ≡ interp_sort v (Sort.sort_of_product s1 s2)).
Proof.
  intros h. remember (tProd na s1 s2 A B) as t eqn:e. induction h; try discriminate.
  - injection e as -> -> -> -> ->. destruct (lift_sort l) as [hA _].
    split; [exact hA|]. split; [exact h|]. constructor. intros v γ _ _. reflexivity.
  - destruct (IHh1 hsnd hcm e) as [hA [hB [hT]]]. split; [exact hA|]. split; [exact hB|].
    destruct (hcm _ _ _ _ _ c) as [hc']. constructor. intros v γ hv hγ.
    exact (trans (sym (sndS (hc' v γ hv hγ))) (hT v γ hv hγ)).
Qed.

Lemma interp_sort_relevant' v (s : sort) :
  Sort.is_propositional s = false -> interp_sort v s = 𝕍 (lvl v s).
Proof. destruct s; easy. Qed.

(** The canonical value of a recursive argument's type whose conclusion
    holds [∅]: the constant function. *)
Lemma canon_typed kn nb n
    (hbot : forall v γ ind u l, inductive_mind ind = kn -> inductive_ind ind < nb ->
       ∅ ∈ interp g v γ (tInd ind u l)) :
  forall t Γ T, rtype kn nb t -> Σ ;;; Γ |- t : T ->
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
         (∀ X ∈ interp g v γ T, X ∈ 𝕍 n) ->
         cur g v t γ (fun _ => ∅) ∈ interp g v γ t ∧ dsmall g v n t γ).
Proof.
  induction t; intros Γ T; cbn [rtype]; try discriminate.
  - intros hr ht. apply andb_prop in hr as [_ hr2].
    destruct (prod_inv _ _ _ _ _ _ _ ht) as [hA [hB [hT]]].
    destruct (hsnd _ _ _ hA) as [_ [hAs]]. destruct (hsnd _ _ _ hB) as [_ [hBs]].
    destruct (IHt2 _ _ hr2 hB) as [IH].
    destruct (Sort.is_propositional sB) eqn:hs2.
    { (* A product into a proposition: its one value is [∅]. *)
      constructor. intros v γ hv hγ _. cbn [cur dsmall]. rw hs2. split; [|exact ttS].
      cbn. rw hs2. apply empty_in_propPi. intros a ha.
      assert (hsat : sat_ctx g v (scons a γ) (Γ ,, vass na sA t1))
        by (cbn; split; [exact hγ|split; [exact ha|exact ttS]]).
      pose proof (hBs v _ hv hsat) as hP. rw interp_tSort interp_sort_prop in hP; [exact hs2|].
      assert (hn : forall X, X ∈ interp g v (scons a γ) (tSort sB) -> X ∈ 𝕍 n).
      { intros X hX. rw interp_tSort interp_sort_prop in hX; [exact hs2|].
        apply sub_oneS_in_univ. apply ZFinpower in hX. exact hX. }
      have hc := fstS (IH v _ hv hsat hn).

      exact (transpS (fun x => x ∈ _) (in_prop_empty _ _ hP hc) hc). }
    constructor. intros v γ hv hγ hTn.
    set (m := lvl v (Sort.sort_of_product sA sB)).
    have hsop : interp_sort v (Sort.sort_of_product sA sB) = 𝕍 m.
    { apply interp_sort_relevant'. now rw sort_of_product_propositional. }
    pose proof (hAs v γ hv hγ) as hA'. rw interp_tSort in hA'.
    have hAm := lvl_product_dom v sA sB _ hs2 hA'.
    assert (hAn : interp g v γ t1 ∈ 𝕍 n).
    { apply hTn. refine (transpS (fun X => _ ∈ X) (sym (hT v γ hv hγ)) _). rw hsop. exact hAm. }
    assert (hsat : forall a, a ∈ interp g v γ t1 -> sat_ctx g v (scons a γ) (Γ ,, vass na sA t1)).
    { intros a ha. cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
    assert (hBm : ∀ a ∈ interp g v γ t1, interp g v (scons a γ) t2 ∈ 𝕍 m).
    { intros a ha. pose proof (hBs v _ hv (hsat a ha)) as h. rw interp_tSort in h.
      exact (lvl_product_cod v sA sB _ hs2 h). }
    assert (hIH : ∀ a ∈ interp g v γ t1,
              cur g v t2 (scons a γ) (fun _ => ∅) ∈ interp g v (scons a γ) t2 ∧
              dsmall g v n t2 (scons a γ)).
    { intros a ha. apply (IH v _ hv (hsat a ha)). intros X hX. rw interp_tSort in hX.
      apply hTn. refine (transpS (fun Y => _ ∈ Y) (sym (hT v γ hv hγ)) _). rw hsop.
      exact (lvl_product_cod v sA sB _ hs2 hX). }
    split.
    + rw interp_prod_rel; [exact hs2|]. cbn [cur]. rw hs2.
      apply lam_in_pi; [exact hBm|]. intros a ha. exact (fstS (hIH a ha)).
    + cbn [dsmall]. rw hs2. split; [exact hAn|]. intros a ha. exact (sndS (hIH a ha)).
  - intros hr _. apply andb_prop in hr as [hk hj]. constructor. intros v γ _ _ _. cbn [cur dsmall].
    split; [|exact ttS]. apply hbot; [now apply eqb_eq|now apply Nat.ltb_lt].
Qed.

End Inv.

(** ** Telescopes whose types satisfy a property of the type and its
    environment *)

Section TallD.
Context (g : genv) (v : valuation).

Fixpoint tallD (Q : term -> (nat -> ZFSet) -> SProp) (T : list context_decl) (γ : nat -> ZFSet) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => tallD Q T (scons (interp g v γ b) γ)
    | None => Q d.(decl_type) γ ∧ (∀ a ∈ interp g v γ d.(decl_type), tallD Q T (scons a γ))
    end
  end.

Lemma tallD_app Q T1 T2 γ :
  tallD Q T1 γ -> (forall bs, tsat g v T1 γ bs -> tallD Q T2 (tenv g v T1 γ bs)) ->
  tallD Q (T1 ++ T2) γ.
Proof.
  induction T1 as [|[na [b|] ty s] T1 IH] in γ |- *; cbn.
  - intros _ h. exact (h [] ttS).
  - intros h1 h2. exact (IH _ h1 h2).
  - intros [hq h1] h2. split; [exact hq|]. intros a ha.
    apply (IH _ (h1 a ha)). intros bs hbs. apply (h2 (a :: bs)). cbn.
    split; [exact ha|exact hbs].
Qed.

Lemma tallD_tsmall n Q T γ :
  (forall t E, Q t E -> interp g v E t ∈ 𝕍 n) -> tallD Q T γ -> tsmall g v n T γ.
Proof.
  intros hQ. induction T as [|[na [b|] ty s] T IH] in γ |- *; cbn; [intros h; exact h|apply IH|].
  intros [h1 h2]. split; [exact (hQ _ _ h1)|]. intros a ha. exact (IH _ (h2 a ha)).
Qed.

End TallD.

Section SortsCtxD.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).

Lemma sorts_ctx_tallD (Q : term -> (nat -> ZFSet) -> SProp) Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v, satisfies v (global_ext_constraints Σ) ->
  (forall Γ' t s, Σ ;;; Γ' |- t : tSort s -> In s us ->
     forall E, sat_ctx g v E Γ' -> Q t E) ->
  forall γ, sat_ctx g v γ Γ -> tallD g v Q (List.rev Δ) γ.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev].
  - intros _ v _ _ γ _. exact ttS.
  - intros [hΔ _] v hv hq γ hγ. apply tallD_app; [exact (IH _ hΔ v hv hq γ hγ)|].
    intros bs _. cbn. exact ttS.
  - destruct us as [|u us]; [intros []|].
    intros [hΔ [hj e]] v hv hq γ hγ.
    apply tallD_app; [exact (IH _ hΔ v hv (fun Γ' t s ht hs => hq Γ' t s ht (or_intror hs)) γ hγ)|].
    intros bs hbs. cbn. split; [|intros a _; exact ttS].
    set (E := tenv g v (List.rev Δ) γ bs).
    assert (hsh : sat_ctx g v (fun n => E (#|Δ| + n)) Γ).
    { apply (sat_ctx_ext g v Γ γ); [|exact hγ]. intros i. apply sym. unfold E.
      have e' := tenv_shift g v (List.rev Δ) γ bs i. rw List.length_rev in e'. exact e'. }
    have hsat := sorts_ctx_sat Σ g hsnd Γ Δ us hΔ v E hv hsh (tsat_sat_ass g v Δ γ bs hbs).
    destruct (lift_sort hj) as [hty _].
    exact (hq _ _ s hty (or_introl (eq_sym e)) E hsat).
Qed.

End SortsCtxD.

(** ** The recursive arguments among a constructor's arguments *)

Definition precs (recs : list nat) : nat -> bool := fun i => existsb (Nat.eqb i) recs.

Lemma precs_noccur recs t b :
  forallb (fun i => noccur_between i 1 t && option_default (noccur_between i 1) b true) recs ->
  (forall k, precs recs k -> noccur_between k 1 t) /\
  (forall k, precs recs k -> option_default (noccur_between k 1) b true).
Proof.
  intros h. split; intros k hk; unfold precs in hk; apply existsb_exists in hk as [i [hi e]];
    apply Nat.eqb_eq in e; subst i; eapply forallb_forall in h; try exact hi; now rtoProp.
Qed.

Lemma precs_map_S recs i : precs (map S recs) (S i) = precs recs i.
Proof.
  unfold precs. induction recs as [|r recs IH]; cbn; [reflexivity|]. now rw IH.
Qed.

Lemma agree_scons_same recs a a' γ γ' :
  a ≡ a' -> (forall i, precs recs i = false -> γ i ≡ γ' i) ->
  forall i, precs (map S recs) i = false -> scons a γ i ≡ scons a' γ' i.
Proof. intros ea h [|i] hi; [exact ea|]. apply h. now rw precs_map_S in hi. Qed.

Lemma agree_scons_rec recs a a' γ γ' :
  (forall i, precs recs i = false -> γ i ≡ γ' i) ->
  forall i, precs (0 :: map S recs) i = false -> scons a γ i ≡ scons a' γ' i.
Proof.
  intros h [|i] hi; [discriminate|]. apply h. unfold precs in hi |- *. cbn in hi.
  change (precs (map S recs) (S i) = false) in hi. now rw precs_map_S in hi.
Qed.

Lemma rec_args_cons kn mdecl recs k d T :
  rec_args_strong kn mdecl recs k (d :: T) ->
  (forall j, precs recs j -> noccur_between j 1 d.(decl_type)) /\
  (forall j, precs recs j -> option_default (noccur_between j 1) d.(decl_body) true) /\
  (match d.(decl_body) with
   | None => no_ind_occ kn d.(decl_type) = false -> rec_concl_strong kn mdecl k d.(decl_type)
   | Some _ => True end) /\
  rec_args_strong kn mdecl
    (match d.(decl_body) with
     | None => if no_ind_occ kn d.(decl_type) then map S recs else 0 :: map S recs
     | Some _ => map S recs end) (S k) T.
Proof.
  cbn. intros h. apply andb_prop in h as [h1 h]. apply andb_prop in h as [h2 h3].
  destruct (precs_noccur _ _ _ h1) as [hn1 hn2]. split; [exact hn1|]. split; [exact hn2|].
  destruct (decl_body d); [split; [exact I|exact h3]|].
  destruct (no_ind_occ kn (decl_type d)); cbn in h2, h3; split; try exact h3.
  - intros e; discriminate.
  - intros _; exact h2.
Qed.

(** The types of the recursive arguments have the expected shape. *)
Definition rtypes (kn : kername) (nb : nat) (T : list context_decl) : Prop :=
  Forall (fun d => d.(decl_body) = None -> no_ind_occ kn d.(decl_type) = false -> rtype kn nb d.(decl_type)) T.

Lemma rec_args_rtypes kn mdecl recs k T :
  rec_args_strong kn mdecl recs k T -> rtypes kn #|mdecl.(ind_bodies)| T.
Proof.
  induction T as [|d T IH] in recs, k |- *; intros h; constructor.
  - destruct (rec_args_cons _ _ _ _ _ _ h) as [_ [_ [h3 _]]].
    intros hb hno. rw hb in h3. exact (rec_concl_rtype _ _ _ _ (h3 hno)).
  - destruct (rec_args_cons _ _ _ _ _ _ h) as [_ [_ [_ h4]]]. exact (IH _ _ h4).
Qed.

Lemma rtype_concl kn nb t :
  rtype kn nb t -> exists ind u l, dconcl t = tInd ind u l /\ inductive_mind ind = kn.
Proof.
  induction t; cbn; try discriminate.
  - intros h. apply andb_prop in h as [_ h]. exact (IHt2 h).
  - intros h. apply andb_prop in h as [h _]. do 3 eexists. split; [reflexivity|]. now apply eqb_eq.
Qed.

Lemma cons_inj (x y : ZFSet) l l' : x :: l ≡ y :: l' -> x ≡ y ∧ l ≡ l'.
Proof. intros e. split; [exact (fequal (hd ∅) e)|exact (fequal (@tl _) e)]. Qed.

(** ** The tree of a value of a recursive block *)

Definition concl_ind (t : term) : nat :=
  match dconcl t with tInd ind _ _ => ind.(inductive_ind) | _ => 0 end.

Section Walks.
Context (kn : kername) (gT : genv) (w : valuation).

(** The values of the arguments, with the recursive ones replaced by the
    constant function, read in [gT]. *)
Fixpoint shadow (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet) : list ZFSet :=
  match T with
  | [] => []
  | d :: T =>
    match d.(decl_body) with
    | Some b => shadow T (scons (interp gT w γ b) γ) bs
    | None =>
      let a := if no_ind_occ kn d.(decl_type) then hd ∅ bs
               else cur gT w d.(decl_type) γ (fun _ => ∅) in
      a :: shadow T (scons a γ) (tl bs)
    end
  end.

(** The values of the arguments, the recursive ones given by their values
    at the tuples of their domains. *)
Fixpoint merge (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet)
    (h : nat -> ZFSet -> ZFSet) (q : nat) : list ZFSet :=
  match T with
  | [] => []
  | d :: T =>
    match d.(decl_body) with
    | Some b => merge T (scons (interp gT w γ b) γ) bs h (S q)
    | None =>
      (if no_ind_occ kn d.(decl_type) then hd ∅ bs else cur gT w d.(decl_type) γ (h q))
        :: merge T (scons (hd ∅ bs) γ) (tl bs) h (S q)
    end
  end.

(** The tuples of the domains of the [p]-th argument, if recursive. *)
Fixpoint domw (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet) (q p : nat) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T =>
    match d.(decl_body) with
    | Some b => if p =? q then ∅ else domw T (scons (interp gT w γ b) γ) bs (S q) p
    | None =>
      if p =? q then (if no_ind_occ kn d.(decl_type) then ∅ else dset gT w d.(decl_type) γ)
      else domw T (scons (hd ∅ bs) γ) (tl bs) (S q) p
    end
  end.

End Walks.

(** The values of the [p]-th argument at the tuples of its domains. *)
Fixpoint hact (T : list context_decl) (bs : list ZFSet) (q p : nat) (e : ZFSet) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T =>
    match d.(decl_body) with
    | Some _ => hact T bs (S q) p e
    | None => if p =? q then unc d.(decl_type) (hd ∅ bs) e else hact T (tl bs) (S q) p e
    end
  end.

(** The type of the block the values of the [p]-th argument are in. *)
Fixpoint cbw (T : list context_decl) (q p : nat) : nat :=
  match T with
  | [] => 0
  | d :: T => if p =? q then concl_ind d.(decl_type) else cbw T (S q) p
  end.

Section WalkLemmas.
Context (kn : kername) (gT : genv) (w : valuation).

Lemma domw_range T γ bs q p e : e ∈ domw kn gT w T γ bs q p -> q <= p.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; cbn; [intros h; destruct (ZFinempty _ h)|].
  destruct (decl_body d); destruct (Nat.eqb_spec p q); try lia; intros h; have := IH _ _ _ h; lia.
Qed.

Lemma merge_hext T γ bs h h' q :
  (forall p e, q <= p -> h p e ≡ h' p e) -> merge kn gT w T γ bs h q ≡ merge kn gT w T γ bs h' q.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros he; cbn; [reflexivity|].
  destruct (decl_body d); [apply IH; intros p e hp; apply he; lia|].
  refine (fequal2 (fun x y => x :: y) _ (IH (scons (hd ∅ bs) γ) (tl bs) (S q) (fun p e hp => he p e ltac:(lia)))).
  destruct no_ind_occ; [reflexivity|]. apply cur_ext_all. intros e. apply he. lia.
Qed.

Lemma merge_ext T γ bs h h' q :
  (forall p e, e ∈ domw kn gT w T γ bs q p -> h p e ≡ h' p e) ->
  merge kn gT w T γ bs h q ≡ merge kn gT w T γ bs h' q.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros he; cbn; [reflexivity|].
  destruct (decl_body d) eqn:hb.
  - apply IH. intros p e hp. apply he. cbn. rw hb. destruct (Nat.eqb_spec p q); [|exact hp].
    have := domw_range _ _ _ _ _ _ hp. lia.
  - refine (fequal2 (fun x y => x :: y) _ _).
    + destruct (no_ind_occ kn (decl_type d)) eqn:hno; [reflexivity|]. apply cur_ext.
      intros e he'. apply he. cbn. rw hb Nat.eqb_refl hno. exact he'.
    + apply IH. intros p e hp. apply he. cbn. rw hb. destruct (Nat.eqb_spec p q); [|exact hp].
      have := domw_range _ _ _ _ _ _ hp. lia.
Qed.

Lemma merge_length T γ bs h q : #|merge kn gT w T γ bs h q| = context_assumptions T.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; cbn; [reflexivity|].
  destruct (decl_body d); cbn; [apply IH|]. now rw IH.
Qed.

Lemma shadow_length T γ bs : #|shadow kn gT w T γ bs| = context_assumptions T.
Proof.
  induction T as [|d T IH] in γ, bs |- *; cbn; [reflexivity|].
  destruct (decl_body d); cbn; [apply IH|]. now rw IH.
Qed.

(** What the typing of a constructor's arguments says of their types, read
    in [gT]. *)
Definition QT (n nb : nat) (t : term) (E : nat -> ZFSet) : SProp :=
  interp gT w E t ∈ 𝕍 n ∧
  (rtype kn nb t -> cur gT w t E (fun _ => ∅) ∈ interp gT w E t ∧ dsmall gT w n t E).

Lemma domw_small n nb T γ bs q p :
  rtypes kn nb T -> tallD gT w (QT n nb) T γ -> tsat gT w T γ bs ->
  domw kn gT w T γ bs q p ∈ 𝕍 n.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros hr ht hs; cbn; [apply empty_in_univ|].
  inversion hr as [|? ? hd hr']; subst. cbn in ht, hs.
  destruct (decl_body d) eqn:hb.
  - destruct (p =? q); [apply empty_in_univ|]. exact (IH _ _ _ hr' ht hs).
  - destruct (p =? q).
    + destruct (no_ind_occ kn (decl_type d)) eqn:hno; [apply empty_in_univ|].
      apply dset_in_univ. exact (sndS (sndS (fstS ht) (hd eq_refl eq_refl))).
    + destruct ht as [_ ht]. destruct hs as [ha hs]. exact (IH _ _ _ hr' (ht _ ha) hs).
Qed.

Lemma merge_small n nb T γ bs h q :
  rtypes kn nb T -> tallD gT w (QT n nb) T γ -> tsat gT w T γ bs ->
  (forall p e, e ∈ domw kn gT w T γ bs q p -> h p e ∈ 𝕍 n) ->
  all_in (fun x => x ∈ 𝕍 n) (merge kn gT w T γ bs h q).
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros hr ht hs hh; cbn; [exact ttS|].
  inversion hr as [|? ? hd hr']; subst. cbn in ht, hs.
  destruct (decl_body d) eqn:hb.
  - apply (IH _ _ _ hr' ht hs). intros p e he. apply hh. cbn. rw hb.
    destruct (Nat.eqb_spec p q); [|exact he]. have := domw_range _ _ _ _ _ _ he. lia.
  - destruct ht as [hq ht]. destruct hs as [ha hs]. split.
    + destruct (no_ind_occ kn (decl_type d)) eqn:hno.
      * exact (ZFuniv_trans _ _ _ ha (fstS hq)).
      * apply cur_in_univ; [exact (sndS (sndS hq (hd eq_refl eq_refl)))|].
        intros e he. apply hh. cbn. rw hb Nat.eqb_refl hno. exact he.
    + apply (IH _ _ _ hr' (ht _ ha) hs). intros p e he. apply hh. cbn. rw hb.
      destruct (Nat.eqb_spec p q); [|exact he]. have := domw_range _ _ _ _ _ _ he. lia.
Qed.

Context (hTbot : forall v γ ind u l x, inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅).

Lemma merge_inj nb T γ bs1 bs2 h h' q :
  rtypes kn nb T -> tsat gT w T γ bs1 -> tsat gT w T γ bs2 ->
  #|bs1| = context_assumptions T -> #|bs2| = context_assumptions T ->
  merge kn gT w T γ bs1 h q ≡ merge kn gT w T γ bs2 h' q ->
  bs1 ≡ bs2 ∧ (forall p e, e ∈ domw kn gT w T γ bs1 q p -> h p e ≡ h' p e).
Proof.
  induction T as [|d T IH] in γ, bs1, bs2, q |- *; intros hr hs1 hs2 hl1 hl2 e; cbn in *.
  - destruct bs1, bs2; try discriminate. split; [reflexivity|]. intros p x hx. destruct (ZFinempty _ hx).
  - inversion hr as [|? ? hd hr']; subst.
    destruct (decl_body d) eqn:hb.
    + destruct (IH _ _ _ _ hr' hs1 hs2 hl1 hl2 e) as [h1 h2]. split; [exact h1|].
      intros p x hx. destruct (Nat.eqb_spec p q); [destruct (ZFinempty _ hx)|]. exact (h2 _ _ hx).
    + destruct bs1 as [|a1 bs1]; [discriminate|]. destruct bs2 as [|a2 bs2]; [discriminate|].
      cbn in hs1, hs2, hl1, hl2, e. destruct hs1 as [ha1 hs1]. destruct hs2 as [ha2 hs2].
      destruct (cons_inj _ _ _ _ e) as [eh et].
      destruct (no_ind_occ kn (decl_type d)) eqn:hno.
      * destruct eh. destruct (IH _ _ _ _ hr' hs1 hs2 ltac:(lia) ltac:(lia) et) as [h1 h2].
        split; [exact (fequal2 (fun x y => x :: y) (eqS_refl a1) h1)|].
        intros p x hx. destruct (Nat.eqb_spec p q); [destruct (ZFinempty _ hx)|]. exact (h2 _ _ hx).
      * have hrt := hd eq_refl eq_refl.
        assert (e12 : a1 ≡ a2).
        { apply (rshape_unique _ _ _ _ _ _ (rtype_rshape _ _ _ hrt) ha1 ha2).
          intros x y _ hy. destruct (rtype_concl _ _ _ hrt) as [ind [u [l [el hk]]]].
          rw el in hy. exact (hTbot _ _ _ _ _ _ hk hy). }
        destruct e12. destruct (IH _ _ _ _ hr' hs1 hs2 ltac:(lia) ltac:(lia) et) as [h1 h2].
        split; [exact (fequal2 (fun x y => x :: y) (eqS_refl a1) h1)|].
        intros p x hx. destruct (Nat.eqb_spec p q); [|exact (h2 _ _ hx)]. subst p.
        refine (trans (sym (unc_cur _ _ _ _ (h q) _ hx)) _).
        refine (trans (fequal (fun f => unc (decl_type d) f x) eh) _).
        exact (unc_cur _ _ _ _ _ _ hx).
Qed.

End WalkLemmas.

(** ** Taking a value of a recursive block apart *)

Section Decomp.
Context (kn : kername) (mdecl : mutual_inductive_body) (g0 gT : genv) (w : valuation)
  (pv : list ZFSet) (R : vfam).
Context (hc : forall c u v, g0.(g_const) c u v ≡ gT.(g_const) c u v).
Context (hag : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT).
Context (hpv : #|pv| = context_assumptions mdecl.(ind_params)).
Context (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).

(** The valuation the recursive occurrences of the block are read at. *)
Definition wabs : valuation := subst_instance_valuation (abstract_ind_instance mdecl) w.

(** A value of the [j]-th type of the block, at the same parameters. *)
Definition Child (j : nat) (y : ZFSet) : SProp :=
  exS (list ZFSet) (fun args => R wabs j args y ∧ firstn mdecl.(ind_npars) args ≡ pv).

Lemma map_interp_lift0 g v k γ l :
  map (interp g v γ) (map (lift0 k) l) ≡ map (interp g v (fun i => γ (k + i))) l.
Proof.
  induction l as [|t l IH]; [reflexivity|]. cbn.
  exact (fequal2 (fun x y => x :: y) (interp_lift0 _ _ _ _ _) IH).
Qed.

Lemma rec_child k ty γ f e :
  rec_concl_strong kn mdecl k ty -> f ∈ interp (gV g0 kn mdecl R) w γ ty ->
  e ∈ dset (gV g0 kn mdecl R) w ty γ ->
  (forall i, γ (k + i) ≡ penv (gV g0 kn mdecl R) w mdecl pv i) ->
  Child (concl_ind ty) (unc ty f e).
Proof.
  induction ty in k, γ, f, e |- *; cbn [rec_concl_strong]; try discriminate.
  - intros hok hf he hγ.
    apply andb_prop in hok as [_ hB].
    destruct (Sort.is_propositional sB) eqn:hs2; [cbn in he; rw hs2 in he; destruct (ZFinempty _ he)|].
    rw interp_prod_rel in hf; [exact hs2|].
    apply (in_dset_prod _ _ _ _ _ _ _ _ _ hs2) in he. destruct he as [a [ha [e' [he' ee]]]]. destruct (sym ee).
    cbn [unc].
    refine (transp2S (fun x y => Child _ (unc ty2 (app f x) y)) (sym (pfst_pair a e')) (sym (psnd_pair a e')) _).
    exact (IHty2 (S k) (scons a γ) (app f a) e' hB (app_in_pi _ _ _ _ _ hf ha) he' (fun i => hγ i)).
  - intros hok hf _ hγ. cbn [unc].
    apply andb_prop in hok as [hok hpar]. apply andb_prop in hok as [hok _].
    apply andb_prop in hok as [hok hu]. apply andb_prop in hok as [hk _].
    apply eqb_eq in hu. subst ui.
    cbn in hf. rw hk in hf. apply ZFincomp in hf. destruct hf as [_ hR].
    exists (map (interp (gV g0 kn mdecl R) w γ) args). split; [exact hR|].
    rw hnp firstn_map (eqb_eq _ _ hpar).
    rw -(Nat.add_0_r k) to_extended_list_k_lift.
    refine (trans (map_interp_lift0 _ _ _ _ _) _).
    refine (trans (map_interp_ext _ _ _ _ _ hγ) _).
    apply (to_extended_list_sem _ w w _ junk pv); [exact hpv|]. intros i _. reflexivity.
Qed.

Lemma decomp n T : forall recs q γa γs bs,
  rec_args_strong kn mdecl recs q T ->
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) T ->
  (forall i, precs recs i = false -> γa i ≡ γs i) ->
  (forall i, γa (q + i) ≡ penv (gV g0 kn mdecl R) w mdecl pv i) ->
  tsat (gV g0 kn mdecl R) w T γa bs -> #|bs| = context_assumptions T ->
  tallD gT w (QT kn gT w n #|mdecl.(ind_bodies)|) T γs ->
  tsat gT w T γs (shadow kn gT w T γs bs) ∧
  merge kn gT w T γs (shadow kn gT w T γs bs) (hact T bs q) q ≡ bs ∧
  (forall p e, e ∈ domw kn gT w T γs (shadow kn gT w T γs bs) q p ->
     Child (cbw T q p) (hact T bs q p e)).
Proof.
  assert (hgc : forall t E, no_ind_occ kn t ->
    interp (gV g0 kn mdecl R) w E t ≡ interp gT w E t).
  { intros t E h. exact (interp_genv_noocc (gV g0 kn mdecl R) gT w t E kn hc hag h). }
  induction T as [|d T IH]; intros recs q γa γs bs hok hlets hagr hpar hsat hlen htl.
  - destruct bs; [|discriminate]. cbn. split; [exact ttS|]. split; [reflexivity|].
    intros p e he. destruct (ZFinempty _ he).
  - destruct (rec_args_cons _ _ _ _ _ _ hok) as [hn1 [hn2 [hrc hok']]].
    inversion hlets as [|? ? hlet hlets']; subst.
    destruct d as [na [b|] ty sd]; cbn in hn1, hn2, hrc, hok', hlet, hsat, hlen, htl |- *.
    + assert (eb : interp (gV g0 kn mdecl R) w γa b ≡ interp gT w γs b).
      { refine (trans (hgc _ _ hlet) _). apply (interp_noccur _ _ _ (precs recs)); [exact hn2|exact hagr]. }
      destruct (IH (map S recs) (S q) _ _ bs hok' hlets' (agree_scons_same _ _ _ _ _ eb hagr)
                  (fun i => hpar i) hsat hlen htl) as [h1 [h2 h3]].
      split; [exact h1|]. split; [exact h2|].
      intros p e he. destruct (Nat.eqb_spec p q) as [->|hne]; [destruct (ZFinempty _ he)|]. exact (h3 p e he).
    + destruct (no_ind_occ kn ty) eqn:hno.
      * destruct bs as [|a bs]; [discriminate|]. cbn in hsat, hlen |- *.
        destruct hsat as [ha hsat]. destruct htl as [hq htl].
        assert (ea : interp (gV g0 kn mdecl R) w γa ty ≡ interp gT w γs ty).
        { refine (trans (hgc _ _ hno) _). apply (interp_noccur _ _ _ (precs recs)); [exact hn1|exact hagr]. }
        have ha' := transpS (fun X => a ∈ X) ea ha.
        destruct (IH (map S recs) (S q) (scons a γa) (scons a γs) bs hok' hlets'
                    (agree_scons_same _ _ _ _ _ (eqS_refl a) hagr) (fun i => hpar i) hsat ltac:(lia)
                    (htl a ha')) as [h1 [h2 h3]].
        split; [split; [exact ha'|exact h1]|]. split.
        -- refine (fequal2 (fun x y => x :: y) (eqS_refl a) (trans _ h2)).
           apply merge_hext. intros p e hp. cbn. destruct (Nat.eqb_spec p q); [lia|reflexivity].
        -- intros p e he. destruct (Nat.eqb_spec p q) as [->|hne]; [destruct (ZFinempty _ he)|].
           exact (h3 p e he).
      * have hrok := hrc eq_refl. have hrt := rec_concl_rtype _ _ _ _ hrok.
        destruct bs as [|f bs]; [discriminate|]. cbn in hsat, hlen |- *.
        destruct hsat as [hf hsat]. destruct htl as [hq htl].
        destruct (sndS hq hrt) as [hcn _].
        destruct (IH (0 :: map S recs) (S q) (scons f γa) (scons (cur gT w ty γs (fun _ => ∅)) γs) bs
                    hok' hlets' (agree_scons_rec _ _ _ _ _ hagr) (fun i => hpar i) hsat ltac:(lia)
                    (htl _ hcn)) as [h1 [h2 h3]].
        assert (hdag : dagree gT (gV g0 kn mdecl R) w ty γs γa).
        { apply (dagree_of _ _ _ kn _ (precs recs)).
          - intros c u v. exact (sym (hc c u v)).
          - exact (genv_agree_sym _ _ _ hag).
          - exact (rtype_dom_noocc _ _ _ hrt).
          - exact hn1.
          - intros i hi. exact (sym (hagr i hi)). }
        split; [split; [exact hcn|exact h1]|]. split.
        -- refine (fequal2 (fun x y => x :: y) _ (trans _ h2)).
           ++ refine (trans (cur_ext_all _ _ _ _ _ (unc ty f) _) _).
              { intros e. cbn. rw Nat.eqb_refl. reflexivity. }
              refine (trans (dagree_cur _ _ _ _ _ _ _ hdag) _).
              exact (cur_unc _ _ _ _ _ (rtype_rshape _ _ _ hrt) hf).
           ++ apply merge_hext. intros p e hp. cbn. destruct (Nat.eqb_spec p q); [lia|reflexivity].
        -- intros p e he. destruct (Nat.eqb_spec p q) as [->|hne]; [|exact (h3 p e he)].
           have he' := transpS (fun X => e ∈ X) (dagree_dset _ _ _ _ _ _ hdag) he.
           exact (rec_child q ty γa f e hrok hf he' hpar).
Qed.

End Decomp.

(** ** The kinds of nodes of a block's trees *)

Lemma domw_bound kn gT w T γ bs q p e : e ∈ domw kn gT w T γ bs q p -> p < q + #|T|.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; cbn; [intros h; destruct (ZFinempty _ h)|].
  destruct (decl_body d); destruct (Nat.eqb_spec p q); try lia; intros h; have := IH _ _ _ h; lia.
Qed.

(** A bound on the number of constructors of each type of a block. *)
Definition kbound (mdecl : mutual_inductive_body) : nat :=
  S (fold_right (fun idecl acc => #|idecl.(ind_ctors)| + acc) 0 mdecl.(ind_bodies)).

Lemma kbound_lt mdecl j idecl :
  nth_error mdecl.(ind_bodies) j = Some idecl -> #|idecl.(ind_ctors)| < kbound mdecl.
Proof.
  unfold kbound. generalize (ind_bodies mdecl) as l. intros l.
  induction l as [|id l IH] in j |- *; [destruct j; discriminate|].
  destruct j as [|j]; cbn; intros h.
  - injection h as ->. lia.
  - specialize (IH j h). cbn in IH. lia.
Qed.

Lemma kind_div mdecl j k : k < kbound mdecl ->
  (j * kbound mdecl + k) / kbound mdecl = j /\ (j * kbound mdecl + k) mod kbound mdecl = k.
Proof.
  intros hk. have hK : kbound mdecl <> 0 by (unfold kbound; lia).
  split.
  - rw Nat.div_add_l; [exact hK|]. rw Nat.div_small; [exact hk|]. lia.
  - rw Nat.add_comm Nat.Div0.mod_add. now apply Nat.mod_small.
Qed.

Lemma kind_eq mdecl c c' :
  c / kbound mdecl = c' / kbound mdecl -> c mod kbound mdecl = c' mod kbound mdecl -> c = c'.
Proof.
  intros e1 e2. have hK : kbound mdecl <> 0 by (unfold kbound; lia).
  rw (Nat.div_mod_eq c (kbound mdecl)) (Nat.div_mod_eq c' (kbound mdecl)) e1 e2. reflexivity.
Qed.

Definition kctor (mdecl : mutual_inductive_body) (c : nat) : option constructor_body :=
  match nth_error mdecl.(ind_bodies) (c / kbound mdecl) with
  | Some idecl => nth_error idecl.(ind_ctors) (c mod kbound mdecl)
  | None => None
  end.

Lemma kctor_spec mdecl c cdecl : kctor mdecl c = Some cdecl ->
  exists idecl, nth_error mdecl.(ind_bodies) (c / kbound mdecl) = Some idecl /\
                nth_error idecl.(ind_ctors) (c mod kbound mdecl) = Some cdecl.
Proof.
  unfold kctor. destruct nth_error as [idecl|]; [|discriminate]. intros h. now exists idecl.
Qed.

Lemma kctor_of mdecl j idecl k cdecl :
  nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  kctor mdecl (j * kbound mdecl + k) = Some cdecl /\ (j * kbound mdecl + k) / kbound mdecl = j /\
  (j * kbound mdecl + k) mod kbound mdecl = k /\ j * kbound mdecl + k < #|mdecl.(ind_bodies)| * kbound mdecl.
Proof.
  intros hj hk.
  have hkl : k < kbound mdecl.
  { have := kbound_lt _ _ _ hj. apply nth_error_Some_length in hk. lia. }
  destruct (kind_div mdecl j k hkl) as [e1 e2].
  split; [unfold kctor; now rw e1 hj e2|]. split; [exact e1|]. split; [exact e2|].
  apply nth_error_Some_length in hj. nia.
Qed.

Section Kinds.
Context (kn : kername) (mdecl : mutual_inductive_body) (gT : genv) (w : valuation) (pv : list ZFSet).

Definition kE0 : nat -> ZFSet := penv gT w mdecl pv.

Definition kNR (c : nat) : ZFSet :=
  match kctor mdecl c with Some cdecl => tset gT w (ctel cdecl) kE0 | None => ∅ end.

Definition knpos (c : nat) : nat :=
  match kctor mdecl c with Some cdecl => #|ctel cdecl| | None => 0 end.

Definition kDom (c p : nat) (nr : ZFSet) : ZFSet :=
  match kctor mdecl c with
  | Some cdecl => domw kn gT w (ctel cdecl) kE0 (dec (context_assumptions (ctel cdecl)) nr) 0 p
  | None => ∅
  end.

Definition kcb (c p : nat) : nat :=
  match kctor mdecl c with Some cdecl => cbw (ctel cdecl) 0 p | None => 0 end.

Definition kmkv (c : nat) (nr : ZFSet) (h : nat -> ZFSet -> ZFSet) : ZFSet :=
  match kctor mdecl c with
  | Some cdecl =>
    ⟨ tag (c mod kbound mdecl) ;
      enc (merge kn gT w (ctel cdecl) kE0 (dec (context_assumptions (ctel cdecl)) nr) h 0) ⟩
  | None => ∅
  end.

Definition kbd (c : nat) : nat := c / kbound mdecl.

Definition knsh : nat := #|mdecl.(ind_bodies)| * kbound mdecl.

(** A family of sets closed under the nodes. *)
Definition kclosed (S : nat -> ZFSet) : SProp :=
  forall c nr h, c < knsh -> nr ∈ kNR c ->
    (forall p d, p < knpos c -> d ∈ kDom c p nr -> h p d ∈ S (kcb c p)) -> kmkv c nr h ∈ S (kbd c).

End Kinds.

(** The values of the arguments of a node in [gT]. *)
Lemma kNR_inv mdecl gT w pv c cdecl nr :
  kctor mdecl c = Some cdecl -> nr ∈ kNR mdecl gT w pv c ->
  exS (list ZFSet) (fun bs => nr ≡ enc bs ∧ #|bs| ≡ context_assumptions (ctel cdecl) ∧
    dec (context_assumptions (ctel cdecl)) nr ≡ bs ∧ tsat gT w (ctel cdecl) (kE0 mdecl gT w pv) bs).
Proof.
  intros hc hnr. unfold kNR in hnr. rw hc in hnr. apply in_tset in hnr.
  destruct hnr as [bs [e [hl hs]]]. apply (eqS_nat_elim _ _ _ hl). intros hl'.
  exists bs. split; [exact e|]. split; [exact hl|]. split; [|exact hs].
  refine (trans (fequal _ e) _). rw -hl'. apply dec_enc.
Qed.

Section KindsBound.
Context (kn : kername) (mdecl : mutual_inductive_body) (gT : genv) (w : valuation) (pv : list ZFSet) (n : nat).
Context (hTbot : forall v γ ind u l x, inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅).
Context (hrt : forall c cdecl, kctor mdecl c = Some cdecl -> rtypes kn #|mdecl.(ind_bodies)| (ctel cdecl)).
Context (htall : forall c cdecl, kctor mdecl c = Some cdecl ->
  tallD gT w (QT kn gT w n #|mdecl.(ind_bodies)|) (ctel cdecl) (kE0 mdecl gT w pv)).

Lemma kbound_exists :
  exS (nat -> ZFSet) (fun S => (forall j, S j ∈ 𝕍 n) ∧ kclosed kn mdecl gT w pv S).
Proof.
  apply (W_bound n (knsh mdecl) (kbd mdecl) (kNR mdecl gT w pv) (knpos mdecl) (kcb mdecl)
           (kDom kn mdecl gT w pv) (kmkv kn mdecl gT w pv)).
  - intros c _. unfold kNR. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|apply empty_in_univ].
    apply tset_in_univ. apply (tallD_tsmall _ _ n (QT kn gT w n #|mdecl.(ind_bodies)|)); [|exact (htall _ _ hc)].
    intros t E h. exact (fstS h).
  - intros c p nr _ _ hnr. unfold kDom. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|apply empty_in_univ].
    destruct (kNR_inv _ _ _ _ _ _ _ hc hnr) as [bs [_ [_ [ed hs]]]].
    refine (transpS (fun l => domw kn gT w _ _ l 0 p ∈ 𝕍 n) (sym ed) _).
    exact (domw_small kn gT w n _ _ _ _ _ _ (hrt _ _ hc) (htall _ _ hc) hs).
  - intros c nr h h' he. unfold kmkv. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|reflexivity].
    apply fequal, fequal. apply merge_ext. intros p e hp. apply he; [|unfold kDom; rw hc; exact hp].
    unfold knpos. rw hc. have := domw_bound _ _ _ _ _ _ _ _ _ hp. lia.
  - intros c nr h _ hnr hh. unfold kmkv. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|apply empty_in_univ].
    destruct (kNR_inv _ _ _ _ _ _ _ hc hnr) as [bs [_ [_ [ed hs]]]].
    apply setMkPair_sorting; [apply tag_in_univ|]. apply enc_in_univ.
    refine (transpS (fun l => all_in _ (merge kn gT w _ _ l h 0)) (sym ed) _).
    apply (merge_small kn gT w n _ _ _ _ _ _ (hrt _ _ hc) (htall _ _ hc) hs).
    intros p e he. apply hh; [|unfold kDom; rw hc; exact (transpS (fun l => e ∈ domw kn gT w _ _ l 0 p) (sym ed) he)].
    unfold knpos. rw hc. have := domw_bound _ _ _ _ _ _ _ _ _ he. lia.
  - intros c c' nr nr' h h' _ _ hbd hnr hnr' e. unfold kmkv in e.
    destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|unfold kNR in hnr; rw hc in hnr; destruct (ZFinempty _ hnr)].
    destruct (kctor mdecl c') as [cdecl'|] eqn:hc'; [|unfold kNR in hnr'; rw hc' in hnr'; destruct (ZFinempty _ hnr')].
    destruct (pair_inj _ _ _ _ e) as [et eb].
    apply (eqS_nat_elim _ _ _ (tag_inj _ _ et)). intros hm.
    have ecc := kind_eq _ _ _ hbd hm. subst c'. rw hc in hc'. injection hc' as <-.
    destruct (kNR_inv _ _ _ _ _ _ _ hc hnr) as [bs1 [e1 [hl1 [ed1 hs1]]]].
    destruct (kNR_inv _ _ _ _ _ _ _ hc hnr') as [bs2 [e2 [hl2 [ed2 hs2]]]].
    apply (eqS_nat_elim _ _ _ hl1). clear hl1. intros hl1.
    apply (eqS_nat_elim _ _ _ hl2). clear hl2. intros hl2.
    have em := enc_inj _ _ (eq_trans (merge_length _ _ _ _ _ _ _ _) (eq_sym (merge_length _ _ _ _ _ _ _ _))) eb.
    have em' := trans (trans (fequal (fun l => merge kn gT w _ _ l h 0) (sym ed1)) em)
                      (fequal (fun l => merge kn gT w _ _ l h' 0) ed2).
    destruct (merge_inj kn gT w hTbot _ _ _ _ _ _ _ _ (hrt _ _ hc) hs1 hs2 hl1 hl2 em') as [eb12 eh].
    split; [reflexivity|]. split; [exact (trans e1 (trans (fequal enc eb12) (sym e2)))|].
    intros p d _ hd. unfold kDom in hd. rw hc in hd. apply eh.
    exact (transpS (fun l => d ∈ domw kn gT w _ _ l 0 p) ed1 hd).
Qed.

End KindsBound.

(** ** The values of a recursive block are in every family closed under the
    nodes *)

Section KindIn.
Context (kn : kername) (mdecl : mutual_inductive_body) (g0 gT : genv) (w : valuation)
  (pv : list ZFSet) (n : nat) (R : vfam).
Context (hc : forall c u v, g0.(g_const) c u v ≡ gT.(g_const) c u v).
Context (hag : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT).
Context (hpv : #|pv| = context_assumptions mdecl.(ind_params)).
Context (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
Context (hpen : forall i, penv (gV g0 kn mdecl R) w mdecl pv i ≡ kE0 mdecl gT w pv i).
Context (hrel : forall c cdecl, kctor mdecl c = Some cdecl ->
  rec_args_strong kn mdecl [] 0 (ctel cdecl) /\
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (ctel cdecl)).
Context (hrelv : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false).
Context (htall : forall c cdecl, kctor mdecl c = Some cdecl ->
  tallD gT w (QT kn gT w n #|mdecl.(ind_bodies)|) (ctel cdecl) (kE0 mdecl gT w pv)).

Lemma kind_in S j idecl args x :
  kclosed kn mdecl gT w pv S ->
  (forall j' y, Child mdecl w pv R j' y -> y ∈ S j') ->
  nth_error mdecl.(ind_bodies) j = Some idecl ->
  firstn mdecl.(ind_npars) args ≡ pv ->
  x ∈ ind_sem_v (gV g0 kn mdecl R) mdecl idecl w args -> x ∈ S j.
Proof.
  intros hS hch hj hpv' hx. apply in_ind_sem_v in hx. destruct hx as [k [bs [ex hfit]]].
  unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
  destruct hfit as [hl [hs _]].
  destruct (kctor_of _ _ _ _ _ hj hk) as [hkc [ediv [emod hlt]]].
  set (c := j * kbound mdecl + k) in *.
  have hs' := transpS (fun p => tsat (gV g0 kn mdecl R) w (ctel cdecl) (penv (gV g0 kn mdecl R) w mdecl p) bs)
                hpv' hs.
  apply (eqS_nat_elim _ _ _ hl). intros hl'.
  destruct (hrel _ _ hkc) as [hok hlets].
  have hl'' : #|bs| = context_assumptions (ctel cdecl) by (unfold ctel; rw context_assumptions_rev; exact hl').
  destruct (decomp kn mdecl g0 gT w pv R hc hag hpv hnp n (ctel cdecl) [] 0
              (penv (gV g0 kn mdecl R) w mdecl pv) (kE0 mdecl gT w pv) bs hok hlets
              (fun i _ => hpen i) (fun i => eqS_refl _) hs' hl'' (htall _ _ hkc)) as [h1 [h2 h3]].
  set (sh := shadow kn gT w (ctel cdecl) (kE0 mdecl gT w pv) bs) in *.
  have hshl := shadow_length kn gT w (ctel cdecl) (kE0 mdecl gT w pv) bs. fold sh in hshl.
  assert (hnr : enc sh ∈ kNR mdecl gT w pv c).
  { unfold kNR. rw hkc. apply in_tset. exists sh. split; [reflexivity|]. split; [rw hshl; reflexivity|].
    exact h1. }
  assert (hdec : dec (context_assumptions (ctel cdecl)) (enc sh) ≡ sh).
  { rw -hshl. apply dec_enc. }
  have hcl := hS c (enc sh) (hact (ctel cdecl) bs 0) hlt hnr.
  unfold kmkv, kbd, knpos, kDom, kcb in hcl. rw hkc ediv emod in hcl.
  refine (transpS (fun y => y ∈ S j) (sym ex) _).
  unfold ctor_val. rw (hrelv _ _ hj).
  refine (transpS (fun l => ⟨ tag k ; enc l ⟩ ∈ S j) h2 _).
  refine (transpS (fun l => ⟨ tag k ; enc (merge kn gT w (ctel cdecl) (kE0 mdecl gT w pv) l _ 0) ⟩ ∈ S j) hdec _).
  apply hcl. intros p d _ hd. apply hch. apply h3.
  exact (transpS (fun l => d ∈ domw kn gT w _ _ l 0 p) hdec hd).
Qed.

End KindIn.

Section LfpBound.
Context (kn : kername) (mdecl : mutual_inductive_body) (g0 gT : genv) (nlvl : valuation -> nat).
Context (hg0 : genv_ok g0).
Context (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
Context (hpar : forall R R' w, tagree (gV g0 kn mdecl R) w (gV g0 kn mdecl R') w (ptel mdecl)).
Context (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  postel kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)).
Context (hc : forall c u v, g0.(g_const) c u v ≡ gT.(g_const) c u v).
Context (hag : forall R, genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT).
Context (hparT : forall R w, tagree (gV g0 kn mdecl R) w gT w (ptel mdecl)).
Context (hrel : forall c cdecl, kctor mdecl c = Some cdecl ->
  rec_args_strong kn mdecl [] 0 (ctel cdecl) /\
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (ctel cdecl)).
Context (hrelv : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false).
(** The valuations where the typing of the constructors' arguments is
    known: they agree with their normal form, at which the recursive
    occurrences are read. *)
Context (Gd : valuation -> Prop).
Context (hGd_inv : forall w w', vagree w w' -> Gd w -> Gd w').
Context (hGd_norm : forall w, Gd w -> vagree w (wabs mdecl w)).
Context (htall : forall w pv c cdecl, Gd w -> #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QT kn gT w (nlvl w) #|mdecl.(ind_bodies)|) (ctel cdecl) (kE0 mdecl gT w pv)).

Definition Rgood : vfam :=
  fun w j args x => block_lfp g0 kn mdecl w j args x ∧
    (Gd w -> forall w', vagree w w' -> forall S,
       kclosed kn mdecl gT w' (firstn mdecl.(ind_npars) args) S -> x ∈ S j).

Lemma vagree_trans' w1 w2 w3 : vagree w1 w2 -> vagree w2 w3 -> vagree w1 w3.
Proof. intros [h1 h2] [h3 h4]. split; intros; [now rw h1 h3|now rw h2 h4]. Qed.

Lemma Rgood_inv : vfam_inv Rgood.
Proof.
  intros w w2 hw j args x [hL hS]. split; [exact (block_lfp_inv g0 kn mdecl w w2 hw j args x hL)|].
  intros hG w' hw' S hcl. apply (hS (hGd_inv _ _ (vagree_sym' _ _ hw) hG) w' (vagree_trans' _ _ _ hw hw') S hcl).
Qed.

Lemma Rgood_closed : vfam_le (blockΨ g0 kn mdecl Rgood) Rgood.
Proof.
  intros w j args x hΨ. split.
  - apply (block_lfp_closed g0 kn mdecl hnp hpar hpos).
    refine (blockΨ_mono g0 kn mdecl hnp hpar hpos Rgood _ _ w j args x hΨ).
    intros w0 j0 a0 x0 h. exact (fstS h).
  - intros hG w' hw S hS.
    have hΨ' := blockΨ_inv g0 kn mdecl hg0 Rgood Rgood_inv w w' hw j args x hΨ.
    unfold blockΨ in hΨ'. destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|destruct hΨ'].
    destruct hΨ' as [hle [hp [hx _]]].
    destruct (Nat.leb_spec mdecl.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
    set (pv := firstn mdecl.(ind_npars) args) in *.
    have hpv : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_firstn; lia).
    have hG' := hGd_inv _ _ hw hG.
    have hpT := tsat_agree _ _ _ _ _ _ _ _ (hparT Rgood w') (fun _ => eqS_refl _) hp.
    apply (kind_in kn mdecl g0 gT w' pv (nlvl w') Rgood hc (hag Rgood) hpv hnp
             (penv_agree _ _ _ _ _ _ (hparT Rgood w')) hrel hrelv
             (fun c cdecl hc' => htall w' pv c cdecl hG' hpv hpT hc') S j idecl args x hS); [|exact hj|reflexivity|exact hx].
    intros j' y [args' [hR hpars']].
    apply (sndS hR (hGd_inv _ _ (hGd_norm _ hG') hG') w' (vagree_sym' _ _ (hGd_norm _ hG'))).
    exact (transpS (fun p => kclosed kn mdecl gT w' p S) (sym hpars') hS).
Qed.

(** Where the typing is known, a type of the block is within every family
    closed under the nodes, at its parameters. *)
Lemma lfp_in_closed w j args x S :
  Gd w -> kclosed kn mdecl gT w (firstn mdecl.(ind_npars) args) S ->
  block_lfp g0 kn mdecl w j args x -> x ∈ S j.
Proof.
  intros hG hS hx.
  have h := block_lfp_least g0 kn mdecl Rgood Rgood_inv Rgood_closed w j args x hx.
  exact (sndS h hG w (vagree_sym' _ _ (vagree_sym' _ _ (conj (fun _ => eq_refl) (fun _ => eq_refl)))) S hS).
Qed.

End LfpBound.

(** ** Valuations at their normal form *)

Lemma satisfies_vagree w w' φ : vagree w w' -> satisfies w φ -> satisfies w' φ.
Proof.
  intros hv h c hc. specialize (h c hc).
  destruct h; constructor; now rw -?(val_agree _ _ _ hv).
Qed.

Lemma wabs_vagree mdecl w w' : vagree w w' -> vagree (wabs mdecl w) (wabs mdecl w').
Proof. intros hv. split; [exact (proj1 hv)|]. intros i. cbn. now apply val_agree. Qed.

(** At an instance of the right length, the valuation of a block's terms is
    its own normal form. *)
Lemma wabs_normal mdecl u v :
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  vagree (subst_instance_valuation u v) (wabs mdecl (subst_instance_valuation u v)).
Proof.
  intros hl. split; [reflexivity|]. intros i.
  have h := proj2 (inst_agree_abstract u (ind_universes mdecl) v hl) i.
  rw nth_subst_instance_val in h. cbn. exact (eq_sym h).
Qed.

(** ** Arguments that agree in two interpretations *)

(** The assumptions' types and the [let]s' bodies of a telescope, the only
    terms of it the model reads, agree in two interpretations. *)
Fixpoint tagreeA g1 v1 g2 v2 (T : list context_decl) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => (forall γ, interp g1 v1 γ b ≡ interp g2 v2 γ b) ∧ tagreeA g1 v1 g2 v2 T
    | None => (forall γ, interp g1 v1 γ d.(decl_type) ≡ interp g2 v2 γ d.(decl_type)) ∧ tagreeA g1 v1 g2 v2 T
    end
  end.

Lemma tenv_agreeA g1 v1 g2 v2 T γ γ' bs :
  tagreeA g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  forall i, tenv g1 v1 T γ bs i ≡ tenv g2 v2 T γ' bs i.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ e; exact e|].
  destruct (decl_body d) as [b|].
  - intros [hb ha] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [_ ha] e. apply IH; [exact ha|]. apply scons_ext; [reflexivity|exact e].
Qed.

Lemma tsmall_agreeA g1 v1 g2 v2 n T γ γ' :
  tagreeA g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  tsmall g1 v1 n T γ -> tsmall g2 v2 n T γ'.
Proof.
  induction T as [|d T IH] in γ, γ' |- *; cbn; [intros _ _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros [hb ha] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [hty ha] e [h1 h2].
    pose proof (trans (hty γ) (interp_ext g2 v2 (decl_type d) _ _ e)) as et.
    split.
    + exact (transpS (fun X => X ∈ 𝕍 n) et h1).
    + intros a ha'. apply (IH _ _ ha (scons_ext _ _ _ _ (eqS_refl a) e)).
      apply h2. exact (transpS (fun X => a ∈ X) (sym et) ha').
Qed.

Lemma tsat_agreeA g1 v1 g2 v2 T γ γ' bs :
  tagreeA g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  tsat g1 v1 T γ bs -> tsat g2 v2 T γ' bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros [hb ha] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [hty ha] e [h1 h2]. split.
    + exact (transpS (fun X => _ ∈ X) (trans (hty γ) (interp_ext _ _ _ _ _ e)) h1).
    + exact (IH _ _ _ ha (scons_ext _ _ _ _ (eqS_refl _) e) h2).
Qed.

(** A recursive argument's type is read alike by two interpretations that
    agree but on the block's constructors and matches. *)
Lemma interp_rec_genv kn mdecl g1 g2 v k t γ :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  (forall ind u v args, g1.(g_ind) ind u v args ≡ g2.(g_ind) ind u v args) ->
  rec_concl_strong kn mdecl k t -> interp g1 v γ t ≡ interp g2 v γ t.
Proof.
  intros hc hg hi. induction t in k, γ |- *; cbn [rec_concl_strong]; try discriminate.
  - intros h. apply andb_prop in h as [hA hB].
    have eA := interp_genv_noocc g1 g2 v t1 γ kn hc hg hA.

    cbn. destruct Sort.is_propositional.
    + apply propPi_ext; [exact eA|]. intros a _. exact (IHt2 _ _ hB).
    + apply setPi_ext; [exact eA|]. intros a _. exact (IHt2 _ _ hB).
  - intros h. apply andb_prop in h as [h _]. apply andb_prop in h as [_ hl].
    cbn. refine (trans (hi _ _ _ _) _). apply fequal.
    exact (map_interp_noocc _ _ _ _ _ _ hc hg hl).
Qed.

Lemma genv_agree_refl P g : genv_agree P g g.
Proof. split; [|split; [|split]]; intros; reflexivity. Qed.

Lemma tagreeA_rec kn mdecl g1 g2 v recs k T :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  (forall ind u v args, g1.(g_ind) ind u v args ≡ g2.(g_ind) ind u v args) ->
  rec_args_strong kn mdecl recs k T ->
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) T ->
  tagreeA g1 v g2 v T.
Proof.
  intros hc hg hi. induction T as [|d T IH] in recs, k |- *; intros hok hl; cbn; [exact ttS|].
  destruct (rec_args_cons _ _ _ _ _ _ hok) as [_ [_ [hrc hok']]].
  inversion hl as [|? ? hd hl']; subst.
  destruct (decl_body d) as [b|] eqn:hb; cbn in hd.
  - split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hd)|exact (IH _ _ hok' hl')].
  - split; [|exact (IH _ _ hok' hl')]. intros γ.
    destruct (no_ind_occ kn (decl_type d)) eqn:hno.
    + exact (interp_genv_noocc _ _ _ _ γ kn hc hg hno).
    + exact (interp_rec_genv kn mdecl _ _ _ k _ γ hc hg hi (hrc eq_refl)).
Qed.

(** ** A recursive block in [Type] checked against its arities *)

(** The trivial family: the types of the block hold [∅] only. *)
Definition Tfam : vfam := fun _ _ _ x => x ≡ ∅.

Lemma Tfam_inv : vfam_inv Tfam.
Proof. intros w w' _ j args x h. exact h. Qed.

(** The sort the types of a block share. *)
Definition bsort (mdecl : mutual_inductive_body) : sort :=
  match mdecl.(ind_bodies) with [] => Sort.type0 | idecl :: _ => idecl.(ind_sort) end.

Lemma rel_block_sort kn mdecl j idecl :
  rel_block kn mdecl -> nth_error mdecl.(ind_bodies) j = Some idecl -> idecl.(ind_sort) = bsort mdecl.
Proof.
  intros h hj. unfold rel_block in h. unfold bsort. destruct (ind_bodies mdecl) as [|i0 l] eqn:e; [destruct j; discriminate|].
  inversion h as [|? ? [_ [hs _]] _]; subst.
  eapply Forall_forall in hs; [exact hs|]. rw ?e. exact (nth_error_In _ _ hj).
Qed.

Lemma rel_block_body kn mdecl j idecl :
  rel_block kn mdecl -> nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false /\
  Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) cdecl.(cstr_args) /\
                       rec_args_ok kn mdecl [] 0 (List.rev cdecl.(cstr_args))) idecl.(ind_ctors).
Proof.
  intros h hj. unfold rel_block in h. eapply Forall_forall in h; [|exact (nth_error_In _ _ hj)].
  destruct h as [h1 [_ h2]]. now split.

Qed.

(** ** Fields that are proofs *)

Lemma sorts_ctx_sorts {cf : checker_flags} (Σ : global_env_ext) Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us -> map decl_sort (filter is_ass Δ) = us.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn.
  - destruct us; [reflexivity|intros []].
  - intros [h _]. exact (IH _ h).
  - destruct us as [|u us]; [intros []|]. intros [h [_ e]]. rw (IH _ h). now rw e.
Qed.

Section Props.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).

(** The values of the arguments whose sort is a proposition are the one
    proof. *)
Lemma sorts_ctx_props Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v γ bs, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  tsat g v (List.rev Δ) γ bs -> #|bs| = context_assumptions Δ ->
  forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts Δ) Sort.type0) -> nth j bs ∅ ≡ ∅.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev].
  - intros _ v γ bs _ _ _ hl j hj. cbn in hl. lia.
  - intros [hΔ _] v γ bs hv hγ hs hl j hj hp.
    apply tsat_app in hs. destruct hs as [hs _].
    exact (IH _ hΔ v γ bs hv hγ hs hl j hj hp).
  - destruct us as [|u us]; [intros []|]. intros [hΔ [hjd e]] v γ bs hv hγ hs hl j hj hp.
    cbn in hl. apply tsat_app in hs. destruct hs as [hs1 hs2].
    have hca : context_assumptions (List.rev Δ) = context_assumptions Δ by apply context_assumptions_rev.
    have has : asorts ({| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |} :: Δ) =
               asorts Δ ++ [s] by reflexivity.
    rw has in hp.
    destruct (Nat.ltb_spec j (context_assumptions Δ)) as [hjl|hjl].
    + rw app_nth1 in hp; [rw asorts_length; lia|].
      assert (hs1' : tsat g v (List.rev Δ) γ (firstn (context_assumptions Δ) bs)).
      { apply (tsat_args_app _ _ _ _ _ (skipn (context_assumptions Δ) bs)); [rw length_firstn; lia|].
        now rw firstn_skipn. }
      have h := IH _ hΔ v γ _ hv hγ hs1' ltac:(rw length_firstn; lia) j ltac:(rw length_firstn; lia) hp.
      rw nth_firstn in h. destruct (Nat.ltb_spec j (context_assumptions Δ)); [exact h|lia].
    + replace j with (context_assumptions Δ) in * by lia.
      rw app_nth2 in hp; [rw asorts_length; lia|]. rw asorts_length Nat.sub_diag in hp. cbn in hp.
      rw hca in hs2. cbn in hs2. destruct hs2 as [hb _].
      set (E := tenv g v (List.rev Δ) γ bs) in *.
      assert (hsh : sat_ctx g v (fun n => E (#|Δ| + n)) Γ).
      { apply (sat_ctx_ext g v Γ γ); [|exact hγ]. intros i. apply sym. unfold E.
        have e' := tenv_shift g v (List.rev Δ) γ bs i. rw List.length_rev in e'. exact e'. }
      have hsat := sorts_ctx_sat Σ g hsnd Γ Δ us hΔ v E hv hsh (tsat_sat_ass g v Δ γ bs hs1).
      destruct (lift_sort hjd) as [hty _]. destruct (hsnd _ _ _ hty) as [_ [hm]].
      pose proof (hm v E hv hsat) as hX. rw interp_tSort interp_sort_prop in hX; [exact hp|].
      have hnth : forall (l : list ZFSet) n, nth n l ∅ = hd ∅ (skipn n l).
      { clear. intros l. induction l as [|b l IH]; intros [|n]; cbn; try reflexivity.
        all: rw ?skipn_nil ?skipn_S; try reflexivity. apply IH. }
      rw hnth. exact (in_prop_empty _ _ hX hb).
Qed.

End Props.

Section RelOk.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (kn : kername) (mdecl : mutual_inductive_body) (rest : global_declarations).
Context (wfr : wf (mk_global_env univs rest retro)) (hfresh : fresh_global kn rest).
Context (IH : env_model (mk_global_env univs rest retro)).
Context (hud : on_udecl univs mdecl.(ind_universes)).
Context (hoi : on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl).
Context (hrel : rel_block kn mdecl).
Context (hma : env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro)).
Context (hpp : plain_positivity kn mdecl).

Abbreviation Σr := (mk_global_env univs rest retro).
Abbreviation Σa := (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro).
Abbreviation g0 := (block_base (genv_of rest) kn mdecl).
Abbreviation gT := (gAr rest kn mdecl Tfam).
Abbreviation L := (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl).
Abbreviation nb := #|mdecl.(ind_bodies)|.

Lemma ro_sndr : (forall Γ t T, (Σr, mdecl.(ind_universes)) ;;; Γ |- t : T ->
  Pty (Σr, mdecl.(ind_universes)) (genv_of rest) Γ t T).
Proof. exact (fst (sound_in _ (ind_universes mdecl) _ IH wfr eq_refl)). Qed.

Lemma ro_hp : tclosed (declared_name Σr) 0 (List.rev mdecl.(ind_params)).
Proof. exact (wfl_tclosed _ _ ro_sndr _ (onParams hoi)). Qed.

Lemma ro_hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params).
Proof. exact (eq_sym (onNpars hoi)). Qed.

Lemma ro_hctor i idecl k cdecl : nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl ->
  ∑ (hb : on_ind_body (lift_typing typing) (Σr, mdecl.(ind_universes)) kn mdecl i idecl) cunivs,
    (nth_error (ind_cunivs hb) k = Some cunivs) ×
    on_constructor (lift_typing typing) (Σr, mdecl.(ind_universes)) kn mdecl i idecl (ind_indices idecl) cdecl cunivs.
Proof.
  intros hn hk.
  have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
  destruct (All2_nth_error_Some _ _ (onConstructors hb) hk) as [cunivs [hc oc]].
  exact (hb; (cunivs; (hc, oc))).
Qed.

Lemma ro_hpos i idecl k cdecl : nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl ->
  postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl).
Proof.
  intros hn hk. destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
  exact (postel_of_ctor _ _ _ _ _ _ _ _ (plain_tel_ctor _ _ _ _ _ _ hpp hn hk) oc).
Qed.

(** The constructors' arguments of a relevant body are in its universe. *)
Lemma ro_hq i idecl k cdecl v (hn : nth_error (ind_bodies mdecl) i = Some idecl)
    (hk : nth_error (ind_ctors idecl) k = Some cdecl) :
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  forall s, In s (projT1 (projT2 (ro_hctor i idecl k cdecl hn hk))) ->
  forall X, X ∈ interp_sort v s -> X ∈ 𝕍 (lvl v (ind_sort idecl)).
Proof.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]]. cbn.
  intros hv hps. pose proof (ind_sorts hb) as [_ hsm]. revert hsm hps.
  destruct (ind_sort idecl) as [| |u']; cbn; [discriminate|discriminate|].
  intros hsm _ s hs X hX.
  have hall := proj1 (Forall_forall _ _) hsm cunivs (nth_error_In _ _ hcu).
  have hle := proj1 (Forall_forall _ _) hall s hs.
  destruct hle as [hprop|hle].
  { rw (interp_sort_prop v s hprop) in hX. apply sub_oneS_in_univ. now apply ZFinpower. }
  destruct s as [| |u]; cbn in hle; try contradiction. cbn in hX |- *.
  exact (univ_le_incl (hle v hv) X hX).
Qed.

Lemma ro_rest_agree X : genv_agree (declared_name Σr) (genv_of rest) (gAr rest kn mdecl X).
Proof. exact (gV_agree_rest' univs retro kn mdecl (arities_decl mdecl) rest X hfresh). Qed.

Lemma ro_rest_agree' R : genv_agree (declared_name Σr) (gV g0 kn mdecl R) (genv_of rest).
Proof. exact (gV_agree_rest univs retro kn mdecl rest R hfresh). Qed.

Lemma ro_ptel g1 g2 w :
  genv_agree (declared_name Σr) g1 (genv_of rest) -> genv_agree (declared_name Σr) g2 (genv_of rest) ->
  tagree g1 w g2 w (ptel mdecl).
Proof.
  intros h1 h2. apply (tagree_tclosed (declared_name Σr) _ _ w 0); [|exact ro_hp].
  exact (genv_agree_trans _ _ _ _ h1 (genv_agree_sym _ _ _ h2)).
Qed.

(** The parameters' values satisfy the parameters' context in the arities,
    read off any family. *)
Lemma ro_psat X w pv :
  satisfies w (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  tsat (gAr rest kn mdecl X) w (ptel mdecl) junk pv ->
  sat_ctx (gAr rest kn mdecl X) w (penv (gAr rest kn mdecl X) w mdecl pv) (ind_params mdecl).
Proof.
  intros hv hs.
  have ha := ro_ptel (gAr rest kn mdecl X) (genv_of rest) w
               (genv_agree_sym _ _ _ (ro_rest_agree X)) (genv_agree_refl _ _).
  have hfr := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  have h := params_sat _ _ ro_sndr _ w pv (onParams hoi) hv hfr.
  apply (sat_ctx_genv _ _ _ _ _ _ (ro_rest_agree X) ro_hp) in h.
  refine (sat_ctx_ext _ _ _ _ _ _ h). intros i. apply sym. exact (penv_agree _ _ _ _ _ _ ha i).
Qed.

(** The arities read off the trivial family are sound. *)
Lemma ro_sndT :
  (forall Γ t T, (Σa, mdecl.(ind_universes)) ;;; Γ |- t : T -> Pty (Σa, mdecl.(ind_universes)) gT Γ t T) ×
  (forall Γ pb t u A, cumulSpec0 typing (Σa, mdecl.(ind_universes)) Γ pb t u A ->
     Pcm (Σa, mdecl.(ind_universes)) gT Γ pb t u A).
Proof.
  apply (arities_rec_sound univs retro kn mdecl rest _ Tfam wfr hfresh IH hma Tfam_inv
    (fix_blocks_of_checks (_, _) _ (kernel_fix_checks_ok _))).
  intros u v j idecl args _ _ _ _ _. apply sub_oneS_in_univ.
  intros x hx. apply ZFincomp in hx. apply in_oneS. exact (sndS hx).
Qed.

Lemma ro_hTbot v γ ind u l x : inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅.
Proof.
  intros hk hx. cbn in hx. rw hk eqb_refl in hx. apply ZFincomp in hx. exact (sndS hx).
Qed.

Lemma ro_hbotT v γ ind u l : inductive_mind ind = kn -> inductive_ind ind < nb ->
  ∅ ∈ interp gT v γ (tInd ind u l).
Proof.
  intros hk hj. cbn. rw hk eqb_refl. apply ZFincomp. split; [|reflexivity].
  unfold bbnd. destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:e.
  - destruct Sort.is_propositional; [exact empty_in_oneS|apply empty_in_univ].
  - apply nth_error_None in e. lia.
Qed.

Lemma ro_hag R : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind u w args h. now rw (fr _ h).
  - intros ind k u w args h. unfold ctor_of. now rw (fr _ h).
  - intros ind k u w pv cv h. unfold branch_of. now rw (fr _ h).
Qed.

Lemma ro_kctor c cdecl : kctor mdecl c = Some cdecl ->
  ∑ j idecl k, (nth_error mdecl.(ind_bodies) j = Some idecl) × (nth_error idecl.(ind_ctors) k = Some cdecl).
Proof.
  unfold kctor. destruct nth_error as [idecl|] eqn:hj; [|discriminate]. intros hk.
  exact (_; (idecl; (_; (hj, hk)))).
Qed.

Lemma ro_hrel c cdecl : kctor mdecl c = Some cdecl ->
  rec_args_strong kn mdecl [] 0 (ctel cdecl) /\
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (ctel cdecl).
Proof.
  intros hc. destruct (ro_kctor c cdecl hc) as [j [idecl [k [hj hk]]]].
  destruct (rel_block_body _ _ _ _ hrel hj) as [_ h].
  eapply Forall_forall in h; [|exact (nth_error_In _ _ hk)]. destruct h as [h1 h2].
  split; [exact (rec_args_of_positive _ _ _ _ (ro_hpos _ _ _ _ hj hk) h2)|]. unfold ctel. now apply Forall_rev.
Qed.

Lemma ro_hrelv j idecl : nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false.
Proof. intros hj. exact (proj1 (rel_block_body _ _ _ _ hrel hj)). Qed.

Definition ro_Gd (w : valuation) : Prop :=
  vagree w (wabs mdecl w) /\ satisfies w (global_ext_constraints (Σa, mdecl.(ind_universes))).

Lemma ro_Gd_inv w w' : vagree w w' -> ro_Gd w -> ro_Gd w'.
Proof.
  intros hw [h1 h2]. split; [|exact (satisfies_vagree _ _ _ hw h2)].
  exact (vagree_trans' _ _ _ (vagree_sym' _ _ hw) (vagree_trans' _ _ _ h1 (wabs_vagree _ _ _ hw))).
Qed.

Definition ro_nlvl (w : valuation) : nat := lvl w (bsort mdecl).

Lemma ro_htall w pv c cdecl : ro_Gd w -> #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QT kn gT w (ro_nlvl w) nb) (ctel cdecl) (kE0 mdecl gT w pv).
Proof.
  intros [_ hv] hpv hs hc. destruct (ro_kctor c cdecl hc) as [j [idecl [k [hj hk]]]].
  have hq := ro_hq j idecl k cdecl w hj hk hv (ro_hrelv _ _ hj).
  destruct (ro_hctor j idecl k cdecl hj hk) as [hb [cunivs [hcu oc]]]. cbn in hq.
  unfold ro_nlvl. rw -(rel_block_sort _ _ _ _ hrel hj).
  apply (sorts_ctx_tallD _ gT (fst ro_sndT) _ _ _ _ (on_cargs oc) w hv); [|exact (ro_psat Tfam w pv hv hs)].
  intros Γ' t s ht hs' E hE. split.
  - destruct (fst ro_sndT _ _ _ ht) as [_ [hm]]. exact (hq s hs' _ (hm w E hv hE)).
  - intros hr. destruct (canon_typed _ gT (fst ro_sndT) (snd ro_sndT) kn nb (lvl w (ind_sort idecl)) ro_hbotT
                          t Γ' (tSort s) hr ht) as [hcn].
    apply (hcn w E hv hE). intros X hX. exact (hq s hs' X hX).
Qed.

(** The fibres of the block's least fixed point are in their universe, where
    the typing of the constructors' arguments is known. *)
Lemma ro_hX u v j idecl args :
  consistent_instance_ext (Σa, mdecl.(ind_universes)) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σa, mdecl.(ind_universes))) ->
  nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
  pars_fit (gAr rest kn mdecl L) mdecl (subst_instance_valuation u v) args ->
  fib (bbnd mdecl (subst_instance_valuation u v)) (L (subst_instance_valuation u v)) j args ∈
    𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort)).
Proof.
  intros hu hv hj _ [hle hp].
  set (w := subst_instance_valuation u v).
  have hG : ro_Gd w.
  { split; [exact (wabs_normal mdecl u v (consistent_instance_length hu))|].
    exact (instance_valuation_satisfies Σa Σr _ _ u v wfr eq_refl hud hu hv). }
  destruct (Nat.leb_spec mdecl.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
  set (pv := firstn mdecl.(ind_npars) args) in *.
  have hnp := ro_hnp.
  have hpv : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_firstn; lia).
  have hpT := tsat_agree _ _ _ _ _ _ _ _
                (ro_ptel (gAr rest kn mdecl L) gT w (genv_agree_sym _ _ _ (ro_rest_agree L))
                   (genv_agree_sym _ _ _ (ro_rest_agree Tfam))) (fun _ => eqS_refl _) hp.
  destruct (kbound_exists kn mdecl gT w pv (ro_nlvl w) ro_hTbot
              (fun c cdecl hc => rec_args_rtypes _ _ _ _ _ (proj1 (ro_hrel c cdecl hc)))
              (fun c cdecl hc => ro_htall w pv c cdecl hG hpv hpT hc)) as [S [hSs hScl]].
  assert (hsub : fib (bbnd mdecl w) (L w) j args ⊂ S j).
  { intros x hx. apply ZFincomp in hx. destruct hx as [_ hx].
    refine (lfp_in_closed kn mdecl g0 gT ro_nlvl (block_base_ok _ kn mdecl (genv_of_ok rest)) ro_hnp
              (fun R R' w => ro_ptel _ _ w (ro_rest_agree' R) (ro_rest_agree' R')) ro_hpos
              (fun c u v => eqS_refl _) ro_hag
              (fun R w => ro_ptel _ _ w (ro_rest_agree' R) (genv_agree_sym _ _ _ (ro_rest_agree Tfam)))
              ro_hrel ro_hrelv ro_Gd ro_Gd_inv (fun w hw => proj1 hw) ro_htall w j args x S hG hScl hx). }
  rw (rel_block_sort _ _ _ _ hrel hj). exact (sub_in_univ _ _ _ hsub (hSs j)).
Qed.

Lemma ro_sndL :
  (forall Γ t T, (Σa, mdecl.(ind_universes)) ;;; Γ |- t : T ->
     Pty (Σa, mdecl.(ind_universes)) (gAr rest kn mdecl L) Γ t T) ×
  (forall Γ pb t u A, cumulSpec0 typing (Σa, mdecl.(ind_universes)) Γ pb t u A ->
     Pcm (Σa, mdecl.(ind_universes)) (gAr rest kn mdecl L) Γ pb t u A).
Proof. exact (arities_rec_sound univs retro kn mdecl rest _ L wfr hfresh IH hma (block_lfp_inv _ kn mdecl)
  (fix_blocks_of_checks (_, _) _ (kernel_fix_checks_ok _)) ro_hX). Qed.

Lemma ro_hag' R : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) (gAr rest kn mdecl R).
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind k u w args h. unfold ctor_of. now rw (fr _ h).
  - intros ind k u w pv cv h. unfold branch_of. now rw (fr _ h).
Qed.

(** The constructors' arguments are in the block's universe, read in the
    block's own interpretation. *)
Lemma rel_small i idecl k cdecl v pv :
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat (gV g0 kn mdecl L) v (ptel mdecl) junk pv ->
  tsmall (gV g0 kn mdecl L) v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv (gV g0 kn mdecl L) v mdecl pv).
Proof.
  intros hn hk hv hps hpv hs.
  have hq := ro_hq i idecl k cdecl v hn hk hv hps.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]]. cbn in hq.
  have ha := ro_ptel (gV g0 kn mdecl L) (gAr rest kn mdecl L) v (ro_rest_agree' L)
               (genv_agree_sym _ _ _ (ro_rest_agree L)).
  have hsA := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  have ht := sorts_ctx_tall _ _ (fst ro_sndL) _ _ _ _ (on_cargs oc) v hv hq _ (ro_psat L v pv hv hsA).
  have hsm := tall_tsmall _ _ _ _ _ ht.
  destruct (rel_block_body _ _ _ _ hrel hn) as [_ hc].
  eapply Forall_forall in hc; [|exact (nth_error_In _ _ hk)]. destruct hc as [hl hok].
  have hok' := rec_args_of_positive _ _ _ _ (ro_hpos _ _ _ _ hn hk) hok.
  refine (tsmall_agreeA _ _ _ _ _ _ _ _ _ (fun i => sym (penv_agree _ _ _ _ _ _ ha i)) hsm).
  apply (tagreeA_rec kn mdecl _ _ v [] 0).
  - intros c u v'. reflexivity.
  - exact (genv_agree_sym _ _ _ (ro_hag' L)).
  - intros ind u v' args. reflexivity.
  - exact hok'.
  - unfold ctel. now apply Forall_rev.
Qed.

(** The constructors' arguments that are proofs hold the one proof, read in
    the block's own interpretation. *)
Lemma rel_field_prop i idecl k cdecl v pv bs :
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat (gV g0 kn mdecl L) v (ptel mdecl) junk pv ->
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  tsat (gV g0 kn mdecl L) v (ctel cdecl) (penv (gV g0 kn mdecl L) v mdecl pv) bs ->
  forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
  nth j bs ∅ ≡ ∅.
Proof.
  intros hn hk hv hpv hs hbl hbs j hj hjs.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
  have ha := ro_ptel (gV g0 kn mdecl L) (gAr rest kn mdecl L) v (ro_rest_agree' L)
               (genv_agree_sym _ _ _ (ro_rest_agree L)).
  have hsA := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  destruct (rel_block_body _ _ _ _ hrel hn) as [_ hc].
  eapply Forall_forall in hc; [|exact (nth_error_In _ _ hk)]. destruct hc as [hl hok].
  have hok' := rec_args_of_positive _ _ _ _ (ro_hpos _ _ _ _ hn hk) hok.
  assert (hag : tagreeA (gV g0 kn mdecl L) v (gAr rest kn mdecl L) v (ctel cdecl)).
  { apply (tagreeA_rec kn mdecl _ _ v [] 0).
    - intros c u v'. reflexivity.
    - exact (ro_hag' L).
    - intros ind u v' args. reflexivity.
    - exact hok'.
    - unfold ctel. now apply Forall_rev. }
  have hbA := tsat_agreeA _ _ _ _ _ _ _ _ hag (fun i => penv_agree _ _ _ _ _ _ ha i) hbs.
  exact (sorts_ctx_props _ _ (fst ro_sndL) _ _ _ (on_cargs oc) v _ bs hv (ro_psat L v pv hv hsA) hbA hbl j hj hjs).
Qed.

End RelOk.


End ModelRelBlock.
