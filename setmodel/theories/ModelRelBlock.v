(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICReflect PCUICCtxInst.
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

(** Products into [Type] with domains free of the block, ending in one of
    the block's [nb] types. *)
Fixpoint rtype (kn : kername) (nb : nat) (t : term) : bool :=
  match t with
  | tProd _ _ s2 A B => negb (Sort.is_propositional s2) && no_ind_occ kn A && rtype kn nb B
  | tInd ind _ _ => (ind.(inductive_mind) == kn) && (ind.(inductive_ind) <? nb)
  | _ => false
  end.

Lemma rtype_rshape kn nb t : rtype kn nb t -> rshape t.
Proof.
  induction t; cbn; try discriminate; [|reflexivity].
  intros h. rtoProp. now rw IHt2.
Qed.

Lemma rtype_dom_noocc kn nb t : rtype kn nb t -> dom_noocc kn t.
Proof.
  induction t; cbn; try discriminate; [|reflexivity].
  intros h. rtoProp. now rw IHt2.
Qed.

Lemma rec_concl_rtype kn mdecl k t : rec_concl_ok kn mdecl k t -> rtype kn #|mdecl.(ind_bodies)| t.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - intros h. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
    rw h1 h2 /=. exact (IHt2 _ h3).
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
  - intros hr ht. apply andb_prop in hr as [hr hr2]. apply andb_prop in hr as [hs2 _].
    apply negb_true_iff in hs2.
    destruct (prod_inv _ _ _ _ _ _ _ ht) as [hA [hB [hT]]].
    destruct (hsnd _ _ _ hA) as [_ [hAs]]. destruct (hsnd _ _ _ hB) as [_ [hBs]].
    destruct (IHt2 _ _ hr2 hB) as [IH].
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
    + rw interp_prod_rel; [exact hs2|]. cbn [cur].
      apply lam_in_pi; [exact hBm|]. intros a ha. exact (fstS (hIH a ha)).
    + cbn [dsmall]. split; [exact hAn|]. intros a ha. exact (sndS (hIH a ha)).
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
  rec_args_ok kn mdecl recs k (d :: T) ->
  (forall j, precs recs j -> noccur_between j 1 d.(decl_type)) /\
  (forall j, precs recs j -> option_default (noccur_between j 1) d.(decl_body) true) /\
  (match d.(decl_body) with
   | None => no_ind_occ kn d.(decl_type) = false -> rec_concl_ok kn mdecl k d.(decl_type)
   | Some _ => True end) /\
  rec_args_ok kn mdecl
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
  rec_args_ok kn mdecl recs k T -> rtypes kn #|mdecl.(ind_bodies)| T.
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
  rec_concl_ok kn mdecl k ty -> f ∈ interp (gV g0 kn mdecl R) w γ ty ->
  e ∈ dset (gV g0 kn mdecl R) w ty γ ->
  (forall i, γ (k + i) ≡ penv (gV g0 kn mdecl R) w mdecl pv i) ->
  Child (concl_ind ty) (unc ty f e).
Proof.
  induction ty in k, γ, f, e |- *; cbn [rec_concl_ok]; try discriminate.
  - intros hok hf he hγ.
    apply andb_prop in hok as [hok hB]. apply andb_prop in hok as [hs2 _]. apply negb_true_iff in hs2.
    rw interp_prod_rel in hf; [exact hs2|].
    apply in_dset_prod in he. destruct he as [a [ha [e' [he' ee]]]]. destruct (sym ee).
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
  rec_args_ok kn mdecl recs q T ->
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

End ModelRelBlock.
