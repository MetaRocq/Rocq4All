(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Syntax Require Import PCUICLiftSubst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContAuto ModelNestedAuto ModelContRedex ModelTupleField.

(** * A nested block's parameter read as a virtual member (run 284)

    A single-body block [μY. Θ P Y] whose parameter at position [p1] is a
    family [P : Π Ds. s] is a container in [P] when its constructors pass
    the block check with [P] read as a SECOND member of the block
    ([virtP], body 1, no constructors, type the parameter's type), joined
    with the block itself ([ModelNestJoin]).  [vmd] builds that two-body
    block.  Its constructor fields are those of the block with every
    occurrence of the parameter replaced ([vt]), and nothing else changed:

    - a full application [P a1 .. am] (every spine sort relevant) becomes
      [tInd (kn, 1) [a1; ..; am]];
    - the bare parameter becomes the full graph [λ x1 .. xm. tInd (kn, 1) [..]]
      ([vlamp m []]); a partial application [P a1 .. an] ([n < m]) is NOT
      contracted (run 286): it becomes the redex [(vlamp m []) a1 .. an],
      equal to [P a1 .. an] at every environment (a contracted graph is
      not: off the domains [P a1 .. an] is [∅], design note R284);
    - a cast [tUpA T s f] of a parameter-headed [f] is dropped (it is
      transparent in the model);
    - the parameter's own position in the block's self-occurrences is
      kept.

    No other redex is contracted (run 283's probe contracted the
    β-redexes [(λ Σ Γ j. ..) a b c] of the fields as well; they are
    accepted unreduced: design note R284).  The transform is the identity
    on terms without the parameter. *)

Definition vdoms (T : term) : list (aname * sort * term) :=
  (fix go T := match T with tProd na sA _ A B => (na, sA, A) :: go B | _ => [] end) T.

Definition vsort (md : mutual_inductive_body) : sort :=
  match md.(ind_bodies) with idecl :: _ => idecl.(ind_sort) | [] => Sort.type0 end.

(** The parameter's type. *)
Definition vptype (p1 : nat) (md : mutual_inductive_body) : term :=
  nth p1 (map decl_type (List.rev md.(ind_params))) (tRel 0).

(** The graph of the virtual member on its last [r] arguments, the first
    ones being [args]. *)
Definition vlamp kn md (PT : term) (r : nat) (args : list term) : term :=
  let ds := vdoms PT in let m := #|ds| in
  fold_right (fun '(na, sA, A) b => tLambda na sA (vsort md) A b b)
    (tInd (mkInd kn 1) (abstract_ind_instance md) (map (lift0 r) args ++ List.rev (map tRel (seq 0 r))))
    (skipn (m - r) ds).

(** Head variable and number of arguments of a relevant application spine. *)
Fixpoint shead (t : term) : option (nat * nat) :=
  match t with
  | tApp _ _ sB _ _ f _ => if Sort.is_propositional sB then None else option_map (fun '(r, n) => (r, S n)) (shead f)
  | tRel r => Some (r, 0)
  | _ => None
  end.

Definition phd (p : nat) (t : term) : bool :=
  match t with tRel r => r =? p | _ => match shead t with Some (r, _) => r =? p | None => false end end.

Section VT.
Context (kn : kername) (p1 : nat) (vlp : nat -> list term -> term) (m o : nat).

(** [k] binders below the field, the parameter is [tRel (k + o)]. *)
Fixpoint vt (k : nat) (t : term) {struct t} : term :=
  match t with
  | tRel n => if n =? k + o then vlp m [] else tRel n
  | tApp na sA sB A B f a =>
    match shead t with
    | Some (r, n) =>
      if (r =? k + o) && (n =? m) then vlp 0 (vargs k f ++ [vt k a])
      else tApp na sA sB (vt k A) (vt (S k) B) (vt k f) (vt k a)
    | None => tApp na sA sB (vt k A) (vt (S k) B) (vt k f) (vt k a)
    end
  | tUpA T s f => if phd (k + o) f then vt k f else tUpA (vt k T) s (vt k f)
  | tUp s s' A => tUp s s' (vt k A)
  | tLambda na sA sB T C M => tLambda na sA sB (vt k T) (vt (S k) C) (vt (S k) M)
  | tProd na sA sB A B => tProd na sA sB (vt k A) (vt (S k) B)
  | tInd ind u args =>
    tInd ind u (if (inductive_mind ind == kn) && (inductive_ind ind == 0)
      then mapi (fun i a => if (i == p1) && (match a with tRel n => n == k + o | _ => false end) then a else vt k a) args
      else map (vt k) args)
  | tConstruct ind c u args => tConstruct ind c u (map (vt k) args)
  | x => x
  end
with vargs (k : nat) (t : term) {struct t} : list term :=
  match t with tApp _ _ _ _ _ f a => vargs k f ++ [vt k a] | _ => [] end.
End VT.

(** ** The fragment on which [vt] preserves the interpretation

    [vsafe] follows [vt]: the parameter's full spines and bare
    occurrences are replaced (a partial spine is an application of the
    replaced bare parameter, run 286); every
    self-occurrence is [tInd (kn, 0)] with the parameter itself at
    [p1]; a subterm [vt] leaves alone mentions neither the block nor
    the parameter. *)
Fixpoint sargs (t : term) : list term :=
  match t with tApp _ _ _ _ _ f a => sargs f ++ [a] | _ => [] end.

Section VS.
Context (kn : kername) (p1 : nat) (m o : nat).

Fixpoint vsafe (k : nat) (t : term) {struct t} : bool :=
  match t with
  | tRel _ => true
  | tApp _ _ sB _ _ f a =>
    match shead t with
    | Some (r, n) =>
      if (r =? k + o) && (n =? m) then vsafes k f && vsafe k a
      else vsafe k f && vsafe k a
    | None => vsafe k f && vsafe k a
    end
  | tUpA _ _ f => vsafe k f
  | tUp _ _ A => vsafe k A
  | tLambda _ _ _ T _ M => vsafe k T && vsafe (S k) M
  | tProd _ _ _ A B => vsafe k A && vsafe (S k) B
  | tInd ind _ args =>
    if inductive_mind ind == kn
    then (inductive_ind ind == 0) && (nth_error args p1 == Some (tRel (k + o)))
         && forallb id (mapi (fun i a => (i == p1) || vsafe k a) args)
    else forallb (vsafe k) args
  | tConstruct _ _ _ args => forallb (vsafe k) args
  | x => no_ind_occ kn x && noccur_between (k + o) 1 x
  end
with vsafes (k : nat) (t : term) {struct t} : bool :=
  match t with tApp _ _ _ _ _ f a => vsafes k f && vsafe k a | _ => true end.
End VS.

(** The field transform at depth [k] (parameters and earlier fields). *)
Definition vfld kn p1 md (k : nat) (T : term) : term :=
  let PT := vptype p1 md in
  vt kn p1 (vlamp kn md PT) #|vdoms PT| (k - S p1) 0 T.

(** The block with its parameter [p1] as the virtual member [virtP]. *)
Definition vmd kn (p1 : nat) (md : mutual_inductive_body) : mutual_inductive_body :=
  match md with
  | Build_mutual_inductive_body fin np npr pars [b] univ var =>
    match b with Build_one_inductive_body nm idx so ty tys ke ctors prj rel =>
      Build_mutual_inductive_body fin np npr pars
        [Build_one_inductive_body nm idx so ty tys ke (map (map_constructor_body np (vfld kn p1 md)) ctors) prj rel;
         Build_one_inductive_body "virtP" [] so (vptype p1 md) tys ke [] [] rel] univ var end
  | _ => md
  end.

Module ModelVirtualMember (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelTupleField.ModelTupleField Z C.

(** The field part of the block check of the virtual-member block, with
    the containers [cs] registered before it (run 283: 661/661 on
    [convSpec0] at [p1 = 2]).  The rest of [vblock_okb] ([qbody_ok],
    [qsortsb]) rejects the block: its parameters are not sorts and three
    constructors have let-in fields (design note R284). *)
Definition vmd_fields_okb kn p1 mdecl cs φ bf cdf cwalk : bool :=
  let md := vmd kn p1 mdecl in let s0 := blk_sort md in
  forallb (tfield_okb kn md cs s0 φ bf cdf cwalk (tyf0 kn md cs s0 φ bf cdf cwalk)) (allfields md).

(** ** [vt] preserves the interpretation (run 284, T1 step 2)

    Two interpretations [gA] (the block, its parameter read in [γ] as the
    graph [Fg]) and [gB] (the virtual-member block, the parameter read in
    [γ'] as a fixed [D]) that agree off the block, and whose
    self-occurrences and virtual member agree as stated by [hself],
    [hbare], [hfull] (run 286: no [hpart]), interpret a field and its transform alike. *)
Section VSim.
Context (kn : kername) (p1 : nat) (vlp : nat -> list term -> term) (m o : nat).
Context (gA gB : genv) (w : valuation) (Fg D : ZFSet).
Context (hc : forall c u v, gA.(g_const) c u v ≡ gB.(g_const) c u v)
        (hg : genv_agree (fun c => negb (kn == c)) gA gB)
        (hctor : forall ind k u v args, gA.(g_ctor) ind k u v args ≡ gB.(g_ctor) ind k u v args).

Definition setq (l : list ZFSet) : list ZFSet := mapi (fun i x => if i == p1 then D else x) l.

Definition Rk (k : nat) (γ γ' : nat -> ZFSet) : SProp :=
  γ (k + o) ≡ Fg ∧ γ' (k + o) ≡ D ∧ (forall i, i <> k + o -> γ i ≡ γ' i).

Context (hself : forall u l, nth p1 l ∅ ≡ Fg ->
           gA.(g_ind) (mkInd kn 0) u w l ≡ gB.(g_ind) (mkInd kn 0) u w (setq l))
        (hbare : forall γ', interp gB w γ' (vlp m []) ≡ Fg)
        (hfull : forall γ' args, #|args| = m -> interp gB w γ' (vlp 0 args) ≡ appN Fg (map (interp gB w γ') args)).

Lemma Rk_up k γ γ' a : Rk k γ γ' -> Rk (S k) (scons a γ) (scons a γ').
Proof.
  intros [h1 [h2 h3]]. split; [exact h1|split; [exact h2|]].
  intros [|i] hi; [reflexivity|]. apply h3. lia.
Qed.

Lemma vargs_sargs k t : vargs kn p1 vlp m o k t = map (vt kn p1 vlp m o k) (sargs t).
Proof. induction t; cbn; try reflexivity. rewrite IHt3 map_app. reflexivity. Qed.

Lemma appN_congv F F' l : F ≡ F' -> appN F l ≡ appN F' l.
Proof. induction l in F, F' |- *; cbn; intros e; [exact e|apply IHl; exact (fequal2 app e (eqS_refl _))]. Qed.

Lemma shead_spine g γ t r n : shead t = Some (r, n) ->
  #|sargs t| = n /\ Box (interp g w γ t ≡ appN (γ r) (map (interp g w γ) (sargs t))).
Proof.
  induction t in r, n |- *; cbn; try discriminate.
  - intros [= <- <-]. split; [reflexivity|constructor; reflexivity].
  - match goal with |- context [Sort.is_propositional ?s] => destruct (Sort.is_propositional s) eqn:hs end; [discriminate|].
    destruct (shead t3) as [[r' n']|] eqn:h; cbn; [|discriminate]. intros [= <- <-].
    destruct (IHt3 _ _ eq_refl) as [hl [e]]. rewrite length_app hl /=. split; [lia|].
    constructor. rewrite map_app appN_snoc. exact (fequal2 app e (eqS_refl _)).
Qed.

Lemma vdef k γ γ' t : Rk k γ γ' -> no_ind_occ kn t -> noccur_between (k + o) 1 t ->
  interp gA w γ t ≡ interp gB w γ' t.
Proof.
  intros [_ [_ h3]] hk hn.
  refine (trans (interp_noccur gA w t (fun i => i =? k + o) γ γ' _ _) (interp_genv_noocc gA gB w t γ' kn hc hg hk)).
  - intros i hi. apply Nat.eqb_eq in hi. subst i. exact hn.
  - intros i hi. apply h3. now apply Nat.eqb_neq.
Qed.

Lemma vsafe_app k n sA sB A B f a : vsafe kn p1 m o k (tApp n sA sB A B f a) =
  match shead (tApp n sA sB A B f a) with
  | Some (r, n0) => if (r =? k + o) && (n0 =? m)
      then vsafes kn p1 m o k f && vsafe kn p1 m o k a
      else vsafe kn p1 m o k f && vsafe kn p1 m o k a
  | None => vsafe kn p1 m o k f && vsafe kn p1 m o k a end.
Proof. reflexivity. Qed.

Lemma vt_app k n sA sB A B f a : vt kn p1 vlp m o k (tApp n sA sB A B f a) =
  match shead (tApp n sA sB A B f a) with
  | Some (r, n0) => if (r =? k + o) && (n0 =? m)
      then vlp 0 (vargs kn p1 vlp m o k f ++ [vt kn p1 vlp m o k a])
      else tApp n sA sB (vt kn p1 vlp m o k A) (vt kn p1 vlp m o (S k) B) (vt kn p1 vlp m o k f) (vt kn p1 vlp m o k a)
  | None => tApp n sA sB (vt kn p1 vlp m o k A) (vt kn p1 vlp m o (S k) B) (vt kn p1 vlp m o k f) (vt kn p1 vlp m o k a) end.
Proof. reflexivity. Qed.

Lemma vslot_list k γ γ' (hR : Rk k γ γ') args j :
  All (fun t => Box (vsafe kn p1 m o k t -> interp gA w γ t ≡ interp gB w γ' (vt kn p1 vlp m o k t))) args ->
  forallb id (mapi_rec (fun i a => (i == p1) || vsafe kn p1 m o k a) args j) ->
  (j <= p1 -> nth_error args (p1 - j) = Some (tRel (k + o))) ->
  mapi_rec (fun i x => if i == p1 then D else x) (map (interp gA w γ) args) j
  ≡ map (interp gB w γ') (mapi_rec (fun i a => if (i == p1) && match a with tRel n => n == k + o | _ => false end
       then a else vt kn p1 vlp m o k a) args j).
Proof.
  destruct hR as [h1 [h2 h3]].
  intros hA. induction hA as [|a l [ha] _ IH] in j |- *; cbn; [reflexivity|]. intros hb hn.
  apply andb_prop in hb as [hb hbs].
  destruct (j == p1) eqn:hj.
  - apply eqb_eq in hj. subst j. rewrite Nat.sub_diag in hn. cbn in hn. specialize (hn (le_n _)). injection hn as ->.
    rewrite eqb_refl. cbn. refine (fequal2 cons (sym h2) (IH _ hbs _)).
    intros hle. lia.
  - cbn in hb |- *. refine (fequal2 cons (ha hb) (IH _ hbs _)).
    intros hle. have hne : j <> p1 by (intros ->; rewrite eqb_refl in hj; discriminate).
    have e : p1 - j = S (p1 - S j) by lia. rewrite e in hn. exact (hn ltac:(lia)).
Qed.

Lemma vt_sim_box t : Box (forall k γ γ', Rk k γ γ' ->
  (vsafe kn p1 m o k t -> interp gA w γ t ≡ interp gB w γ' (vt kn p1 vlp m o k t)) ∧
  (vsafes kn p1 m o k t -> map (interp gA w γ) (sargs t) ≡ map (interp gB w γ') (vargs kn p1 vlp m o k t))).
Proof.
  induction t using term_forall_list_ind; constructor; intros k γ γ' hR; split.
  all: try (match goal with |- context [vt _ _ _ _ _ _ (tApp _ _ _ _ _ _ _)] => fail 1 | _ => cbn [vsafe vsafes sargs vargs vt] end).
  all: try solve [intros _; reflexivity].
  all: try solve [intros h; apply andb_prop in h as [h1 h2]; exact (vdef k γ γ' _ hR h1 h2)].
  - (* tRel *) intros _. destruct hR as [e1 [e2 e3]]. destruct (n =? k + o) eqn:hn.
    + apply Nat.eqb_eq in hn. subst n. cbn [interp]. exact (trans e1 (sym (hbare γ'))).
    + cbn [interp]. apply e3. now apply Nat.eqb_neq.
  - (* tProd *) intros h. apply andb_prop in h as [h1 h2]. destruct IHt1 as [IH1], IHt2 as [IH2].
    destruct (IH1 k γ γ' hR) as [e1 _]. cbn [interp].
    assert (hB : forall a, interp gA w (scons a γ) t2 ≡ interp gB w (scons a γ') (vt kn p1 vlp m o (S k) t2)).
    { intros a. destruct (IH2 (S k) _ _ (Rk_up k γ γ' a hR)) as [e2 _]. exact (e2 h2). }
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact (e1 h1)|intros a _; apply hB].
    + apply setPi_ext; [exact (e1 h1)|intros a _; apply hB].
  - (* tLambda *) intros h. apply andb_prop in h as [h1 h2]. destruct IHt1 as [IH1], IHt3 as [IH3].
    destruct (IH1 k γ γ' hR) as [e1 _]. cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (e1 h1)|]. intros a _.
    destruct (IH3 (S k) _ _ (Rk_up k γ γ' a hR)) as [e3 _]. exact (e3 h2).
  - (* tApp *) rewrite vsafe_app vt_app. destruct IHt3 as [IH3], IHt4 as [IH4].
    destruct (IH3 k γ γ' hR) as [e3 s3]. destruct (IH4 k γ γ' hR) as [e4 _].
    assert (hcong : vsafe kn p1 m o k t3 && vsafe kn p1 m o k t4 ->
      interp gA w γ (tApp n sA sB t1 t2 t3 t4) ≡ interp gB w γ' (tApp n sA sB (vt kn p1 vlp m o k t1) (vt kn p1 vlp m o (S k) t2) (vt kn p1 vlp m o k t3) (vt kn p1 vlp m o k t4))).
    { intros h. apply andb_prop in h as [h3 h4]. cbn [interp].
      destruct Sort.is_propositional; [reflexivity|exact (fequal2 app (e3 h3) (e4 h4))]. }
    destruct (shead (tApp n sA sB t1 t2 t3 t4)) as [[r n0]|] eqn:hs; [|exact hcong].
    destruct ((r =? k + o) && (n0 =? m)) eqn:hrm; [|exact hcong].
    apply andb_prop in hrm as [hr hnm]. apply Nat.eqb_eq in hr, hnm. subst r n0.
    destruct (shead_spine gA γ _ _ _ hs) as [hl [eL]].
    assert (hγ : γ (k + o) ≡ Fg) by (destruct hR as [x _]; exact x).
    intros h. apply andb_prop in h as [h3 h4].
    have hlen : #|vargs kn p1 vlp m o k t3 ++ [vt kn p1 vlp m o k t4]| = m
      by (cbn [sargs] in hl; rewrite vargs_sargs length_app length_map; rewrite length_app in hl; exact hl).
    refine (trans eL (trans (appN_congv _ _ _ hγ) (sym (trans (hfull γ' _ hlen) _)))).
    apply fequal. cbn [sargs]. rewrite !map_app.
    exact (sym (fequal2 (fun a b => a ++ b) (s3 h3) (fequal (fun x => [x]) (e4 h4)))).
  - (* tApp spine *) intros h. apply andb_prop in h as [h3 h4]. destruct IHt3 as [IH3], IHt4 as [IH4].
    destruct (IH3 k γ γ' hR) as [_ s3]. destruct (IH4 k γ γ' hR) as [e4 _].
    rewrite !map_app. exact (fequal2 (fun a b => a ++ b) (s3 h3) (fequal (fun x => [x]) (e4 h4))).
  - (* tInd *) intros h. cbn [interp]. destruct (inductive_mind i == kn) eqn:hk.
    + apply andb_prop in h as [h hb]. apply andb_prop in h as [hi hn].
      rewrite hi. cbn [andb].
      destruct i as [mi ii]. cbn in hk, hi. apply eqb_eq in hk, hi. subst mi ii.
      apply eqb_eq in hn.
      assert (hnth : nth p1 (map (interp gA w γ) args) ∅ ≡ Fg).
      { rewrite (nth_error_nth _ _ _ (map_nth_error (interp gA w γ) _ _ hn)). destruct hR as [x _]. exact x. }
      refine (trans (hself u _ hnth) (fequal _ _)).
      unfold setq, mapi. refine (vslot_list k γ γ' hR args 0 _ hb _).
      * refine (All_impl X _). intros t [ht]. constructor. intros hv. destruct (ht k γ γ' hR) as [x _]. exact (x hv).
      * intros _. rewrite Nat.sub_0_r. exact hn.
    + have hk' : (kn == inductive_mind i) = false.
      { destruct (kn == inductive_mind i) eqn:e; [|reflexivity]. apply eqb_eq in e. rewrite e eqb_refl in hk. discriminate. }
      rewrite andb_false_l. destruct hg as [_ [hgi _]].
      refine (trans (hgi i u w _ ltac:(now rewrite hk')) (fequal _ _)). rewrite map_map.
      refine (map_eqS_fb _ _ _ _ _ h). refine (All_impl X _). intros t [ht]. constructor. intros hv.
      destruct (ht k γ γ' hR) as [x _]. exact (x hv).
  - (* tConstruct *) intros h. cbn [interp]. refine (trans (hctor _ _ _ _ _) (fequal _ _)). rewrite map_map.
    refine (map_eqS_fb _ _ _ _ _ h). refine (All_impl X _). intros t [ht]. constructor. intros hv.
    destruct (ht k γ γ' hR) as [x _]. exact (x hv).
  - (* tUp *) intros h. destruct IHt as [IH]. destruct (IH k γ γ' hR) as [e _]. exact (e h).
  - (* tUpA *) intros h. destruct IHt2 as [IH]. destruct (IH k γ γ' hR) as [e _].
    destruct (phd (k + o) t2); exact (e h).
Qed.

Lemma vt_sim k γ γ' t : Rk k γ γ' -> vsafe kn p1 m o k t ->
  interp gA w γ t ≡ interp gB w γ' (vt kn p1 vlp m o k t).
Proof. intros hR. destruct (vt_sim_box t) as [h]. destruct (h k γ γ' hR) as [x _]. exact x. Qed.

End VSim.

(** Instantiation of [vt_sim]: the two environments are the block's own
    family [gV md (RX X)] and the virtual block's [gV (vmd md) (RX X')],
    [X'] reading tag 0 as [X] with slot [p1] erased and tag 1 as the
    family [Fg] (run 284, T1 step 2). *)
Section VInst.
Context (g0 : genv) (kn : kername) (p1 : nat) (md : mutual_inductive_body) (b : one_inductive_body)
  (hb : md.(ind_bodies) = [b]) (w : valuation) (X X' : ZFSet -> ZFSet) (Fg D : ZFSet).

Lemma vmd_bbnd0 w' : bbnd md w' 0 = bbnd (vmd kn p1 md) w' 0.
Proof. destruct md as [? ? ? ? bodies ? ?]. cbn in hb. subst bodies. destruct b. reflexivity. Qed.

Lemma vinst_self (hX : forall l, nth p1 l ∅ ≡ Fg -> X (AC.fcode 0 l) ≡ X' (AC.fcode 0 (setq p1 D l))) u l :
  nth p1 l ∅ ≡ Fg ->
  (gV g0 kn md (RX X)).(g_ind) (mkInd kn 0) u w l ≡ (gV g0 kn (vmd kn p1 md) (RX X')).(g_ind) (mkInd kn 0) u w (setq p1 D l).
Proof.
  intros h. unfold gV. cbn [g_ind inductive_mind inductive_ind]. rewrite eqb_refl. unfold fib, RX.
  rewrite vmd_bbnd0. exact (sep_in_eqS _ _ _ (hX l h)).
Qed.

Lemma pushl_snoc l a γ : pushl (l ++ [a]) γ = scons a (pushl l γ).
Proof. induction l as [|c l IH] in γ |- *; cbn; [reflexivity|apply IH]. Qed.

Lemma pushl_rels l γ : map (pushl l γ) (List.rev (seq 0 #|l|)) = l.
Proof.
  induction l as [|a l IH] using rev_ind; [reflexivity|].
  rewrite length_app Nat.add_1_r pushl_snoc. cbn [seq List.rev]. rewrite map_app.
  rewrite <- seq_shift, <- map_rev, map_map. cbn. f_equal. exact IH.
Qed.

(** The λ-telescope of [vlamp] read through closed domains. *)
Lemma interp_vlams g γ0 (ds : list (aname * sort * term)) (body : term) :
  Sort.is_propositional (vsort md) = false ->
  (forall A γ1 γ2, In A (map (fun '(_, _, A) => A) ds) -> interp g w γ1 A ≡ interp g w γ2 A) ->
  forall γ, interp g w γ (fold_right (fun '(na, sA, A) b => tLambda na sA (vsort md) A b b) body ds)
  ≡ lamN (map (fun '(_, _, A) => interp g w γ0 A) ds) (fun l => interp g w (pushl l γ) body).
Proof.
  intros hs. induction ds as [|[[na sA] A] ds IH]; intros hcl γ; cbn [fold_right map lamN]; [reflexivity|].
  cbn [interp]. rewrite hs. apply lam_ext.
  - apply hcl. left. reflexivity.
  - intros a _. apply IH. intros A' γ1 γ2 hA. apply hcl. right. exact hA.
Qed.

Lemma map_lift00 l : map (lift0 0) l = l.
Proof. induction l; cbn; [reflexivity|now rewrite lift0_id IHl]. Qed.

Lemma vinst_full γ' args (PT : term) :
  #|args| = #|vdoms PT| ->
  (forall l, X' (AC.fcode 1 l) ≡ appN Fg l) ->
  (forall l, appN Fg l ⊂ bbnd (vmd kn p1 md) (subst_instance_valuation (abstract_ind_instance md) w) 1) ->
  interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ' (vlamp kn md PT 0 args)
  ≡ appN Fg (map (interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ') args).
Proof.
  intros hl hX1 hsub. unfold vlamp. cbv zeta. rewrite Nat.sub_0_r skipn_all. cbn [fold_right seq map List.rev].
  rewrite app_nil_r. cbn [interp]. rewrite map_lift00.
  unfold gV. cbn [g_ind inductive_mind inductive_ind]. rewrite eqb_refl. unfold fib, RX.
  refine (trans (sep_in_eqS _ _ _ (hX1 _)) _).
  apply ZFext.
  - intros x hx. apply ZFincomp in hx. exact (sndS hx).
  - intros x hx. apply ZFincomp. split; [exact (hsub _ x hx)|exact hx].
Qed.

(** The bare parameter is the graph of the virtual member (run 286). *)
Lemma vinst_bare γ' (PT : term) :
  (forall A γ1 γ2, In A (map (fun '(_, _, A) => A) (vdoms PT)) ->
     interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ1 A ≡ interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ2 A) ->
  Sort.is_propositional (vsort md) = false ->
  Fg ≡ lamN (map (fun '(_, _, A) => interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ' A) (vdoms PT)) (fun l => X' (AC.fcode 1 l)) ->
  (forall l, X' (AC.fcode 1 l) ⊂ bbnd (vmd kn p1 md) (subst_instance_valuation (abstract_ind_instance md) w) 1) ->
  interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ' (vlamp kn md PT #|vdoms PT| []) ≡ Fg.
Proof.
  intros hcl hs hF hsub. refine (trans _ (sym hF)). unfold vlamp. cbv zeta.
  rewrite Nat.sub_diag skipn_O. cbn [map List.app].
  refine (trans (interp_vlams _ γ' _ _ hs hcl γ') _).
  apply lamN_ext. intros l hl. rewrite length_map in hl.
  cbn [interp]. rewrite <- map_rev, map_map. cbn [interp]. rewrite <- hl, pushl_rels.
  unfold gV. cbn [g_ind inductive_mind inductive_ind]. rewrite eqb_refl. unfold fib, RX.
  apply ZFext.
  - intros x hx. apply ZFincomp in hx. exact (sndS hx).
  - intros x hx. apply ZFincomp. split; [exact (hsub _ x hx)|exact hx].
Qed.

End VInst.

(** ** A field and its virtual-member transform (run 286, T1 step c, field level)

    The constructor field [T] of the block [md], interpreted with the family
    [X] and its parameter [p1] read as the graph [Fg], equals its transform
    [vfld T] in [vmd], interpreted with [X'] and the parameter read as [D],
    as soon as [X'] agrees with [X] on the block member (shifting the
    parameter slot to [D]) and with the fibres of [Fg] on [virtP]. *)
Section VField.
Context (g0 : genv) (kn : kername) (p1 : nat) (md : mutual_inductive_body) (b : one_inductive_body)
  (hb : md.(ind_bodies) = [b]) (w : valuation) (X X' : ZFSet -> ZFSet) (Fg D : ZFSet).

Let PT := vptype p1 md.
Let gA := gV g0 kn md (RX X).
Let gB := gV g0 kn (vmd kn p1 md) (RX X').

Context (hX : forall l, nth p1 l ∅ ≡ Fg -> X (AC.fcode 0 l) ≡ X' (AC.fcode 0 (setq p1 D l)))
  (hXF : forall l, X' (AC.fcode 1 l) ≡ appN Fg l)
  (hFb : forall l, appN Fg l ⊂ bbnd (vmd kn p1 md) (subst_instance_valuation (abstract_ind_instance md) w) 1)
  (hcl : forall A γ1 γ2, In A (map (fun '(_, _, A) => A) (vdoms PT)) -> interp gB w γ1 A ≡ interp gB w γ2 A)
  (hns : Sort.is_propositional (vsort md) = false)
  (hFg : forall γ', Fg ≡ lamN (map (fun '(_, _, A) => interp gB w γ' A) (vdoms PT)) (fun l => X' (AC.fcode 1 l))).

Lemma vfld_sim k γ γ' T : Rk (k - S p1) Fg D 0 γ γ' ->
  vsafe kn p1 #|vdoms PT| (k - S p1) 0 T ->
  interp gA w γ T ≡ interp gB w γ' (vfld kn p1 md k T).
Proof.
  intros hR hs. unfold vfld. fold PT.
  refine (vt_sim kn p1 (vlamp kn md PT) #|vdoms PT| (k - S p1) gA gB w Fg D (fun _ _ _ => eqS_refl _) _ (fun _ _ _ _ _ => eqS_refl _)
    _ _ _ 0 γ γ' T hR hs).
  - exact (genv_agree_trans _ _ _ _ (gV_gb_agree g0 kn md (RX X)) (genv_agree_sym _ _ _ (gV_gb_agree g0 kn (vmd kn p1 md) (RX X')))).
  - intros u l h. exact (vinst_self g0 kn p1 md b hb w X X' Fg D hX u l h).
  - intros γ'0. exact (vinst_bare g0 kn p1 md w X' Fg γ'0 PT hcl hns (hFg γ'0) (fun l => transpS (fun s => s ⊂ _) (sym (hXF l)) (hFb l))).
  - intros γ'0 args hl. exact (vinst_full g0 kn p1 md w X' Fg γ'0 args PT hl hXF hFb).
Qed.
End VField.

End ModelVirtualMember.
