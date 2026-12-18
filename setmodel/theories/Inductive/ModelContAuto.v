(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContOk ModelSatLvl ModelPCUICLemmas.

(** * Run 255: the family container of a block from booleans

    [ccomp_fam_gen] ([ModelContainerFam]) gives the family [ccomp] of a
    generic block from a list of premises.  Here every premise but the
    smallness oracle [hok] of the environment follows from one boolean,
    [famc_okb]:
    - the parameter telescope is split at [p1] ([Q1], [dP], [Q2]);
    - the type of the family parameter [dP] is a telescope of products
      [Π x1 : D1 .. Π xm : Dm, tSort s0] whose domains do not depend on the
      earlier binders and are small ([pi_okb]);
    - the domains [Ds] of [ccomp_fam_gen] are the interpretations of the
      [Di] ([famDs]) and its guard [Gidx] is the typing of the prefix
      ([famGidx]).
    Additive, outside the [Include] chain of the theories. *)

Module ModelContAuto (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelSatLvl.ModelSatLvl Z C.
Import L.
Set Default Goal Selector "!".

(** ** Sorts *)

Lemma sort_univ_in v (s : sort) X :
  Sort.is_propositional s = false -> X ∈ 𝕍 (lvl v s) -> X ∈ interp_sort v s.
Proof. destruct s; cbn; easy. Qed.

Lemma sort_univ_eq v (s : sort) :
  Sort.is_propositional s = false -> interp_sort v s = 𝕍 (lvl v s).
Proof. destruct s; cbn; easy. Qed.

(** ** The domain telescope of the family parameter *)

(** [lowr i D]: [D] read below [i] binders it does not use. *)
Definition lowr (i : nat) (t : term) : term := subst (repeat (tRel 0) i) 0 t.

(** Run 262: the family type [Π doms, tSort sL] of a container read
    cumulatively. [topsort t] is the sort of the type [t] (one above its
    leaf for a sort); each product's codomain sort bounds the sort of its
    codomain, and the leaf [sL] is below [s0] under every valuation (the
    family's values are small at [s0]). The converse [s0 ≤ sL], needed to
    build a family from small values, is a guard ([pi_leaf]). *)
Lemma lvl_super v s : Sort.is_propositional s = false -> lvl v (Sort.super s) = S (lvl v s).
Proof.
  intros h. unfold lvl. rw to_csort_super.
  destruct s as [| |u]; try discriminate. cbn. reflexivity.
Qed.

Definition topsort (t : term) : sort :=
  match t with
  | tSort s => Sort.super s
  | tProd _ s1 s2 _ _ => Sort.sort_of_product s1 s2
  | _ => sProp
  end.

Fixpoint pi_leaf (t : term) : sort :=
  match t with
  | tProd _ _ _ _ B => pi_leaf B
  | tSort s => s
  | _ => sProp
  end.

Lemma lvl_cod_le v s1 s2 : Sort.is_propositional s2 = false ->
  lvl v s2 <= lvl v (Sort.sort_of_product s1 s2).
Proof.
  intros h. destruct s2 as [| |u2]; try discriminate.
  unfold lvl. rw to_csort_sort_of_product. destruct s1; cbn; lia.
Qed.

(** Run 264: the leaf check [lb] is a parameter (a sort below [s0]).
    Run 263: for any term check [fs] of the domains; [pi_okb] is the
    instance [fsmallb ok]. *)
Fixpoint pi_okgb (lb : sort -> bool) (fs : term -> bool) (i : nat) (t : term) : bool :=
  match t with
  | tProd _ s1 s2 D B =>
    if (if (if (if negb (Sort.is_propositional s2) then lvl_leb (topsort B) s2 else false) then
    (lift0 i (lowr i D) == D) else false) then fs (lowr i D) else false) then pi_okgb lb fs (S i) B else false
  | tSort s => if negb (Sort.is_propositional s) then lb s else false
  | _ => false
  end.

(** Run 266: the telescope check of the non-family parameters, which also
    accepts a propositional leaf (a relation into [Prop]: its inhabitants
    are subsets of [oneS], small at every level). *)
Fixpoint pi_subgb (lb : sort -> bool) (fs : term -> bool) (i : nat) (t : term) : bool :=
  match t with
  | tProd _ s1 s2 D B =>
    if (if (if (if negb (Sort.is_propositional s2) then lvl_leb (topsort B) s2 else false) then
    (lift0 i (lowr i D) == D) else false) then fs (lowr i D) else false) then pi_subgb lb fs (S i) B else false
  | tSort s => if Sort.is_propositional s then true else lb s
  | _ => false
  end.

Definition pi_okb (ok : inductive -> Instance.t -> nat -> bool) (s0 : sort) (i : nat) (t : term) : bool :=
  pi_okgb (fun s => lvl_leb s s0) (fsmallb ok) i t.

Fixpoint pidoms (i : nat) (t : term) : list term :=
  match t with
  | tProd _ _ _ D B => lowr i D :: pidoms (S i) B
  | _ => []
  end.

Lemma appN_pi_small n k A B F a l : F ∈ setPi k A B -> A ∈ 𝕍 n ->
  (forall a, a ∈ A -> appN (app F a) l ∈ 𝕍 n) -> appN (app F a) l ∈ 𝕍 n.
Proof.
  intros hF hA hv.
  apply (sub_in_univ n _ (⋃ (repl A (fun a => appN (app F a) l)))).
  - intros z hz. destruct (appN_inhab _ l z hz) as [y hy].
    destruct (in_app_inv F a y hy) as [p hp].
    have hF' := hF. apply ZFincomp in hF'. destruct hF' as [harr _].
    apply ZFincomp in harr. destruct harr as [hsub _]. apply ZFinpower in hsub.
    have ha := fstS (setMkPair_detyping (hsub _ hp)).
    apply ZFinunion. exists (appN (app F a) l).
    split; [exact (repl_in A (fun a => appN (app F a) l) a ha)|exact hz].
  - apply union_in_univ; [exact (repl_in_univ n A _ hA hv)|].
    intros y hy. apply in_repl in hy. destruct hy as [x [hx e]].
    exact (transpS (fun s => s ∈ 𝕍 n) (sym e) (hv x hx)).
Qed.

(** Run 264: an element of a product with a small domain and small
    codomain values is small, whatever the level of the product. *)
Lemma pi_elem_small n k A B x : A ∈ 𝕍 n -> (forall a, a ∈ A -> forall y, y ∈ B a -> y ∈ 𝕍 n) ->
  x ∈ setPi k A B -> x ∈ 𝕍 n.
Proof.
  intros hA hB hx. apply ZFincomp in hx. destruct hx as [hf hv].
  destruct (Nat.le_gt_cases n k) as [hle|hlt].
  - have hf' := setArr_cod_restrict hf (fun a ha => hB a ha _ (hv a ha)) (univ_le_incl hle).
    exact (setArr_big_typing hA (fun y hy => hy) x hf').
  - exact (setArr_big_typing hA (univ_le_incl (Nat.lt_le_incl _ _ hlt)) x hf).
Qed.

Section PiTel.
Context (gb : genv) (w : valuation) (fs : term -> bool) (s0 : sort)
  (hs0 : Sort.is_propositional s0 = false)
  (hfs0 : forall γ t, fs t -> (forall m, γ m ∈ 𝕍 (lvl w s0)) -> interp gb w γ t ∈ 𝕍 (lvl w s0))
  (lb : sort -> bool) (hlb : forall s, lb s -> lvl w s <= lvl w s0).
Let n := lvl w s0.

Lemma pi_dom_eq i γ0 γ D : lift0 i (lowr i D) = D -> (forall m, γ (i + m) ≡ γ0 m) ->
  interp gb w γ D ≡ interp gb w γ0 (lowr i D).
Proof.
  intros e hγ. refine (@eq_sind term (lift0 i (lowr i D)) (fun t => interp gb w γ t ≡ interp gb w γ0 (lowr i D)) _ D e).
  refine (trans (interp_lift0 gb w i _ γ) _). apply interp_ext. exact hγ.
Qed.

Lemma pi_dom_small i γ0 γ D : lift0 i (lowr i D) = D -> (forall m, γ (i + m) ≡ γ0 m) ->
  (forall m, γ0 m ∈ 𝕍 n) -> fs (lowr i D) -> interp gb w γ D ∈ 𝕍 n.
Proof.
  intros e hγ h0 hs. refine (transpS (fun A => A ∈ 𝕍 n) (sym (pi_dom_eq i γ0 γ D e hγ)) _).
  exact (hfs0 γ0 _ hs h0).
Qed.

Ltac pi_parts hb :=
  let hs2 := fresh "hs2" in let hB := fresh "hB" in let hD := fresh "hD" in
  let hlift := fresh "hlift" in let hsp := fresh "hsp" in
  apply andb_prop in hb as [hb hB]; apply andb_prop in hb as [hb hD];
  apply andb_prop in hb as [hb hlift]; apply andb_prop in hb as [hs2 hsp];
  apply eqb_eq in hlift; apply negb_true_iff in hs2.

Lemma pi_leaf_in u x : (if negb (Sort.is_propositional u) then lb u else false) ->
  x ∈ interp_sort w u -> x ∈ 𝕍 n.
Proof.
  intros hb hx. have hp := bool_l hb. apply negb_true_iff in hp.
  exact (univ_le_incl (hlb u (bool_r hb)) _ (in_type_univ w u x hp hx)).
Qed.

Lemma pi_tel_small t : forall i γ0 γ Pv l, pi_okgb lb fs i t -> (forall m, γ0 m ∈ 𝕍 n) ->
  (forall m, γ (i + m) ≡ γ0 m) -> (forall m, γ m ∈ 𝕍 n) ->
  Pv ∈ interp gb w γ t -> #|l| = #|pidoms i t| -> appN Pv l ∈ 𝕍 n.
Proof.
  induction t; intros i0 γ0 γ Pv l0 hb h0 hγ hγs hP hl; cbn in hb; try discriminate; rename i0 into i; rename l0 into l.
  - destruct l; [|discriminate]. cbn. cbn in hP. exact (pi_leaf_in u Pv hb hP).
  - pi_parts hb.
    destruct l as [|a l]; [discriminate|]. injection hl as hl. cbn [appN].
    cbn in hP. rw hs2 in hP.
    have hA := pi_dom_small i γ0 γ t1 hlift hγ h0 hD.
    apply (appN_pi_small n _ _ _ Pv a l hP hA). intros b hbA.
    apply (IHt2 (S i) γ0 (scons b γ) _ l hB h0 hγ); [|exact (app_in_pi _ _ _ _ _ hP hbA)|exact hl].
    intros [|m]; [exact (ZFuniv_trans _ _ _ hbA hA)|exact (hγs m)].
Qed.

Lemma pi_leaf_lt t : forall i, pi_okgb lb fs i t -> lvl w (pi_leaf t) < lvl w (topsort t).
Proof.
  induction t; intros i0 hb; cbn in hb; try discriminate.
  - cbn. apply andb_prop in hb as [hp _]. apply negb_true_iff in hp. rw (lvl_super w u hp). lia.
  - pi_parts hb. cbn [pi_leaf topsort]. have := IHt2 _ hB. have := lvl_leb_le w _ _ hsp.
    have := lvl_cod_le w sA sB hs2. lia.
Qed.

Lemma pi_tel_typ t : forall i γ0 γ, pi_okgb lb fs i t -> n <= lvl w (pi_leaf t) -> (forall m, γ0 m ∈ 𝕍 n) ->
  (forall m, γ (i + m) ≡ γ0 m) -> interp gb w γ t ∈ 𝕍 (lvl w (topsort t)).
Proof.
  induction t; intros i0 γ0 γ hb hab h0 hγ; cbn in hb; try discriminate; rename i0 into i.
  - apply andb_prop in hb as [hp _]. apply negb_true_iff in hp.
    cbn. rw (lvl_super w u hp) (sort_univ_eq w u hp). exact (ZFuniv_hierarchy _).
  - have hlt := pi_leaf_lt (tProd na sA sB t1 t2) i hb. pi_parts hb.
    cbn [pi_leaf topsort] in hab. cbn [pi_leaf topsort] in hlt.
    have hk : n <= lvl w (Sort.sort_of_product sA sB) := ltac:(lia).
    cbn. rw hs2.
    have hA := pi_dom_small i γ0 γ t1 hlift hγ h0 hD.
    apply setPi_typing; [exact (univ_le_incl hk _ hA)|].
    intros b _. refine (univ_le_incl _ _ (IHt2 (S i) γ0 (scons b γ) hB hab h0 hγ)).
    have := lvl_leb_le w _ _ hsp. have := lvl_cod_le w sA sB hs2. lia.
Qed.

Lemma pi_tel_lam t : forall i γ0 γ f, pi_okgb lb fs i t -> n <= lvl w (pi_leaf t) -> (forall m, γ0 m ∈ 𝕍 n) ->
  (forall m, γ (i + m) ≡ γ0 m) -> (forall l, f l ∈ 𝕍 n) ->
  lamN (map (interp gb w γ0) (pidoms i t)) f ∈ interp gb w γ t.
Proof.
  induction t; intros i0 γ0 γ f0 hb hab h0 hγ hf; cbn in hb; try discriminate; rename i0 into i; rename f0 into f.
  - apply andb_prop in hb as [hp _]. apply negb_true_iff in hp. cbn in hab |- *.
    exact (sort_univ_in w u _ hp (univ_le_incl hab _ (hf []))).
  - have hB0 := hb. pi_parts hb. cbn [pi_leaf] in hab.
    cbn [pidoms map lamN interp]. rw hs2.
    refine (transpS (fun A => _ ∈ setPi _ A _) (sym (pi_dom_eq i γ0 γ t1 hlift hγ)) _).
    apply lam_in_pi.
    + intros b _. refine (univ_le_incl _ _ (pi_tel_typ t2 (S i) γ0 (scons b γ) hB hab h0 hγ)).
      have := lvl_leb_le w _ _ hsp. have := lvl_cod_le w sA sB hs2. lia.
    + intros b _. exact (IHt2 (S i) γ0 (scons b γ) (fun l => f (b :: l)) hB hab h0 hγ (fun l => hf _)).
Qed.

(** Run 264: the inhabitants of an accepted telescope type are small. *)
Lemma pi_tel_sub t : forall i γ0 γ x, pi_okgb lb fs i t -> (forall m, γ0 m ∈ 𝕍 n) ->
  (forall m, γ (i + m) ≡ γ0 m) -> (forall m, γ m ∈ 𝕍 n) -> x ∈ interp gb w γ t -> x ∈ 𝕍 n.
Proof.
  induction t; intros i0 γ0 γ x hb h0 hγ hγs hx; cbn in hb; try discriminate; rename i0 into i.
  - cbn in hx. exact (pi_leaf_in u x hb hx).
  - pi_parts hb. cbn in hx. rw hs2 in hx.
    have hA := pi_dom_small i γ0 γ t1 hlift hγ h0 hD.
    refine (pi_elem_small n _ _ _ x hA _ hx). intros b hbA y hy.
    apply (IHt2 (S i) γ0 (scons b γ) y hB h0 hγ); [|exact hy].
    intros [|m]; [exact (ZFuniv_trans _ _ _ hbA hA)|exact (hγs m)].
Qed.

Lemma pi_sub_sub t : forall i γ0 γ x, pi_subgb lb fs i t -> (forall m, γ0 m ∈ 𝕍 n) ->
  (forall m, γ (i + m) ≡ γ0 m) -> (forall m, γ m ∈ 𝕍 n) -> x ∈ interp gb w γ t -> x ∈ 𝕍 n.
Proof.
  induction t; intros i0 γ0 γ x hb h0 hγ hγs hx; cbn in hb; try discriminate; rename i0 into i.
  - cbn in hx. destruct (Sort.is_propositional u) eqn:hp.
    + have e : interp_sort w u = 𝒫 oneS by (destruct u; try discriminate; reflexivity).
      rw e in hx. exact (ZFuniv_trans _ _ _ hx (prop_in_univ n)).
    + exact (pi_leaf_in u x (ltac:(rw hp; exact hb)) hx).
  - pi_parts hb. cbn in hx. rw hs2 in hx.
    have hA := pi_dom_small i γ0 γ t1 hlift hγ h0 hD.
    refine (pi_elem_small n _ _ _ x hA _ hx). intros b hbA y hy.
    apply (IHt2 (S i) γ0 (scons b γ) y hB h0 hγ); [|exact hy].
    intros [|m]; [exact (ZFuniv_trans _ _ _ hbA hA)|exact (hγs m)].
Qed.

End PiTel.

Lemma length_pidoms_map g w γ i t : #|map (interp g w γ) (pidoms i t)| = #|pidoms i t|.
Proof. apply length_map. Qed.

(** ** The prefix of the family parameter *)

Lemma tsat_sorts_firstn (gb : genv) (w : valuation) (s0 : sort) (hp : Sort.is_propositional s0 = false) Q :
  qsortsb s0 Q -> forall γ bs, tsat gb w Q γ bs -> forall i, nth i (firstn #|Q| bs) ∅ ∈ 𝕍 (lvl w s0).
Proof.
  induction Q as [|d Q IH]; intros hq γ bs ht i.
  - destruct i; apply empty_in_univ.
  - cbn in hq. have hd := bool_l hq. have hQ := bool_r hq.
    destruct (decl_body d) eqn:hb; [discriminate|]. destruct (decl_type d) eqn:hty; try discriminate.
    cbn in ht. rw hb hty in ht. destruct ht as [h1 h2]. cbn in h1.
    destruct bs as [|b bs]; [destruct i; apply empty_in_univ|].
    destruct i as [|i]; cbn.
    + exact (lvl_leb_in _ _ _ _ hd hp h1).
    + exact (IH hQ _ _ h2 i).
Qed.

Lemma tsat_sorts_firstng (gb : genv) (w : valuation) (s0 : sort) (hp : Sort.is_propositional s0 = false)
  (H : valuation -> Prop) (fs : term -> bool) (hfs0 : qs_sound gb (fun w => lvl w s0) H fs) (hw : H w) Q :
  qsortsgb fs s0 Q -> forall γ bs, (forall m, γ m ∈ 𝕍 (lvl w s0)) -> tsat gb w Q γ bs ->
  forall i, nth i (firstn #|Q| bs) ∅ ∈ 𝕍 (lvl w s0).
Proof.
  induction Q as [|d Q IH]; intros hq γ bs hγ ht i.
  - destruct i; apply empty_in_univ.
  - cbn in hq. have hd := bool_l hq. have hQ := bool_r hq.
    destruct (decl_body d) eqn:hb; [discriminate|].
    cbn in ht. rw hb in ht. destruct ht as [h1 h2]. cbn in h1.
    destruct bs as [|b bs]; [destruct i; apply empty_in_univ|]. cbn in h1, h2.
    assert (hb0 : b ∈ 𝕍 (lvl w s0)).
    { destruct (fs (decl_type d)) eqn:hf.
      - exact (hfs0 w γ _ _ hw hf hγ h1).
      - change (is_true ((match decl_type d with tSort s => lvl_leb s s0 | _ => false end) || false)) in hd.
        rw orb_false_r in hd.
        destruct (decl_type d) eqn:hty; try discriminate. exact (lvl_leb_in _ _ _ _ hd hp h1). }
    destruct i as [|i]; cbn; [exact hb0|].
    apply (IH hQ (scons b γ) bs); [|exact h2].
    intros [|m]; [exact hb0|exact (hγ m)].
Qed.


Lemma nth_repeat_empty k i : nth i (repeat ∅ k) ∅ = ∅.
Proof. induction k as [|k IH] in i |- *; destruct i; cbn; auto. Qed.

Lemma nth_app_small n (l1 l2 : list ZFSet) : (forall i, nth i l1 ∅ ∈ 𝕍 n) -> (forall i, nth i l2 ∅ ∈ 𝕍 n) ->
  forall i, nth i (l1 ++ l2) ∅ ∈ 𝕍 n.
Proof.
  intros h1 h2 i. destruct (Nat.ltb_spec i #|l1|) as [hi|hi].
  - rw app_nth1; [exact hi|]. apply h1.
  - rw app_nth2; [exact hi|]. apply h2.
Qed.

(** ** The family container of a block from booleans *)

Section FamAuto.
Context (gb : genv) (kn : kername) (mdecl : mutual_inductive_body) (p1 nq : nat)
  (fs : term -> bool) (s0 : sort) (lb : sort -> bool)
  (* Run 266: the container-field kind accepted by [kind_okF]. *)
  (cfb : nat -> term -> bool).

Definition famQ1 : list context_decl := firstn p1 (ptel mdecl).
Definition famdP : context_decl := nth p1 (ptel mdecl) (vass {| binder_name := nAnon; binder_relevance := Relevant |} s0 (tSort s0)).
Definition famQ2 : list context_decl := skipn (S p1) (ptel mdecl).
Definition famm : nat := #|pidoms 0 famdP.(decl_type)|.
(** The leaf sort of the family parameter's type (run 262). *)
Definition famsL : sort := pi_leaf famdP.(decl_type).

Definition famDs (w : valuation) (idx : list ZFSet) : list ZFSet :=
  map (interp gb w (pushl (padF p1 (firstn p1 idx)) junk)) (pidoms 0 famdP.(decl_type)).
Definition famGidx (w : valuation) (idx : list ZFSet) : SProp :=
  leS p1 #|idx| ∧ tsat gb w famQ1 junk (firstn p1 idx).

(** The boolean of a family container block. *)
(** Run 264: a parameter may also have a telescope type [Π Γ. s] with
    small domains and a leaf [s] below [s0] ([lb]). *)
(** Run 266: the fields of the container-field kind [cfb] are not checked small by [fs]. *)
(** Run 310: the W-style fields ([pviewF]) are not checked small by [fs] either
    (their domain is, by [pdomsb]).  Run 312: nor the products over the
    family parameter ([qviewF]). *)
Definition skipK (k : nat) (t : term) : bool :=
  if skipF kn mdecl p1 k t then true else
  match pviewF kn mdecl p1 k t with Some _ => true | None =>
  match qviewF kn mdecl p1 nq k t with Some _ => true | None => cfb k t end end.

Definition famqb (t : term) : bool := if fs t then true else pi_subgb lb fs 0 t.

(** Run 310: the domains of the W-style fields ([pviewF]) are small by [fs].
    Run 312: and those of the products over the family parameter ([pdomF]). *)
Definition pdomsb : bool :=
  forallb (fun idecl => forallb (fun cdecl =>
      allj (fun i d => forallb fs (pdomF kn mdecl p1 nq (nq + i) d.(decl_type))) 0 (ctel cdecl))
    idecl.(ind_ctors)) mdecl.(ind_bodies).

(** Run 327 (R321 stage C): the flagged views.  With [rq] the domains of
    the W-style fields and of the products over the family parameter may
    read the parameters before the family slot ([pviewR]/[qviewR]); at
    [rq = false] these are [skipK]/[pdomsb] (by conversion). *)
Definition skipKR (rq : bool) (k : nat) (t : term) : bool :=
  if skipF kn mdecl p1 k t then true else
  match pviewR kn mdecl p1 rq k t with Some _ => true | None =>
  match qviewR kn mdecl p1 nq rq k t with Some _ => true | None => cfb k t end end.

Definition pdomsbR (rq : bool) : bool :=
  forallb (fun idecl => forallb (fun cdecl =>
      allj (fun i d => forallb fs (pdomR kn mdecl p1 nq rq (nq + i) d.(decl_type))) 0 (ctel cdecl))
    idecl.(ind_ctors)) mdecl.(ind_bodies).

(** The checks of a family container block, for a body check [bo] and a
    field skip [sk]. *)
Definition famc_chain (bo : one_inductive_body -> bool) (sk : nat -> term -> bool) : bool :=
  let ai := abstract_ind_instance mdecl in
  (* Run 264: the [&&] chain as nested [if]s (lazy under [vm_compute]). *)
  if if if if if if if if if if if if if if (mdecl.(ind_npars) =? p1 + S nq)
  then (#|ptel mdecl| =? p1 + S nq) else false
  then match famdP.(decl_body) with None => true | Some _ => false end else false
  then no_ind_occ kn famdP.(decl_type) else false
  then free_tel kn mdecl 0 famQ1 else false
  then free_tel kn mdecl 0 famQ2 else false
  then forallb (fun idecl => bo idecl && lvl_eqb idecl.(ind_sort) s0) mdecl.(ind_bodies) else false
  then (famdP.(decl_type)@[ai] == famdP.(decl_type)) else false
  then (subst_instance_sort ai s0 == s0) else false
  then negb (Sort.is_propositional s0) else false
  then cont_posb kn mdecl else false
  then fields_smallgb fs sk nq mdecl else false
  then qsortsgb famqb s0 famQ1 else false
  then qsortsgb famqb s0 famQ2 else false
  then pi_okgb lb fs 0 famdP.(decl_type) else false.

Definition famc_okgb0 : bool := famc_chain (body_okF kn mdecl p1 nq famm cfb) skipK.

Definition famc_okgb : bool := if famc_okgb0 then pdomsb else false.

(** Run 327: the flagged check (domains may read the parameters before the
    family slot). *)
Definition famc_okgb0R : bool := famc_chain (body_okR kn mdecl p1 nq famm cfb true) (skipKR true).
Definition famc_okgbR : bool := if famc_okgb0R then pdomsbR true else false.

Ltac splitb h := repeat match type of h with
  | is_true (_ && _) => let a := fresh "hb" in apply andb_prop in h as [h a]
  | (_ && _) = true => let a := fresh "hb" in apply andb_prop in h as [h a] end.

(** The parts of either check, at the flag [rq]. *)
Definition famc_partsT (rq : bool) : Type :=
  (pdomsbR rq = true) *
  (mdecl.(ind_npars) = p1 + S nq) * (#|ptel mdecl| = p1 + S nq) *
  (famdP.(decl_body) = None) * no_ind_occ kn famdP.(decl_type) *
  free_tel kn mdecl 0 famQ1 * free_tel kn mdecl 0 famQ2 *
  (forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> body_okR kn mdecl p1 nq famm cfb rq idecl * lvl_eqb idecl.(ind_sort) s0) *
  ((famdP.(decl_type)@[abstract_ind_instance mdecl] == famdP.(decl_type)) = true) *
  (subst_instance_sort (abstract_ind_instance mdecl) s0 = s0) *
  (Sort.is_propositional s0 = false) * cont_posb kn mdecl *
  fields_smallgb fs (skipKR rq) nq mdecl * qsortsgb famqb s0 famQ1 * qsortsgb famqb s0 famQ2 *
  pi_okgb lb fs 0 famdP.(decl_type).

Lemma famc_parts_gen rq (bo : one_inductive_body -> bool) (hbo : forall idecl, bo idecl -> body_okR kn mdecl p1 nq famm cfb rq idecl) :
  famc_chain bo (skipKR rq) = true -> pdomsbR rq = true -> famc_partsT rq.
Proof.
  intros hb hpd.
  (* the nested [if]s of [famc_chain] are the [&&] chain by conversion *)
  have h : (mdecl.(ind_npars) =? p1 + S nq) && (#|ptel mdecl| =? p1 + S nq) &&
    match famdP.(decl_body) with None => true | Some _ => false end &&
    no_ind_occ kn famdP.(decl_type) &&
    free_tel kn mdecl 0 famQ1 && free_tel kn mdecl 0 famQ2 &&
    forallb (fun idecl => bo idecl && lvl_eqb idecl.(ind_sort) s0) mdecl.(ind_bodies) &&
    (famdP.(decl_type)@[abstract_ind_instance mdecl] == famdP.(decl_type)) &&
    (subst_instance_sort (abstract_ind_instance mdecl) s0 == s0) &&
    negb (Sort.is_propositional s0) && cont_posb kn mdecl &&
    fields_smallgb fs (skipKR rq) nq mdecl && qsortsgb famqb s0 famQ1 && qsortsgb famqb s0 famQ2 &&
    pi_okgb lb fs 0 famdP.(decl_type) := hb.
  splitb h.
  repeat split; try assumption.
  all: try (apply (proj1 (Nat.eqb_eq _ _)); assumption).
  all: try (apply eqb_eq; assumption).
  all: try (match goal with |- forall j idecl, _ -> _ =>
      intros j idecl hj; have e := nth_error_In _ _ hj; eapply forallb_forall in hb8; [|exact e] end).
  all: try exact (hbo _ (bool_l hb8)).
  all: try exact (eqb_eq _ _ (bool_r hb8)).
  all: try (destruct (Sort.is_propositional s0); [discriminate|reflexivity]).
  all: try (destruct (decl_body famdP); [discriminate|reflexivity]).
  all: match goal with hj : nth_error _ _ = Some _ |- _ =>
      have e := nth_error_In _ _ hj; eapply forallb_forall in hb8; [|exact e] end.
  - exact (hbo _ (bool_l hb8)).
  - exact (bool_r hb8).
Qed.

Lemma famc_parts (hb : famc_okgb) : famc_partsT false.
Proof.
  have h : famc_okgb = true := hb. unfold famc_okgb in h.
  destruct famc_okgb0 eqn:e; [|discriminate].
  exact (famc_parts_gen false _ (body_okF_R kn mdecl p1 nq famm cfb) e h).
Qed.

Lemma famc_partsR (hb : famc_okgbR) : famc_partsT true.
Proof.
  have h : famc_okgbR = true := hb. unfold famc_okgbR in h.
  destruct famc_okgb0R eqn:e; [|discriminate].
  exact (famc_parts_gen true _ (fun _ h => h) e h).
Qed.

Context (rq : bool) (hFP : famc_partsT rq).

Let fc_pd := hFP.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.
Let fc_np := hFP.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.
Let fc_len := hFP.1.1.1.1.1.1.1.1.1.1.1.1.1.2.
Let fc_body := hFP.1.1.1.1.1.1.1.1.1.1.1.1.2.
Let fc_Pkn := hFP.1.1.1.1.1.1.1.1.1.1.1.2.
Let fc_Q1 := hFP.1.1.1.1.1.1.1.1.1.1.2.
Let fc_Q2 := hFP.1.1.1.1.1.1.1.1.1.2.
Let fc_bodies := hFP.1.1.1.1.1.1.1.1.2.
Let fc_Pu := hFP.1.1.1.1.1.1.1.2.
Let fc_sinst := hFP.1.1.1.1.1.1.2.
Let fc_np0 := hFP.1.1.1.1.1.2.
Let fc_pos := hFP.1.1.1.1.2.
Let fc_fs := hFP.1.1.1.2.
Let fc_qs1 := hFP.1.1.2.
Let fc_qs2 := hFP.1.2.
Let fc_pi := hFP.2.

Lemma famc_hpt : ptel mdecl = famQ1 ++ famdP :: famQ2.
Proof. unfold famQ1, famdP, famQ2. symmetry. apply split_nth. rw fc_len. lia. Qed.

Lemma famc_hQ1l : #|famQ1| = p1.
Proof. unfold famQ1. rw length_firstn fc_len. lia. Qed.

Lemma famc_hQ2l : #|famQ2| = nq.
Proof. unfold famQ2. rw length_skipn fc_len. lia. Qed.

Lemma famc_hlvl w j idecl : nth_error mdecl.(ind_bodies) j = Some idecl -> lvl w idecl.(ind_sort) = lvl w s0.
Proof. intros hj. exact (proj1 (lvl_eqb_spec _ _ (fc_bodies j idecl hj).2) w). Qed.

Lemma famc_hinv w w' : vagree w w' -> lvl w s0 = lvl w' s0.
Proof. intros h. unfold lvl. now rw (to_csort_agree w w' s0 h). Qed.

Lemma famc_hwa w : lvl (subst_instance_valuation (abstract_ind_instance mdecl) w) s0 = lvl w s0.
Proof. unfold lvl. rw -subst_instance_sort_val' fc_sinst. reflexivity. Qed.

Section Hok.
(** Run 263: the term check [fs] is sound on a guard set [H] closed under
    agreement and instances. *)
Context (CF : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet)
  (CA : valuation -> nat -> term -> ZFSet) (CB : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet)
  (Cg : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet).
Context (H : valuation -> Prop) (hH : gclosed H) (hfs0 : fs_sound gb (fun w => lvl w s0) H fs)
  (hlb : forall w s, H w -> lb s -> lvl w s <= lvl w s0).

(** Run 266: the container-field kind meets the interface of [GenF]. *)
Context (hK : fkind_ok gb kn mdecl (dec famm) H (fun w => lvl w s0) cfb CF CA CB Cg).
Let hfsK := fun w j idecl k cdecl i d γ hw hj hk hi (hp : fview kn mdecl (nq + i) d.(decl_type) = None)
  (hr : rviewF kn mdecl p1 (nq + i) d.(decl_type) = None)
  (hpv : pviewR kn mdecl p1 rq (nq + i) d.(decl_type) = None) (hqv : qviewR kn mdecl p1 nq rq (nq + i) d.(decl_type) = None)
  (hc : cfb (nq + i) d.(decl_type) = false) =>
  fields_smallgb_sound gb (fun w => lvl w s0) H fs (skipKR rq) nq mdecl hfs0 fc_fs w j idecl k cdecl i d γ hw hj hk hi
    (ltac:(unfold skipKR, skipF; rw hp hr hpv hqv; exact hc)).
Lemma famc_hPs w j idecl k cdecl i d A : H w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error (ctel cdecl) i = Some d ->
  In A (pdomR kn mdecl p1 nq rq (nq + i) d.(decl_type)) ->
  forall ρ, (forall i, ρ i ∈ 𝕍 (lvl w s0)) -> interp gb w ρ A ∈ 𝕍 (lvl w s0).
Proof.
  intros hw hj hk hi hpv ρ hρ. have hD : pdomsbR rq = true := fc_pd. unfold pdomsbR in hD.
  apply forallb_Forall in hD. eapply Forall_forall in hD; [|exact (nth_error_In _ _ hj)].
  apply forallb_Forall in hD. eapply Forall_forall in hD; [|exact (nth_error_In _ _ hk)].
  have h := allj_nth _ _ _ _ _ hD hi. cbn in h. eapply forallb_forall in h; [|exact hpv].
  exact (hfs0 w ρ A hw h hρ).
Qed.
(** The fibre predicate of [GenF] at the flag [rq]. *)
Lemma famc_Qf_refl q : QfF rq q q.
Proof. unfold QfF. destruct rq; [exact (eqS_refl _)|exact ttS]. Qed.
Lemma famc_Qf0 (e : rq = false) q0 q : QfF rq q0 q.
Proof. unfold QfF. rw e. exact ttS. Qed.
Let hCs := fun w Z γ k t hw hZ (_ : forall i, γ i ∈ 𝕍 (lvl w s0)) hb => ko_small hK w Z γ k t hw hZ hb.
Let hCacc := fun w hw γ k t hb => ko_acc hK w hw γ k t hb.

Lemma famqb_sound : qs_sound gb (fun w => lvl w s0) H famqb.
Proof.
  intros w γ t x hw ht hγ hx. unfold famqb in ht. destruct (fs t) eqn:hf.
  - exact (fs_qs_sound _ _ _ _ hfs0 w γ t x hw hf hγ hx).
  - exact (pi_sub_sub gb w fs s0 (fun γ t => hfs0 w γ t hw) lb (fun s => hlb w s hw) t 0 γ γ x ht hγ (fun m => eqS_refl _) hγ hx).
Qed.

Lemma famc_padF_small w q : H w -> tsat gb w famQ1 junk q -> forall i, pushl (padF p1 q) junk i ∈ 𝕍 (lvl w s0).
Proof.
  intros hw ht. apply pushl_small; [intros; apply empty_in_univ|]. unfold padF.
  apply nth_app_small; [|intros i; rw nth_repeat_empty; apply empty_in_univ].
  intros i. rw -famc_hQ1l. exact (tsat_sorts_firstng gb w s0 fc_np0 H famqb famqb_sound hw famQ1 fc_qs1 _ _ (fun _ => empty_in_univ _) ht i).
Qed.

Lemma famc_hPokF w q Pv : H w -> PokF gb p1 famQ1 famdP w q Pv -> AC.TSp (lvl w s0) (Fof (dec famm) Pv).
Proof.
  intros hw [h1 h2] c. unfold Fof.
  have hγ := famc_padF_small w q hw h1.
  exact (pi_tel_small gb w fs s0 (fun γ t => hfs0 w γ t hw) lb (fun s => hlb w s hw) _ 0 _ _ Pv (dec famm c) fc_pi hγ (fun m => eqS_refl _) hγ h2
    (length_dec famm c)).
Qed.

Lemma famc_hG1 w F idx : H w /\ lvl w s0 <= lvl w famsL -> AC.TSp (lvl w s0) F -> famGidx w idx ->
  leS p1 #|idx| ∧ PokF gb p1 famQ1 famdP w (firstn p1 idx) (lamN (famDs w idx) (fun l => F (enc l))).
Proof.
  intros [hw hab] hF [hl ht]. split; [exact hl|]. split; [exact ht|].
  have hγ := famc_padF_small w _ hw ht.
  exact (pi_tel_lam gb w fs s0 (fun γ t => hfs0 w γ t hw) lb _ 0 _ _ _ fc_pi hab hγ (fun m => eqS_refl _) (fun l => hF _)).
Qed.

Lemma famc_hG2 w F idx : AC.TSp (lvl w s0) F -> leS p1 #|idx| ->
  PokF gb p1 famQ1 famdP w (firstn p1 idx) (lamN (famDs w idx) (fun l => F (enc l))) -> famGidx w idx.
Proof. intros _ hl [ht _]. exact (mkAndS hl ht). Qed.

Lemma famc_hDs w idx : #|famDs w idx| = famm.
Proof. unfold famDs, famm. rw length_map. reflexivity. Qed.

Lemma famc_hpc vs : #|vs| = famm -> dec famm (enc vs) ≡ vs.
Proof. intros h. exact (@eq_sind nat #|vs| (fun n => dec n (enc vs) ≡ vs) (dec_enc vs) famm h). Qed.

Lemma famc_hqs w q1 q2 : H w -> #|q1| = p1 -> #|q2| = nq -> GqF gb famQ1 famQ2 w q1 q2 ->
  forall i, γF q1 q2 i ∈ 𝕍 (lvl w s0).
Proof.
  intros hw h1 h2. apply (qsorts_hqsFg gb famQ1 famQ2 s0 fc_np0 H famqb famqb_sound fc_qs1 fc_qs2 w q1 q2 hw).
  - rw famc_hQ1l. exact h1.
  - rw famc_hQ2l. exact h2.
Qed.

Context (hg : genv_ok gb).

(** The container of a family block, from [famc_okb] and [genv_ok] alone:
    total data, proofs under [H] and the leaf bound (run 263). *)
Definition fam_ccompG (e : rq = false) (g : genv) ind j0 u v
  (heq : H (subst_instance_valuation u v) /\ lvl (subst_instance_valuation u v) s0 <= lvl (subst_instance_valuation u v) famsL ->
     forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp gb kn mdecl (subst_instance_valuation u v)) j0 args) :
  ccompG (H (subst_instance_valuation u v) /\ lvl (subst_instance_valuation u v) s0 <= lvl (subst_instance_valuation u v) famsL)
    (lvl (subst_instance_valuation u v) s0) (g.(g_ind) ind u v)
    (mkfamN p1 (famDs (subst_instance_valuation u v)) enc) :=
  ccompG_fam_gen gb kn mdecl p1 nq famm enc cfb CF CA CB Cg famQ1 famQ2 rq [] (dec famm) famc_hpc famdP fc_np famc_hpt fc_body fc_Pkn
    fc_Q1 famc_hQ1l fc_Q2 famc_hQ2l (fun j idecl hj => (fc_bodies j idecl hj).1) (ko_ag hK) hg fc_Pu (ko_v hK) (ko_wa hK)
    H (gclosedA_of mdecl H hH) (fun w => lvl w s0) famc_hlvl hfsK famc_hPs hCs
    famc_hqs
    (cont_hnpars _ _ fc_pos) (cont_hpar _ _ _ fc_pos) (cont_hmono _ _ _ fc_pos) (cont_hΨ _ _ _ fc_pos)
    famc_hinv famc_hwa (length_dec famm) famc_hPokF (ko_A hK) hCacc (fun _ _ _ h => match h with end) famDs famc_hDs famGidx (fun w => H w /\ lvl w s0 <= lvl w famsL) (fun w h => proj1 h) famc_hG1 famc_hG2 g ind j0 u v (fun _ _ => famc_Qf0 e _ _) heq.

Definition fam_ccomp (e : rq = false) (g : genv) ind j0 u v
  (heq : forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp gb kn mdecl (subst_instance_valuation u v)) j0 args)
  (hw : H (subst_instance_valuation u v) /\ lvl (subst_instance_valuation u v) s0 <= lvl (subst_instance_valuation u v) famsL) :
  ccomp (lvl (subst_instance_valuation u v) s0) (g.(g_ind) ind u v)
    (mkfamN p1 (famDs (subst_instance_valuation u v)) enc) :=
  ccomp_at (fam_ccompG e g ind j0 u v (fun _ => heq)) hw.

(** Smallness of the block's fibres at any family argument. *)
Lemma fam_small (e : rq = false) w Pv j idx : H w ->
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (insF p1 Pv idx) ∈ 𝕍 (lvl w s0).
Proof.
  intros hw. exact (fib_lfp_small_famF gb kn mdecl p1 nq famm enc cfb CF CA CB Cg famQ1 famQ2 rq [] (dec famm) famc_hpc famdP fc_np famc_hpt fc_body
    fc_Pkn fc_Q1 famc_hQ1l fc_Q2 famc_hQ2l (fun j idecl hj => (fc_bodies j idecl hj).1) (ko_ag hK) hg fc_Pu (ko_v hK) (ko_wa hK)
    H (gclosedA_of mdecl H hH) (fun w => lvl w s0) famc_hlvl hfsK famc_hPs hCs
    famc_hqs
    (cont_hnpars _ _ fc_pos) (cont_hpar _ _ _ fc_pos) (cont_hmono _ _ _ fc_pos) (cont_hΨ _ _ _ fc_pos)
    famc_hinv famc_hwa famc_hPokF (ko_A hK) hCacc (fun _ _ _ h => match h with end) w Pv j idx hw (famc_Qf0 e _ _)).
Qed.


(** *** Smallness at any prefix (run 326, stage C P3)

    [co_small] is quantified over every [idx]; for a container that is not
    uniform in its first [p1] parameters, the fibre is a priori small only
    when the prefix [firstn p1 idx] is.  Every element of the fibre carries
    the parameter typing ([block_lfp_unfold_any]), hence a small prefix
    ([famqb_sound]); the fibre is thus its own restriction to a small
    prefix ([comp_guard_small]), and its smallness reduces to the fibered
    one at [q0 := firstn p1 idx] ([fib_lfp_small_famF] with [rq := true]). *)
Lemma famc_guard_small n A (P : SProp) : (forall x, x ∈ A -> P) -> (P -> A ∈ 𝕍 n) -> A ∈ 𝕍 n.
Proof.
  intros h1 h2. refine (transpS (fun B => B ∈ 𝕍 n) _ (comp_guard_small n A P h2)).
  apply ZFext.
  - intros x hx. apply ZFincomp in hx. exact (fstS hx).
  - intros x hx. apply ZFincomp. split; [exact hx|exact (h1 x hx)].
Qed.

Lemma famc_tsat_app_l g v T1 T2 γ bs : tsat g v (T1 ++ T2) γ bs -> tsat g v T1 γ bs.
Proof.
  induction T1 as [|d T1 IH] in γ, bs |- *; cbn; [intros _; exact ttS|].
  destruct (decl_body d); [apply IH|]. intros [h1 h2]. split; [exact h1|exact (IH _ _ h2)].
Qed.

Lemma famc_fib_prefix_small w j args x : H w ->
  x ∈ fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j args ->
  leS mdecl.(ind_npars) #|args| ∧ (forall i, nth i (firstn p1 args) ∅ ∈ 𝕍 (lvl w s0)).
Proof.
  intros hw hx. unfold fib in hx. apply ZFincomp in hx. destruct hx as [_ h].
  have h' := block_lfp_unfold_any gb kn mdecl hg (cont_hnpars _ _ fc_pos) (cont_hpar _ _ _ fc_pos) w j args x h.
  unfold blockΨ in h'. destruct (nth_error (ind_bodies mdecl) j); [|destruct h'].
  destruct h' as [hl [ht _]]. destruct (ind_npars mdecl <=? #|args|) eqn:e; [|destruct hl].
  split; [apply le_leS; apply Nat.leb_le; exact e|].
  assert (ht' : tsat gb w (ptel mdecl) junk (firstn (ind_npars mdecl) args)).
  { refine (tsat_agree _ _ _ _ _ _ _ _ _ (fun _ => eqS_refl _) ht).
    apply (tagree_noocc (gV gb kn mdecl (block_lfp gb kn mdecl)) gb w kn _ (fun _ _ _ => eqS_refl _) (gV_gb_agree gb kn mdecl _)).
    have hp := cont_hp _ _ fc_pos. unfold ptel. apply Forall_rev. apply forallb_Forall in hp. eapply Forall_impl; [exact hp|].
    intros d hd. move/andP: hd => [h1 h2]. split; assumption. }
  rw famc_hpt in ht'. have h1 := famc_tsat_app_l _ _ _ _ _ _ ht'.
  intros i. have hs := tsat_sorts_firstng gb w s0 fc_np0 H famqb famqb_sound hw famQ1 fc_qs1 _ _ (fun _ => empty_in_univ _) h1 i.
  rw famc_hQ1l firstn_firstn in hs. rw fc_np in hs.
  replace (Init.Nat.min p1 (p1 + S nq)) with p1 in hs by lia. exact hs.
Qed.

(** The guard of the fibered instance at a prefix [q0]: [H] and the
    smallness of [q0], closed as [GenF] requires ([gclosedA]). *)
Lemma famc_gclosedA_q0 q0 : gclosedA mdecl (fun w => H w /\ Box (forall x, In x q0 -> x ∈ 𝕍 (lvl w s0))).
Proof.
  have hA := gclosedA_of mdecl H hH. split.
  - intros w w' e [h1 [h2]]. split; [exact (proj1 hA w w' e h1)|constructor].
    intros x hx. rw -(famc_hinv w w' e). exact (h2 x hx).
  - intros w [h1 [h2]]. split; [exact (proj2 hA w h1)|constructor].
    intros x hx. rw famc_hwa. exact (h2 x hx).
Qed.

Lemma famc_small_prefix w Pv j idx : H w ->
  ((forall i, nth i (firstn p1 idx) ∅ ∈ 𝕍 (lvl w s0)) ->
     fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (insF p1 Pv idx) ∈ 𝕍 (lvl w s0)) ->
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (insF p1 Pv idx) ∈ 𝕍 (lvl w s0).
Proof.
  intros hw hq. apply (famc_guard_small _ _ (forall i, nth i (firstn p1 idx) ∅ ∈ 𝕍 (lvl w s0))); [|exact hq].
  intros x hx. destruct (famc_fib_prefix_small w j _ x hw hx) as [hl hs].
  have hl' := leS_le _ _ hl. rw length_ins fc_np in hl'.
  rw (firstn_insF p1 Pv idx ltac:(lia)) in hs. exact hs.
Qed.

(** Run 327 (stage C, S1): the fibered container and the fibre smallness at a
    parameter prefix [q0], for the section's flag [rq]. The guard is [H]
    strengthened by the smallness of [q0] ([famc_gclosedA_q0]). *)
Definition famHq (q0 : list ZFSet) (w : valuation) : Prop := H w /\ Box (forall x, In x q0 -> x ∈ 𝕍 (lvl w s0)).

Lemma famc_box_nth w (q0 : list ZFSet) : (forall i, Box (nth i q0 ∅ ∈ 𝕍 (lvl w s0))) ->
  Box (forall x, In x q0 -> x ∈ 𝕍 (lvl w s0)).
Proof.
  intros h. constructor. intros x hx. destruct (In_nth _ _ ∅ hx) as [i [_ e]]. subst x.
  destruct (h i) as [hi]. exact hi.
Qed.

Lemma famc_nth_in w (q0 : list ZFSet) : (forall i, nth i q0 ∅ ∈ 𝕍 (lvl w s0)) ->
  forall x, In x q0 -> x ∈ 𝕍 (lvl w s0).
Proof.
  intros h x hx. destruct (In_nth _ _ ∅ hx) as [i [_ e]]. subst x. exact (h i).
Qed.

Definition fam_ccompGq (q0 : list ZFSet) (hq0l : #|q0| = p1) (g : genv) ind j0 u v
  (heq : famHq q0 (subst_instance_valuation u v) /\ lvl (subst_instance_valuation u v) s0 <= lvl (subst_instance_valuation u v) famsL ->
     forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp gb kn mdecl (subst_instance_valuation u v)) j0 args) :
  ccompG (famHq q0 (subst_instance_valuation u v) /\ lvl (subst_instance_valuation u v) s0 <= lvl (subst_instance_valuation u v) famsL)
    (lvl (subst_instance_valuation u v) s0) (g.(g_ind) ind u v)
    (fun F idx => mkfamN p1 (famDs (subst_instance_valuation u v)) enc F (q0 ++ idx)) :=
  ccompG_fam_genq gb kn mdecl p1 nq famm enc cfb CF CA CB Cg famQ1 famQ2 rq q0 (dec famm) famc_hpc famdP fc_np famc_hpt fc_body fc_Pkn
    fc_Q1 famc_hQ1l fc_Q2 famc_hQ2l (fun j idecl hj => (fc_bodies j idecl hj).1) (ko_ag hK) hg fc_Pu (ko_v hK) (ko_wa hK)
    (famHq q0) (famc_gclosedA_q0 q0) (fun w => lvl w s0) famc_hlvl
    (fun w j idecl k cdecl i d γ hw => hfsK w j idecl k cdecl i d γ (proj1 hw))
    (fun w j idecl k cdecl i d A hw => famc_hPs w j idecl k cdecl i d A (proj1 hw))
    (fun w Z γ k t hw => hCs w Z γ k t (proj1 hw))
    (fun w q1 q2 hw => famc_hqs w q1 q2 (proj1 hw))
    (cont_hnpars _ _ fc_pos) (cont_hpar _ _ _ fc_pos) (cont_hmono _ _ _ fc_pos) (cont_hΨ _ _ _ fc_pos)
    famc_hinv famc_hwa (length_dec famm) (fun w q Pv hw => famc_hPokF w q Pv (proj1 hw))
    (fun w k t hw => ko_A hK w k t (proj1 hw)) (fun w hw => hCacc w (proj1 hw))
    (fun w hw => match proj2 hw with box h => h end)
    famDs famc_hDs famGidx (fun w => famHq q0 w /\ lvl w s0 <= lvl w famsL) (fun w h => proj1 h)
    (fun w F idx h => famc_hG1 w F idx (conj (proj1 (proj1 h)) (proj2 h))) famc_hG2 g ind j0 u v hq0l heq.

Lemma fam_smallq w Pv j idx : H w ->
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (insF p1 Pv idx) ∈ 𝕍 (lvl w s0).
Proof.
  intros hw. apply (famc_small_prefix w Pv j idx hw). intros hq.
  exact (fib_lfp_small_famF gb kn mdecl p1 nq famm enc cfb CF CA CB Cg famQ1 famQ2 rq (firstn p1 idx) (dec famm) famc_hpc famdP fc_np famc_hpt fc_body
    fc_Pkn fc_Q1 famc_hQ1l fc_Q2 famc_hQ2l (fun j idecl hj => (fc_bodies j idecl hj).1) (ko_ag hK) hg fc_Pu (ko_v hK) (ko_wa hK)
    (famHq (firstn p1 idx)) (famc_gclosedA_q0 _) (fun w => lvl w s0) famc_hlvl
    (fun w j idecl k cdecl i d γ hw => hfsK w j idecl k cdecl i d γ (proj1 hw))
    (fun w j idecl k cdecl i d A hw => famc_hPs w j idecl k cdecl i d A (proj1 hw))
    (fun w Z γ k t hw => hCs w Z γ k t (proj1 hw))
    (fun w q1 q2 hw => famc_hqs w q1 q2 (proj1 hw))
    (cont_hnpars _ _ fc_pos) (cont_hpar _ _ _ fc_pos) (cont_hmono _ _ _ fc_pos) (cont_hΨ _ _ _ fc_pos)
    famc_hinv famc_hwa (fun w q Pv hw => famc_hPokF w q Pv (proj1 hw))
    (fun w k t hw => ko_A hK w k t (proj1 hw)) (fun w hw => hCacc w (proj1 hw))
    (fun w hw => match proj2 hw with box h => h end)
    w Pv j idx (conj hw (box (famc_nth_in w _ hq))) (famc_Qf_refl _)).
Qed.
(** *** A block without recursive occurrence (run 258, T1)

    When no constructor argument mentions the block ([block_noocc]), the
    block operator does not depend on its family argument: its fixed point
    is its value at the empty family, and the variant interpretation of
    [ind_of] is the container's fibre. *)

Definition vfam0 : vfam := fun _ _ _ _ => FalseS.

Lemma ind_sem_v_agree g1 g2 w1 w2 idecl args : ind_agree g1 w1 g2 w2 mdecl idecl ->
  ind_sem_v g1 mdecl idecl w1 args ≡ ind_sem_v g2 mdecl idecl w2 args.
Proof.
  intros ha. unfold ind_sem_v.
  pose proof (ind_carrier_agree _ _ _ _ mdecl idecl (firstn mdecl.(ind_npars) args) ha) as hc.
  apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [h1 h2]; split.
  - exact (transpS (fun X => x ∈ X) hc h1).
  - exact (is_ctor_val_agree _ _ _ _ _ _ _ _ _ ha h2).
  - exact (transpS (fun X => x ∈ X) (sym hc) h1).
  - exact (is_ctor_val_agree _ _ _ _ _ _ _ _ _ (ind_agree_sym _ _ _ _ _ _ ha) h2).
Qed.

Section Noocc.
Context (hno : block_noocc kn mdecl = true).

Lemma noocc_ind_agree g1 g2 w j idecl :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  nth_error mdecl.(ind_bodies) j = Some idecl -> ind_agree g1 w g2 w mdecl idecl.
Proof.
  intros hc hga hj. have hp := cont_hp kn mdecl fc_pos. split.
  - apply (tagree_noocc g1 g2 w kn _ hc hga).
    unfold ptel. apply Forall_rev. apply forallb_Forall in hp. eapply Forall_impl; [exact hp|].
    intros d hd. move/andP: hd => [h1 h2]. split; assumption.
  - intros k cdecl hk. have hv := block_noocc_ctors _ _ _ _ hno hj.
    destruct (proj1 (Forall_forall _ _) hv cdecl (nth_error_In _ _ hk)) as [ha hi].
    split.
    + apply (tagree_noocc _ _ _ kn _ hc hga). unfold ctel. now apply Forall_rev.
    + intros γ. exact (map_interp_noocc _ _ _ _ _ _ hc hga hi).
Qed.

Lemma noocc_psi R R' w j args x :
  blockΨ gb kn mdecl R w j args x -> blockΨ gb kn mdecl R' w j args x.
Proof.
  unfold blockΨ. destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|exact (fun h => h)].
  have ha := noocc_ind_agree (gV gb kn mdecl R) (gV gb kn mdecl R') w j idecl (fun _ _ _ => eqS_refl _)
    (gV_agree gb kn mdecl R R') hj.
  intros [h1 [h2 [h3 h4]]]. split; [exact h1|]. split.
  - exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) h2).
  - split; [|exact h4]. exact (transpS (fun X => x ∈ X) (ind_sem_v_agree _ _ _ _ idecl args ha) h3).
Qed.

Lemma noocc_small w j args x : H w -> blockΨ gb kn mdecl vfam0 w j args x -> x ∈ 𝕍 (lvl w s0).
Proof.
  intros hw h.
  destruct (ΘF_shape gb kn mdecl p1 nq enc famQ1 famQ2 [] famdP fc_np famc_hpt fc_body fc_Pkn fc_Q1 famc_hQ1l
    famc_hQ2l vfam0 w j args x h) as [hl hP].
  have hl' := leS_le _ _ hl.
  have e := ins_rm p1 args hl'.
  have hf : firstn p1 (rmF p1 args) = firstn p1 args.
  { rw -(firstn_insF p1 (nth p1 args ∅) (rmF p1 args)); [|now rw e].
    unfold rmF. rw length_app length_firstn. lia. }
  rw -e in h. rw -hf in hP.
  have hx := ΘF_out gb kn mdecl p1 nq famm enc cfb CF famQ1 famQ2 rq (firstn p1 (rmF p1 args)) (dec famm) famc_hpc famdP fc_np famc_hpt fc_body
    fc_Q1 famc_hQ1l fc_Q2 famc_hQ2l (fun j idecl hj => (fc_bodies j idecl hj).1) (ko_ag hK) vfam0 w j (nth p1 args ∅)
    (rmF p1 args) x (fun _ => ∅) ltac:(apply le_leS; unfold rmF; rw length_app length_firstn; lia) hP (famc_Qf_refl _)
    (fun _ _ _ _ y hy => ltac:(apply ZFincomp in hy; destruct hy as [_ []])) h.
  refine (ZFuniv_trans _ _ _ hx _).
  exact (jΘ_maps _ _ (ΦF_maps gb kn mdecl p1 nq enc cfb CF famQ1 famQ2 rq (firstn p1 (rmF p1 args)) famdP fc_np famc_hQ1l famc_hQ2l
    H (fun w => lvl w s0) hfsK famc_hPs hCs
    famc_hqs w hw)
    _ _ (famc_hPokF w _ _ hw hP) (fun _ => empty_in_univ _) _).
Qed.

Lemma noocc_lfp_out w j args x : block_lfp gb kn mdecl w j args x -> blockΨ gb kn mdecl vfam0 w j args x.
Proof.
  apply (block_lfp_least_mono gb kn mdecl (cont_hmono _ _ _ fc_pos) (cont_hΨ _ _ _ fc_pos) (blockΨ gb kn mdecl vfam0)).
  - exact (blockΨ_inv gb kn mdecl hg vfam0 (fun _ _ _ _ _ _ h => h)).
  - intros w' j' args' x' h'. exact (noocc_psi _ _ w' j' args' x' h').
Qed.

Lemma noocc_lfp_in w j args x : blockΨ gb kn mdecl vfam0 w j args x -> block_lfp gb kn mdecl w j args x.
Proof.
  intros h. apply (block_lfp_closed gb kn mdecl (cont_hnpars _ _ fc_pos) (cont_hpar _ _ _ fc_pos)
    (cont_hmono _ _ _ fc_pos)). exact (noocc_psi _ _ w j args x h).
Qed.

(** The variant interpretation of [ind_of] at a block without recursive
    occurrence, in an environment that agrees with [gb] away from the
    block, is the fibre of the fixed point. *)
Lemma noocc_heq g (hc : forall c u v, g.(g_const) c u v ≡ gb.(g_const) c u v)
  (hga : genv_agree (fun c => negb (kn == c)) g gb) w j args (hw : H w) :
  match nth_error mdecl.(ind_bodies) j with
  | Some idecl => { x ϵ ind_sem_v g mdecl idecl w args ∣ pars_fit g mdecl w args ∧ projs_ok idecl x }
  | None => ∅
  end ≡ fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j args.
Proof.
  apply ZFext; intros x hx.
  - destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|destruct (ZFinempty _ hx)].
    apply ZFincomp in hx. destruct hx as [h1 [[h2 h3] h4]].
    have ha := noocc_ind_agree g (gV gb kn mdecl vfam0) w j idecl hc
      (genv_agree_trans _ _ _ _ hga (gb_gV_agree gb kn mdecl vfam0)) hj.
    assert (hΨ0 : blockΨ gb kn mdecl vfam0 w j args x).
    { unfold blockΨ. rw hj. split; [exact h2|]. split.
      - exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) h3).
      - split; [|exact h4]. exact (transpS (fun X => x ∈ X) (ind_sem_v_agree _ _ _ _ idecl args ha) h1). }
    apply ZFincomp. split; [|exact (noocc_lfp_in w j args x hΨ0)].
    exact (ΘF_bnd kn mdecl p1 nq famm cfb rq (fun j idecl hj => (fc_bodies j idecl hj).1) (fun w => lvl w s0) famc_hlvl
      w j idecl hj x (noocc_small w j args x hw hΨ0)).
  - apply ZFincomp in hx. destruct hx as [_ hl].
    have h := noocc_lfp_out w j args x hl. unfold blockΨ in h.
    destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|destruct h].
    destruct h as [h2 [h3 [h1 h4]]].
    have ha := noocc_ind_agree (gV gb kn mdecl vfam0) g w j idecl (fun c u v => sym (hc c u v))
      (genv_agree_sym _ _ _ (genv_agree_trans _ _ _ _ hga (gb_gV_agree gb kn mdecl vfam0))) hj.
    apply ZFincomp. split.
    + exact (transpS (fun X => x ∈ X) (ind_sem_v_agree _ _ _ _ idecl args ha) h1).
    + split; [|exact h4]. split; [exact h2|].
      exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) h3).
Qed.

End Noocc.

End Hok.
End FamAuto.

(** The family check with the inductive oracle [ok] (runs 256-262). *)
Definition famc_okb kn mdecl p1 nq (ok : inductive -> Instance.t -> nat -> bool) s0 : bool :=
  famc_okgb kn mdecl p1 nq (fsmallb ok) s0 (fun s => lvl_leb s s0) (fun _ _ => false).

(** ** The single-parameter container of a block from booleans *)

(** A sort of the level of [s0] (run 256). *)
Definition sortb (s0 : sort) (t : term) : bool := match t with tSort s => lvl_eqb s s0 | _ => false end.

Lemma sortb_inv s0 t : sortb s0 t -> exists s, t = tSort s /\ lvl_eqb s s0.
Proof. destruct t; cbn; try discriminate. intros h. eexists. split; [reflexivity|exact h]. Qed.

Section GenAuto.
Context (gb : genv) (kn : kername) (mdecl : mutual_inductive_body) (pk : nat)
  (ok : inductive -> Instance.t -> nat -> bool) (s0 : sort).

Definition gendP : context_decl := hd (vass {| binder_name := nAnon; binder_relevance := Relevant |} s0 (tSort s0)) (ptel mdecl).
Definition genQ : list context_decl := tl (ptel mdecl).

(** The boolean of a container block whose first parameter is a sort. *)
Definition genc_okb : bool :=
  let ai := abstract_ind_instance mdecl in
  (mdecl.(ind_npars) =? S pk) && (#|ptel mdecl| =? S pk) &&
  match gendP.(decl_body) with None => true | Some _ => false end &&
  sortb s0 gendP.(decl_type) && free_tel kn mdecl 0 genQ &&
  forallb (fun idecl => body_ok kn mdecl pk idecl && lvl_eqb idecl.(ind_sort) s0) mdecl.(ind_bodies) &&
  (subst_instance_sort ai s0 == s0) &&
  negb (Sort.is_propositional s0) && cont_posb kn mdecl &&
  fields_smallb ok (skipG kn mdecl) pk mdecl && qsortsb s0 genQ.

Context (hb : genc_okb).

Lemma genc_parts :
  (mdecl.(ind_npars) = S pk) * (#|ptel mdecl| = S pk) * (gendP.(decl_body) = None) *
  sortb s0 gendP.(decl_type) * free_tel kn mdecl 0 genQ *
  (forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> body_ok kn mdecl pk idecl * lvl_eqb idecl.(ind_sort) s0) *
  (subst_instance_sort (abstract_ind_instance mdecl) s0 = s0) *
  (Sort.is_propositional s0 = false) * cont_posb kn mdecl *
  fields_smallb ok (skipG kn mdecl) pk mdecl * qsortsb s0 genQ.
Proof.
  have h := hb. unfold genc_okb in h. cbn zeta in h.
  repeat match type of h with
  | is_true (_ && _) => let a := fresh "hb" in apply andb_prop in h as [h a]
  | (_ && _) = true => let a := fresh "hb" in apply andb_prop in h as [h a] end.
  repeat split; try assumption.
  all: try (apply (proj1 (Nat.eqb_eq _ _)); assumption).
  all: try (apply eqb_eq; assumption).
  all: try (destruct (Sort.is_propositional s0); [discriminate|reflexivity]).
  all: try (destruct (decl_body gendP); [discriminate|reflexivity]).
  all: match goal with hj : nth_error _ _ = Some _, hf : forallb _ _ = true |- _ =>
      have e := nth_error_In _ _ hj; eapply forallb_forall in hf; [|exact e] end.
  all: match goal with hf : (_ && lvl_eqb _ _) = true |- _ => first [exact (bool_l hf)|exact (bool_r hf)] end.
Qed.

Let gc_np := genc_parts.1.1.1.1.1.1.1.1.1.1.
Let gc_len := genc_parts.1.1.1.1.1.1.1.1.1.2.
Let gc_body := genc_parts.1.1.1.1.1.1.1.1.2.
Let gc_ty := genc_parts.1.1.1.1.1.1.1.2.
Let gc_Q := genc_parts.1.1.1.1.1.1.2.
Let gc_bodies := genc_parts.1.1.1.1.1.2.
Let gc_sinst := genc_parts.1.1.1.1.2.
Let gc_np0 := genc_parts.1.1.1.2.
Let gc_pos := genc_parts.1.1.2.
Let gc_fs := genc_parts.1.2.
Let gc_qs := genc_parts.2.

Lemma genc_hpt : ptel mdecl = gendP :: genQ.
Proof.
  unfold gendP, genQ. have h : #|ptel mdecl| = S pk := gc_len. revert h.
  case: (ptel mdecl) => [|d l] h; [discriminate|reflexivity].
Qed.

Lemma genc_hQl : #|genQ| = pk.
Proof. unfold genQ. rw length_tl gc_len. lia. Qed.

Lemma genc_hPkn : no_ind_occ kn gendP.(decl_type).
Proof. destruct (sortb_inv _ _ gc_ty) as [s [e _]]. now rw e. Qed.

Lemma genc_hPin w P : P ∈ 𝕍 (lvl w s0) -> P ∈ interp gb w junk gendP.(decl_type).
Proof.
  destruct (sortb_inv _ _ gc_ty) as [s [e hs]]. rw e. cbn. rw (lvl_eqb_interp _ _ w hs).
  exact (sort_univ_in w s0 P gc_np0).
Qed.

Lemma genc_hPout w P : P ∈ interp gb w junk gendP.(decl_type) -> P ∈ 𝕍 (lvl w s0).
Proof.
  destruct (sortb_inv _ _ gc_ty) as [s [e hs]]. rw e. cbn. rw (lvl_eqb_interp _ _ w hs).
  exact (in_type_univ w s0 P gc_np0).
Qed.

Lemma genc_hlvl w j idecl : nth_error mdecl.(ind_bodies) j = Some idecl -> lvl w idecl.(ind_sort) = lvl w s0.
Proof. intros hj. exact (proj1 (lvl_eqb_spec _ _ (gc_bodies j idecl hj).2) w). Qed.

Lemma genc_hwa w : lvl (subst_instance_valuation (abstract_ind_instance mdecl) w) s0 = lvl w s0.
Proof. unfold lvl. rw -subst_instance_sort_val' gc_sinst. reflexivity. Qed.

Lemma genc_hqs w qs : #|qs| = pk -> Gq gb genQ w qs -> forall m, γq qs m ∈ 𝕍 (lvl w s0).
Proof.
  intros h. apply (qsorts_hqsG gb genQ s0 (fun w => lvl w s0) (fun _ => eq_refl) gc_np0 gc_qs).
  rw genc_hQl. exact h.
Qed.

Context (hok : forall w ind u args, ok ind u #|args| -> (forall i, nth i args ∅ ∈ 𝕍 (lvl w s0)) ->
  gb.(g_ind) ind u w args ∈ 𝕍 (lvl w s0)) (hg : genv_ok gb).

(** The container of a single-parameter block, from [genc_okb] and [genv_ok] alone. *)
Theorem gen_container_inv (g : genv) ind j0 u v
  (heq : forall args, g.(g_ind) ind u v args ≡
     fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp gb kn mdecl (subst_instance_valuation u v)) j0 args) :
  container_inv (lvl (subst_instance_valuation u v) s0) g ind u v.
Proof.
  exact (container_inv_gen gb kn mdecl pk genQ hg (fun w => lvl w s0) gendP gc_np genc_hpt gc_body genc_hPkn gc_Q
    genc_hQl (fun j idecl hj => (gc_bodies j idecl hj).1) genc_hPin genc_hPout genc_hlvl
    (fields_hfsG gb (fun w => lvl w s0) ok kn mdecl pk hok gc_fs) genc_hqs
    (cont_hnpars _ _ gc_pos) (cont_hpar _ _ _ gc_pos) (cont_hmono _ _ _ gc_pos) (cont_hΨ _ _ _ gc_pos)
    (fun w w' h => famc_hinv s0 w w' h) genc_hwa g ind j0 u v heq).
Qed.

Lemma gen_small w j P idx : P ∈ 𝕍 (lvl w s0) ->
  fib (bbnd mdecl w) (block_lfp gb kn mdecl w) j (P :: idx) ∈ 𝕍 (lvl w s0).
Proof.
  exact (fib_lfp_small_gen gb kn mdecl pk genQ hg (fun w => lvl w s0) gendP gc_np genc_hpt gc_body genc_hPkn gc_Q
    genc_hQl (fun j idecl hj => (gc_bodies j idecl hj).1) genc_hPin genc_hPout genc_hlvl
    (fields_hfsG gb (fun w => lvl w s0) ok kn mdecl pk hok gc_fs) genc_hqs
    (cont_hnpars _ _ gc_pos) (cont_hpar _ _ _ gc_pos) (cont_hmono _ _ _ gc_pos) (cont_hΨ _ _ _ gc_pos)
    (fun w w' h => famc_hinv s0 w w' h) genc_hwa w j P idx).
Qed.

End GenAuto.

(** ** The block's own [g_ind] in the environment extended by it *)

Lemma block_heq (g : genv) kn mdecl ind u v : ind.(inductive_mind) = kn -> block_noocc kn mdecl = false ->
  forall args, ind_of g kn mdecl ind u v args ≡
    fib (bbnd mdecl (subst_instance_valuation u v)) (block_lfp (block_base g kn mdecl) kn mdecl (subst_instance_valuation u v))
      ind.(inductive_ind) args.
Proof.
  intros hk hn args. unfold ind_of. rw hk eqb_refl hn. exact (eqS_refl _).
Qed.

Lemma kn_ne (kn c : kername) : negb (kn == c) -> (c == kn) = false.
Proof. destruct (eqb_spec kn c); [discriminate|]. intros _. destruct (eqb_spec c kn); [congruence|reflexivity]. Qed.

Lemma base_agree_ne g kn mdecl : genv_agree (fun c => negb (kn == c)) g (block_base g kn mdecl).
Proof.
  (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros ind k u v args hc. unfold ctor_of. now rw (kn_ne _ _ hc).
  - intros ind k u v pv iv cv hc. unfold branch_of. now rw (kn_ne _ _ hc).
Qed.

(** No container field (run 266). *)
Definition fkind_none0 gb kn mdecl upc H nw :=
  fkind_none gb kn mdecl upc H nw (fun _ _ _ _ _ => ∅) (fun _ _ _ => ∅) (fun _ _ _ _ _ => ∅) (fun _ _ _ _ _ _ => ∅).

(** The block's own [g_ind] of a family container block, recursive or not
    (run 258: the variant case is [noocc_heq]). *)
Lemma fam_heqg rest kn mdecl p1 nq (fs : term -> bool) s0 (H : valuation -> Prop)
  (hfs0 : fs_sound (block_base (genv_of rest) kn mdecl) (fun w => lvl w s0) H fs)
  (lb : sort -> bool) (hlb : forall w s, H w -> lb s -> lvl w s <= lvl w s0)
  (cfb : nat -> term -> bool) (rq : bool) (hb : famc_partsT kn mdecl p1 nq fs s0 lb cfb rq)
  (CF : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet) (CA : valuation -> nat -> term -> ZFSet)
  (CB : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet) (Cg : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet)
  (hK : fkind_ok (block_base (genv_of rest) kn mdecl) kn mdecl (dec (famm mdecl p1 s0)) H (fun w => lvl w s0) cfb CF CA CB Cg) ind u v (hk : ind.(inductive_mind) = kn)
  (hw : H (subst_instance_valuation u v)) args :
  ind_of (genv_of rest) kn mdecl ind u v args ≡
    fib (bbnd mdecl (subst_instance_valuation u v))
      (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl (subst_instance_valuation u v)) ind.(inductive_ind) args.
Proof.
  destruct (block_noocc kn mdecl) eqn:hn; [|exact (block_heq _ _ _ _ _ _ hk hn args)].
  unfold ind_of. rw hk eqb_refl hn.
  exact (noocc_heq (block_base (genv_of rest) kn mdecl) kn mdecl p1 nq fs s0 lb cfb rq hb CF CA CB Cg H hfs0 hlb hK
    (block_base_ok _ kn mdecl (genv_of_ok rest)) hn (genv_of rest)
    (fun _ _ _ => eqS_refl _) (base_agree_ne _ kn mdecl) _ _ args hw).
Qed.

Lemma fam_heq rest kn mdecl p1 nq (ok : inductive -> Instance.t -> nat -> bool) s0
  (hok : forall w ind u args, ok ind u #|args| -> (forall i, nth i args ∅ ∈ 𝕍 (lvl w s0)) ->
     (genv_of rest).(g_ind) ind u w args ∈ 𝕍 (lvl w s0))
  (hb : famc_okb kn mdecl p1 nq ok s0) ind u v (hk : ind.(inductive_mind) = kn) args :
  ind_of (genv_of rest) kn mdecl ind u v args ≡
    fib (bbnd mdecl (subst_instance_valuation u v))
      (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl (subst_instance_valuation u v)) ind.(inductive_ind) args.
Proof.
  exact (fam_heqg rest kn mdecl p1 nq _ s0 _ (fsmallb_fs_sound (block_base (genv_of rest) kn mdecl) (fun w => lvl w s0) ok hok) _ (fun w s _ h => lvl_leb_le w s s0 h) _ false (famc_parts _ _ _ _ _ _ _ _ hb) _ _ _ _ (fkind_none0 _ _ _ _ _ _) ind u v hk I args).
Qed.

(** The container of a family block as declared in an environment, for a
    term check [fs] sound on a guard set [H] (run 263). *)
Definition fam_ccompG_envg rest kn mdecl p1 nq (fs : term -> bool) s0 (H : valuation -> Prop) (hH : gclosed H)
  (hfs0 : fs_sound (block_base (genv_of rest) kn mdecl) (fun w => lvl w s0) H fs)
  (lb : sort -> bool) (hlb : forall w s, H w -> lb s -> lvl w s <= lvl w s0)
  (cfb : nat -> term -> bool) (hb : famc_okgb kn mdecl p1 nq fs s0 lb cfb)
  (CF : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet) (CA : valuation -> nat -> term -> ZFSet)
  (CB : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet) (Cg : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet)
  (hK : fkind_ok (block_base (genv_of rest) kn mdecl) kn mdecl (dec (famm mdecl p1 s0)) H (fun w => lvl w s0) cfb CF CA CB Cg) ind u v (hk : ind.(inductive_mind) = kn) :
  ccompG (H (subst_instance_valuation u v) /\ lvl (subst_instance_valuation u v) s0 <= lvl (subst_instance_valuation u v) (famsL mdecl p1 s0))
    (lvl (subst_instance_valuation u v) s0) ((genv_of ((kn, InductiveDecl mdecl) :: rest)).(g_ind) ind u v)
    (mkfamN p1 (famDs (block_base (genv_of rest) kn mdecl) mdecl p1 s0 (subst_instance_valuation u v)) enc) :=
  fam_ccompG (block_base (genv_of rest) kn mdecl) kn mdecl p1 nq fs s0 lb cfb false (famc_parts kn mdecl p1 nq fs s0 lb cfb hb) CF CA CB Cg H hH hfs0 hlb hK
    (block_base_ok _ kn mdecl (genv_of_ok rest)) eq_refl (genv_of ((kn, InductiveDecl mdecl) :: rest)) ind ind.(inductive_ind) u v
    (fun hw => fam_heqg rest kn mdecl p1 nq fs s0 H hfs0 lb hlb cfb false (famc_parts kn mdecl p1 nq fs s0 lb cfb hb) CF CA CB Cg hK ind u v hk (proj1 hw)).

Definition fam_ccomp_envg rest kn mdecl p1 nq (fs : term -> bool) s0 (H : valuation -> Prop) (hH : gclosed H)
  (hfs0 : fs_sound (block_base (genv_of rest) kn mdecl) (fun w => lvl w s0) H fs)
  (lb : sort -> bool) (hlb : forall w s, H w -> lb s -> lvl w s <= lvl w s0)
  (cfb : nat -> term -> bool) (hb : famc_okgb kn mdecl p1 nq fs s0 lb cfb)
  (CF : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet) (CA : valuation -> nat -> term -> ZFSet)
  (CB : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet) (Cg : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet)
  (hK : fkind_ok (block_base (genv_of rest) kn mdecl) kn mdecl (dec (famm mdecl p1 s0)) H (fun w => lvl w s0) cfb CF CA CB Cg) ind u v (hk : ind.(inductive_mind) = kn)
  (hw : H (subst_instance_valuation u v) /\ lvl (subst_instance_valuation u v) s0 <= lvl (subst_instance_valuation u v) (famsL mdecl p1 s0)) :
  ccomp (lvl (subst_instance_valuation u v) s0) ((genv_of ((kn, InductiveDecl mdecl) :: rest)).(g_ind) ind u v)
    (mkfamN p1 (famDs (block_base (genv_of rest) kn mdecl) mdecl p1 s0 (subst_instance_valuation u v)) enc) :=
  ccomp_at (fam_ccompG_envg rest kn mdecl p1 nq fs s0 H hH hfs0 lb hlb cfb hb CF CA CB Cg hK ind u v hk) hw.

(** The container of a family block as declared in an environment. *)
Definition fam_ccomp_env rest kn mdecl p1 nq (ok : inductive -> Instance.t -> nat -> bool) s0
  (hok : forall w ind u args, ok ind u #|args| -> (forall i, nth i args ∅ ∈ 𝕍 (lvl w s0)) ->
     (genv_of rest).(g_ind) ind u w args ∈ 𝕍 (lvl w s0))
  (hb : famc_okb kn mdecl p1 nq ok s0) ind u v (hk : ind.(inductive_mind) = kn)
  (hw : lvl (subst_instance_valuation u v) s0 <= lvl (subst_instance_valuation u v) (famsL mdecl p1 s0)) :
  ccomp (lvl (subst_instance_valuation u v) s0) ((genv_of ((kn, InductiveDecl mdecl) :: rest)).(g_ind) ind u v)
    (mkfamN p1 (famDs (block_base (genv_of rest) kn mdecl) mdecl p1 s0 (subst_instance_valuation u v)) enc) :=
  fam_ccomp_envg rest kn mdecl p1 nq _ s0 _ gclosed_true (fsmallb_fs_sound (block_base (genv_of rest) kn mdecl) (fun w => lvl w s0) ok hok) _ (fun w s _ h => lvl_leb_le w s s0 h) _ hb _ _ _ _ (fkind_none0 _ _ _ _ _ _)
    ind u v hk (conj I hw).

(** The smallness of a family block as declared in an environment, on the
    guard set (run 263). *)
Lemma fam_small_envg rest kn mdecl p1 nq (fs : term -> bool) s0 (H : valuation -> Prop) (hH : gclosed H)
  (hfs0 : fs_sound (block_base (genv_of rest) kn mdecl) (fun w => lvl w s0) H fs)
  (lb : sort -> bool) (hlb : forall w s, H w -> lb s -> lvl w s <= lvl w s0)
  (cfb : nat -> term -> bool) (hb : famc_okgb kn mdecl p1 nq fs s0 lb cfb)
  (CF : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet) (CA : valuation -> nat -> term -> ZFSet)
  (CB : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet) (Cg : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet)
  (hK : fkind_ok (block_base (genv_of rest) kn mdecl) kn mdecl (dec (famm mdecl p1 s0)) H (fun w => lvl w s0) cfb CF CA CB Cg) ind u w Pv idx (hk : ind.(inductive_mind) = kn)
  (hw : H (subst_instance_valuation u w)) :
  (genv_of ((kn, InductiveDecl mdecl) :: rest)).(g_ind) ind u w (insF p1 Pv idx) ∈ 𝕍 (lvl (subst_instance_valuation u w) s0).
Proof.
  refine (transpS (fun A => A ∈ 𝕍 _) (sym (fam_heqg rest kn mdecl p1 nq fs s0 H hfs0 lb hlb cfb false (famc_parts kn mdecl p1 nq fs s0 lb cfb hb) CF CA CB Cg hK ind u w hk hw (insF p1 Pv idx))) _).
  exact (fam_small (block_base (genv_of rest) kn mdecl) kn mdecl p1 nq fs s0 lb cfb false (famc_parts kn mdecl p1 nq fs s0 lb cfb hb) CF CA CB Cg H hH hfs0 hlb hK
    (block_base_ok _ kn mdecl (genv_of_ok rest)) eq_refl _ Pv _ idx hw).
Qed.

(** Run 327 (S1): the environment versions of [fam_ccompGq]/[fam_smallq], at any flag. *)
Definition fam_ccompGq_envg rest kn mdecl p1 nq (fs : term -> bool) s0 (H : valuation -> Prop) (hH : gclosed H)
  (hfs0 : fs_sound (block_base (genv_of rest) kn mdecl) (fun w => lvl w s0) H fs)
  (lb : sort -> bool) (hlb : forall w s, H w -> lb s -> lvl w s <= lvl w s0)
  (cfb : nat -> term -> bool) (rq : bool) (hb : famc_partsT kn mdecl p1 nq fs s0 lb cfb rq)
  (CF : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet) (CA : valuation -> nat -> term -> ZFSet)
  (CB : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet) (Cg : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet)
  (hK : fkind_ok (block_base (genv_of rest) kn mdecl) kn mdecl (dec (famm mdecl p1 s0)) H (fun w => lvl w s0) cfb CF CA CB Cg) ind u v (hk : ind.(inductive_mind) = kn)
  (q0 : list ZFSet) (hq0l : #|q0| = p1) :
  ccompG ((H (subst_instance_valuation u v) /\ Box (forall x, In x q0 -> x ∈ 𝕍 (lvl (subst_instance_valuation u v) s0)))
      /\ lvl (subst_instance_valuation u v) s0 <= lvl (subst_instance_valuation u v) (famsL mdecl p1 s0))
    (lvl (subst_instance_valuation u v) s0) ((genv_of ((kn, InductiveDecl mdecl) :: rest)).(g_ind) ind u v)
    (fun F idx => mkfamN p1 (famDs (block_base (genv_of rest) kn mdecl) mdecl p1 s0 (subst_instance_valuation u v)) enc F (q0 ++ idx)) :=
  fam_ccompGq (block_base (genv_of rest) kn mdecl) kn mdecl p1 nq fs s0 lb cfb rq hb CF CA CB Cg H hH hfs0 hlb hK
    (block_base_ok _ kn mdecl (genv_of_ok rest)) q0 hq0l (genv_of ((kn, InductiveDecl mdecl) :: rest)) ind ind.(inductive_ind) u v
    (fun hw => fam_heqg rest kn mdecl p1 nq fs s0 H hfs0 lb hlb cfb rq hb CF CA CB Cg hK ind u v hk (proj1 (proj1 hw))).

Lemma fam_smallq_envg rest kn mdecl p1 nq (fs : term -> bool) s0 (H : valuation -> Prop) (hH : gclosed H)
  (hfs0 : fs_sound (block_base (genv_of rest) kn mdecl) (fun w => lvl w s0) H fs)
  (lb : sort -> bool) (hlb : forall w s, H w -> lb s -> lvl w s <= lvl w s0)
  (cfb : nat -> term -> bool) (rq : bool) (hb : famc_partsT kn mdecl p1 nq fs s0 lb cfb rq)
  (CF : valuation -> (ZFSet -> ZFSet) -> (nat -> ZFSet) -> nat -> term -> ZFSet) (CA : valuation -> nat -> term -> ZFSet)
  (CB : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet) (Cg : valuation -> (nat -> ZFSet) -> nat -> term -> ZFSet -> ZFSet -> ZFSet)
  (hK : fkind_ok (block_base (genv_of rest) kn mdecl) kn mdecl (dec (famm mdecl p1 s0)) H (fun w => lvl w s0) cfb CF CA CB Cg) ind u w Pv idx (hk : ind.(inductive_mind) = kn)
  (hw : H (subst_instance_valuation u w)) :
  (genv_of ((kn, InductiveDecl mdecl) :: rest)).(g_ind) ind u w (insF p1 Pv idx) ∈ 𝕍 (lvl (subst_instance_valuation u w) s0).
Proof.
  refine (transpS (fun A => A ∈ 𝕍 _) (sym (fam_heqg rest kn mdecl p1 nq fs s0 H hfs0 lb hlb cfb rq hb CF CA CB Cg hK ind u w hk hw (insF p1 Pv idx))) _).
  exact (fam_smallq (block_base (genv_of rest) kn mdecl) kn mdecl p1 nq fs s0 lb cfb rq hb CF CA CB Cg H hH hfs0 hlb hK
    (block_base_ok _ kn mdecl (genv_of_ok rest)) _ Pv _ idx hw).
Qed.

Section Env.
Context (rest : global_declarations) (kn : kername) (mdecl : mutual_inductive_body) (ok : inductive -> Instance.t -> nat -> bool) (s0 : sort)
  (hok : forall w ind u args, ok ind u #|args| -> (forall i, nth i args ∅ ∈ 𝕍 (lvl w s0)) ->
     (genv_of rest).(g_ind) ind u w args ∈ 𝕍 (lvl w s0))
  (hn : block_noocc kn mdecl = false).

Let genv' := genv_of ((kn, InductiveDecl mdecl) :: rest).
Let gb := block_base (genv_of rest) kn mdecl.
Let hgb : genv_ok gb := block_base_ok _ kn mdecl (genv_of_ok rest).

(** The container of a single-parameter block as declared in an environment. *)
Theorem gen_container_env pk (hb : genc_okb kn mdecl pk ok s0) ind u v (hk : ind.(inductive_mind) = kn) :
  container_inv (lvl (subst_instance_valuation u v) s0) genv' ind u v.
Proof.
  exact (gen_container_inv gb kn mdecl pk ok s0 hb hok hgb genv' ind ind.(inductive_ind) u v
    (block_heq (genv_of rest) kn mdecl ind u v hk hn)).
Qed.

Lemma gen_small_env pk (hb : genc_okb kn mdecl pk ok s0) ind u w P idx (hk : ind.(inductive_mind) = kn) :
  P ∈ 𝕍 (lvl (subst_instance_valuation u w) s0) ->
  genv'.(g_ind) ind u w (P :: idx) ∈ 𝕍 (lvl (subst_instance_valuation u w) s0).
Proof.
  intros hP.
  refine (transpS (fun A => A ∈ 𝕍 _) (sym (block_heq (genv_of rest) kn mdecl ind u w hk hn (P :: idx))) _).
  exact (gen_small gb kn mdecl pk ok s0 hb hok hgb _ _ P idx hP).
Qed.

Lemma fam_small_env p1 nq (hb : famc_okb kn mdecl p1 nq ok s0) ind u w Pv idx (hk : ind.(inductive_mind) = kn) :
  genv'.(g_ind) ind u w (insF p1 Pv idx) ∈ 𝕍 (lvl (subst_instance_valuation u w) s0).
Proof.
  exact (fam_small_envg rest kn mdecl p1 nq _ s0 _ gclosed_true (fsmallb_fs_sound (block_base (genv_of rest) kn mdecl) (fun w => lvl w s0) ok hok) _ (fun w s _ h => lvl_leb_le w s s0 h) _ hb _ _ _ _ (fkind_none0 _ _ _ _ _ _)
    ind u w Pv idx hk I).
Qed.

End Env.
End ModelContAuto.
