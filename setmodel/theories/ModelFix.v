(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelRel.

(** * Blocks of fixpoints in the model

    A block of fixpoints denotes the unique solution of its equations
    ([ModelInterp.fix_val]).  The solution is built by recursion on the
    values of the inductive type the block recurses on: the value at a
    constructor value is the block's branch for that constructor, read with
    the induction hypotheses bound to the values at the constructor's
    recursive arguments. *)

Module ModelFix (Import Z : IZFU).
Include ModelRel.ModelRel Z.
Import L.

Set Default Goal Selector "!".

(** ** Well-founded recursion

    Over the elements [t] of a predicate [L] with a well-founded relation
    [child], a step [H] that only reads its argument at the children of [t]
    determines a unique function [rval] with [rval t ≡ H t rval].  Its graph
    is the least relation closed under the step. *)

Section WfRec.
  Context {T : Set} (L : T -> SProp) (child : T -> T -> SProp).
  Context (hwf : forall P : T -> SProp,
    (forall t, L t -> (forall c, child c t -> P c) -> P t) -> forall t, L t -> P t).
  Context (H : T -> (T -> ZFSet) -> ZFSet).
  Context (Hext : forall t f f', L t -> (forall c, child c t -> f c ≡ f' c) -> H t f ≡ H t f').

  Definition rclosed (Q : T -> ZFSet -> SProp) : SProp :=
    forall t (f : T -> ZFSet), L t -> (forall c, child c t -> Q c (f c)) -> Q t (H t f).

  Definition rgraph (t : T) (y : ZFSet) : SProp := forall Q, rclosed Q -> Q t y.

  Lemma rgraph_closed : rclosed rgraph.
  Proof. intros t f hL hc Q hQ. apply hQ; [exact hL|]. intros c hcc. exact (hc c hcc Q hQ). Qed.

  Lemma rgraph_inv t y : rgraph t y ->
    L t ∧ exS (T -> ZFSet) (fun f => (forall c, child c t -> rgraph c (f c)) ∧ y ≡ H t f).
  Proof.
    intros h.
    pose (Q := fun t y => rgraph t y ∧
      (L t ∧ exS (T -> ZFSet) (fun f => (forall c, child c t -> rgraph c (f c)) ∧ y ≡ H t f))).
    assert (hQ : rclosed Q).
    { intros t' f hL hc. split.
      - apply rgraph_closed; [exact hL|]. intros c hcc. exact (fstS (hc c hcc)).
      - split; [exact hL|]. exists f. split; [intros c hcc; exact (fstS (hc c hcc))|reflexivity]. }
    exact (sndS (h Q hQ)).
  Qed.

  Definition rval (t : T) : ZFSet := ⋃ (ZFreplacement oneS (fun _ y => rgraph t y)).

  Lemma rval_of t y : rgraph t y -> (forall y', rgraph t y' -> y' ≡ y) -> rval t ≡ y.
  Proof.
    intros hy hu. unfold rval.
    assert (hex : ∀ x ∈ oneS, exU ZFSet (fun y => rgraph t y)).
    { intros _ _. exists y. split; [exact hy|]. intros y' hy'. exact (sym (hu y' hy')). }
    assert (e : ZFreplacement oneS (fun _ y => rgraph t y) ≡ setSingl y).
    { apply ZFext.
      - intros z hz. apply (ZFinreplacement _ _ _ hex) in hz. destruct hz as [_ [_ hz]].
        apply inSetSingl. exact (hu z hz).
      - intros z hz. apply inSetSingl in hz. apply (ZFinreplacement _ _ _ hex).
        exists ∅. split; [exact empty_in_oneS|]. exact (transpS (rgraph t) (sym hz) hy). }
    exact (trans (fequal ⋃ e) (union_singl y)).
  Qed.

  Lemma rgraph_unique : forall t, L t -> rgraph t (H t rval) ∧ (forall y, rgraph t y -> y ≡ H t rval).
  Proof.
    apply hwf. intros t hL IH.
    assert (hc : forall c, child c t -> rgraph c (rval c)).
    { intros c hcc. destruct (IH c hcc) as [h1 h2]. exact (transpS (rgraph c) (sym (rval_of _ _ h1 h2)) h1). }
    split; [exact (rgraph_closed t rval hL hc)|].
    intros y hy. destruct (rgraph_inv t y hy) as [_ [f [hf e]]]. refine (trans e _).
    apply Hext; [exact hL|]. intros c hcc. destruct (IH c hcc) as [h1 h2].
    exact (trans (h2 _ (hf c hcc)) (sym (rval_of _ _ h1 h2))).
  Qed.

  Lemma rval_eq t : L t -> rval t ≡ H t rval.
  Proof. intros hL. destruct (rgraph_unique t hL) as [h1 h2]. exact (rval_of _ _ h1 h2). Qed.

  (** What the step preserves, given it at the children, holds of [rval]. *)
  Lemma rval_in (P : T -> ZFSet -> SProp) :
    (forall t f, L t -> (forall c, child c t -> P c (f c)) -> P t (H t f)) ->
    forall t, L t -> P t (rval t).
  Proof.
    intros hP. apply hwf. intros t hL IH.
    refine (transpS (P t) (sym (rval_eq t hL)) _). exact (hP t rval hL IH).
  Qed.

  (** Any function that satisfies the equation is [rval]. *)
  Lemma rval_unique (F : T -> ZFSet) :
    (forall t, L t -> F t ≡ H t F) -> forall t, L t -> F t ≡ rval t.
  Proof.
    intros hF. apply hwf. intros t hL IH.
    refine (trans (hF t hL) (trans _ (sym (rval_eq t hL)))).
    apply Hext; [exact hL|]. exact IH.
  Qed.
End WfRec.

(** ** Induction on the values of a block

    The children of a value [x] of a block's [j]-th type are the values
    that every family [R] holds of when [x] is built from [R]'s values: the
    values of its recursive arguments, at the tuples of their domains.  On
    the least fixed point, they are well founded. *)

Lemma vagree_refl' w : vagree w w.
Proof. split; reflexivity. Qed.

Lemma vagree_trans'' w1 w2 w3 : vagree w1 w2 -> vagree w2 w3 -> vagree w1 w3.
Proof. intros [h1 h2] [h3 h4]. split; intros; [now rw h1 h3|now rw h2 h4]. Qed.

Definition bnode : Set := (nat * list ZFSet * ZFSet)%type.

Section BlockWf.
  Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).
  Context (hg0 : genv_ok g0).
  Context (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
  Context (hpar : forall R R' w, tagree (gV g0 kn mdecl R) w (gV g0 kn mdecl R') w (ptel mdecl)).
  Context (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)).

  Definition bchild (w : valuation) (c t : bnode) : SProp :=
    let '(j', a', x') := c in
    let '(j, a, x) := t in
    match nth_error mdecl.(ind_bodies) j with
    | Some idecl => forall R : vfam, vfam_inv R ->
        x ∈ ind_sem_v (gV g0 kn mdecl R) mdecl idecl w a -> R w j' a' x'
    | None => TrueS
    end.

  Definition bL (w : valuation) (t : bnode) : SProp :=
    let '(j, a, x) := t in block_lfp g0 kn mdecl w j a x.

  Lemma block_wf_ind w (P : bnode -> SProp) :
    (forall t, bL w t -> (forall c, bchild w c t -> P c) -> P t) -> forall t, bL w t -> P t.
  Proof.
    intros hP.
    pose (R := fun w1 j a x => block_lfp g0 kn mdecl w1 j a x ∧ (vagree w1 w -> P (j, a, x))).
    assert (hRi : vfam_inv R).
    { intros w1 w2 h12 j a x [h1 h2]. split; [exact (block_lfp_inv _ _ _ w1 w2 h12 j a x h1)|].
      intros h2w. apply h2. exact (vagree_trans'' _ _ _ h12 h2w). }
    assert (hRl : vfam_le R (block_lfp g0 kn mdecl)) by (intros w1 j a x h; exact (fstS h)).
    assert (hRc : vfam_le (blockΨ g0 kn mdecl R) R).
    { intros w1 j a x h. split.
      - apply (block_lfp_closed g0 kn mdecl hnpars hpar hpos).
        exact (blockΨ_mono g0 kn mdecl hnpars hpar hpos R _ hRl w1 j a x h).
      - intros hw.
        have h1 := blockΨ_inv g0 kn mdecl hg0 R hRi w1 w hw j a x h.
        apply hP.
        + apply (block_lfp_closed g0 kn mdecl hnpars hpar hpos).
          exact (blockΨ_mono g0 kn mdecl hnpars hpar hpos R _ hRl w j a x h1).
        + intros [[j2 a2] x2] hc. cbn in hc. unfold blockΨ in h1.
          destruct (nth_error (ind_bodies mdecl) j) as [idecl|]; [|destruct h1].
          destruct h1 as [_ [_ [hx _]]].
          exact (sndS (hc R hRi hx) (vagree_refl' w)). }
    intros [[j a] x] hL.
    exact (sndS (block_lfp_least g0 kn mdecl R hRi hRc w j a x hL) (vagree_refl' w)).
  Qed.
End BlockWf.

(** ** Replacing recursive calls, semantically

    [FixShape.abstract] maps a term in the context of a block's functions
    and a branch's [nloc] variables to one in the context of the branch and
    [nih] induction hypotheses.  It preserves the value of the term when the
    two contexts agree on the variables they share and every call it
    replaces denotes what its replacement denotes ([hcall]). *)

Lemma obind_inv {A B} (o : option A) (f : A -> option B) r :
  FixShape.obind o f = Some r -> ∑ a, (o = Some a) × (f a = Some r).
Proof. destruct o as [a|]; cbn; [intros h; exact (a; (eq_refl, h))|discriminate]. Qed.

Lemma map_option_out_map_inv {A B} (f : A -> option B) l l' :
  map_option_out (map f l) = Some l' -> All2 (fun a b => f a = Some b) l l'.
Proof.
  induction l as [|a l IH] in l' |- *; cbn.
  - intros h. injection h as <-. constructor.
  - destruct (f a) as [b|] eqn:ha; [|discriminate].
    destruct (map_option_out (map f l)) as [l''|]; [|discriminate].
    intros h. injection h as <-. constructor; [exact ha|exact (IH _ eq_refl)].
Qed.

Section AbsSem.
  Context (g : genv) (v : valuation) (nloc nfix nih : nat)
    (call : nat -> nat -> list app_annot -> option term)
    (BaseRel : (nat -> ZFSet) -> (nat -> ZFSet) -> SProp).
  Context (hbase_ext : forall Bo Ba Bo' Ba', (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) ->
    BaseRel Bo Ba -> BaseRel Bo' Ba').
  Context (hbase_loc : forall Bo Ba, BaseRel Bo Ba -> forall i, i < nloc -> Ba (nih + i) ≡ Bo i).
  Context (hbase_out : forall Bo Ba, BaseRel Bo Ba -> forall i, nloc + nfix <= i ->
    Ba (i - nfix + nih) ≡ Bo i).

  (** The original environment [Eo] and the abstracted one [Ea], under [k]
      binders. *)
  Definition AgreeE (k : nat) (Eo Ea : nat -> ZFSet) : SProp :=
    (forall i, i < k -> Ea i ≡ Eo i) ∧ BaseRel (fun i => Eo (k + i)) (fun i => Ea (k + i)).

  Definition StkRel (Eo Ea : nat -> ZFSet) (so sa : list app_annot) : Type :=
    All2 (fun ao aa => (ao.(aa_scod) = aa.(aa_scod)) × Box (interp g v Ea aa.(aa_arg) ≡ interp g v Eo ao.(aa_arg)))
      so sa.

  Context (hcall : forall k k' stk r Eo Ea so, call k k' stk = Some r -> AgreeE k Eo Ea ->
    StkRel Eo Ea so stk -> interp g v Ea r ≡ interp g v Eo (mkApps (tRel (k + nloc + nfix - 1 - k')) so)).

  Lemma agree_var k Eo Ea i :
    AgreeE k Eo Ea -> ((k + nloc <=? i) && (i <? k + nloc + nfix)) = false ->
    interp g v Ea (FixShape.abstract_var nloc nfix nih k i) ≡ Eo i.
  Proof.
    intros [h1 h2] hi. unfold FixShape.abstract_var.
    destruct (Nat.ltb_spec i k) as [hk|hk]; [exact (h1 i hk)|].
    destruct (Nat.ltb_spec i (k + nloc)) as [hl|hl]; cbn.
    - have e := hbase_loc _ _ h2 (i - k) ltac:(lia). cbn in e.
      replace (k + (nih + (i - k))) with (i + nih) in e by lia.
      replace (k + (i - k)) with i in e by lia. exact e.
    - destruct (Nat.leb_spec (k + nloc) i); [|lia].
      destruct (Nat.ltb_spec i (k + nloc + nfix)); [discriminate|].
      have e := hbase_out _ _ h2 (i - k) ltac:(lia). cbn in e.
      replace (k + (i - k - nfix + nih)) with (i - nfix + nih) in e by lia.
      replace (k + (i - k)) with i in e by lia. exact e.
  Qed.

  Lemma agree_up k Eo Ea a a' : a' ≡ a -> AgreeE k Eo Ea -> AgreeE (S k) (scons a Eo) (scons a' Ea).
  Proof.
    intros ea [h1 h2]. split; [|exact h2].
    intros [|i] hi; [exact ea|]. apply h1. lia.
  Qed.

  Lemma agree_ctx k Eo Ea m vals vals' :
    vals' ≡ vals -> AgreeE k Eo Ea -> AgreeE (m + k) (ctx_env m vals Eo) (ctx_env m vals' Ea).
  Proof.
    intros ev [h1 h2]. destruct (sym ev). split.
    - intros i hi. unfold ctx_env. destruct (Nat.ltb_spec i m); [reflexivity|]. apply h1. lia.
    - refine (hbase_ext _ _ _ _ _ _ h2); intros i; unfold ctx_env;
        (destruct (Nat.ltb_spec (m + k + i) m); [lia|]); now replace (m + k + i - m) with (k + i) by lia.
  Qed.

  Lemma mkApps_rel Eo Ea fo fa so sa :
    interp g v Ea fa ≡ interp g v Eo fo -> StkRel Eo Ea so sa ->
    interp g v Ea (mkApps fa sa) ≡ interp g v Eo (mkApps fo so).
  Proof.
    intros e h. induction h as [|ao aa so sa [hs [ha]] _ IH] in fo, fa, e |- *; [exact e|].
    cbn. apply IH. cbn. rw -hs. destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app e ha).
  Qed.

  Lemma map_interp_All2 Eo Ea l l' :
    All2 (fun a b => Box (interp g v Ea b ≡ interp g v Eo a)) l l' ->
    map (interp g v Ea) l' ≡ map (interp g v Eo) l.
  Proof.
    induction 1 as [|a b l l' [h] _ IH]; [reflexivity|]. cbn.
    exact (fequal2 (fun x y => x :: y) h IH).
  Qed.

  Abbreviation abs := (FixShape.abstract nloc nfix nih call).

  Definition AbsP (t : term) : Prop :=
    Box (forall k stk r Eo Ea so, abs k stk t = Some r -> AgreeE k Eo Ea -> StkRel Eo Ea so stk ->
           interp g v Ea r ≡ interp g v Eo (mkApps t so)).

  Lemma abs_nil {t k r Eo Ea} : AbsP t -> abs k [] t = Some r -> AgreeE k Eo Ea ->
    interp g v Ea r ≡ interp g v Eo t.
  Proof. intros [h] e ha. exact (h k [] r Eo Ea [] e ha (All2_nil)). Qed.

  Lemma abs_list_sem k Eo Ea l l' :
    All AbsP l -> map_option_out (map (abs k []) l) = Some l' -> AgreeE k Eo Ea ->
    map (interp g v Ea) l' ≡ map (interp g v Eo) l.
  Proof.
    intros hl e ha. apply map_interp_All2.
    have h2 := map_option_out_map_inv _ _ _ e. clear e.
    induction h2 as [|a b l l' hab _ IH]; [constructor|].
    inversion hl as [|? ? ha' hl']; subst. constructor; [|exact (IH hl')].
    constructor. exact (abs_nil ha' hab ha).
  Qed.

  Lemma map_All2S {A B} (F : B -> ZFSet) (F' : A -> ZFSet) l l' :
    All2 (fun a b => Box (F b ≡ F' a)) l l' -> map F l' ≡ map F' l.
  Proof.
    induction 1 as [|a b l l' [h] _ IH]; [reflexivity|]. cbn.
    exact (fequal2 (fun x y => x :: y) h IH).
  Qed.

  Lemma mapi_rec_All2 {A B} (f : nat -> B -> ZFSet) (f' : nat -> A -> ZFSet) l l' n :
    All2 (fun a b => Box (forall k, f k b ≡ f' k a)) l l' -> mapi_rec f l' n ≡ mapi_rec f' l n.
  Proof.
    induction 1 as [|a b l l' [h] _ IH] in n |- *; [reflexivity|]. cbn.
    exact (fequal2 (fun x y => x :: y) (h n) (IH (S n))).
  Qed.

  Lemma nth_map_All2 {A B} (F : B -> list ZFSet -> ZFSet) (F' : A -> list ZFSet -> ZFSet) l l' :
    All2 (fun a b => Box (forall vals, F b vals ≡ F' a vals)) l l' ->
    forall k vals, nth k (map F l') (fun _ => ∅) vals ≡ nth k (map F' l) (fun _ => ∅) vals.
  Proof.
    induction 1 as [|a b l l' [h] _ IH]; intros [|k] vals; cbn; [reflexivity|reflexivity|apply h|apply IH].
  Qed.

  Lemma abstract_sem t : AbsP t.
  Proof.
    induction t using term_forall_list_ind; constructor; intros k stk r Eo Ea so e ha hs; cbn in e.
    - (* tRel *)
      destruct ((k + nloc <=? n) && (n <? k + nloc + nfix)) eqn:hr.
      + refine (trans (hcall _ _ _ _ _ _ _ e ha hs) _).
        apply andb_prop in hr as [h1 h2]. apply Nat.leb_le in h1. apply Nat.ltb_lt in h2.
        replace (k + nloc + nfix - 1 - (k + nloc + nfix - 1 - n)) with n by lia. reflexivity.
      + injection e as <-. apply mkApps_rel; [|exact hs]. exact (agree_var _ _ _ _ ha hr).
    - (* tVar *) injection e as <-. apply mkApps_rel; [reflexivity|exact hs].
    - (* tEvar *)
      destruct (obind_inv _ _ _ e) as [l' [_ e1]]. injection e1 as <-.
      apply mkApps_rel; [reflexivity|exact hs].
    - (* tSort *) injection e as <-. apply mkApps_rel; [reflexivity|exact hs].
    - (* tProd *)
      destruct (obind_inv _ _ _ e) as [A' [eA e1]]. destruct (obind_inv _ _ _ e1) as [B' [eB e2]].
      injection e2 as <-. apply mkApps_rel; [|exact hs]. cbn.
      have hA := abs_nil IHt1 eA ha.
      assert (hB : forall a, interp g v (scons a Ea) B' ≡ interp g v (scons a Eo) t2).
      { intros a. exact (abs_nil IHt2 eB (agree_up _ _ _ a a (eqS_refl a) ha)). }
      destruct Sort.is_propositional.
      + apply propPi_ext; [exact hA|intros a _; exact (hB a)].
      + apply setPi_ext; [exact hA|intros a _; exact (hB a)].
    - (* tLambda *)
      destruct (obind_inv _ _ _ e) as [A' [eA e1]]. destruct (obind_inv _ _ _ e1) as [B' [_ e2]].
      destruct (obind_inv _ _ _ e2) as [b' [eb e3]].
      injection e3 as <-. apply mkApps_rel; [|exact hs]. cbn.
      destruct Sort.is_propositional; [reflexivity|].
      apply lam_ext; [exact (abs_nil IHt1 eA ha)|].
      intros a _. exact (abs_nil IHt3 eb (agree_up _ _ _ a a (eqS_refl a) ha)).
    - (* tLetIn *)
      destruct (obind_inv _ _ _ e) as [b' [eb e1]]. destruct (obind_inv _ _ _ e1) as [B' [_ e2]].
      destruct (obind_inv _ _ _ e2) as [t' [et e3]]. destruct (obind_inv _ _ _ e3) as [T' [_ e4]].
      injection e4 as <-. apply mkApps_rel; [|exact hs]. cbn.
      exact (abs_nil IHt3 et (agree_up _ _ _ _ _ (abs_nil IHt1 eb ha) ha)).
    - (* tApp *)
      destruct (obind_inv _ _ _ e) as [A' [_ e1]]. destruct (obind_inv _ _ _ e1) as [B' [_ e2]].
      destruct (obind_inv _ _ _ e2) as [v' [ev e3]].
      destruct IHt3 as [IHu].
      match goal with |- _ ≡ interp _ _ _ (mkApps (tApp ?na ?sA ?sB _ _ _ _) _) =>
        refine (IHu k _ r Eo Ea (mk_app_annot na sA sB t1 t2 t4 :: so) e3 ha _) end.
      constructor; [|exact hs]. split; [reflexivity|]. constructor. exact (abs_nil IHt4 ev ha).
    - (* tConst *) injection e as <-. apply mkApps_rel; [reflexivity|exact hs].
    - (* tInd *)
      destruct (obind_inv _ _ _ e) as [l' [el e1]]. injection e1 as <-.
      apply mkApps_rel; [|exact hs]. cbn. apply fequal. exact (abs_list_sem _ _ _ _ _ X el ha).
    - (* tConstruct *)
      destruct (obind_inv _ _ _ e) as [l' [el e1]]. injection e1 as <-.
      apply mkApps_rel; [|exact hs]. cbn. apply fequal. exact (abs_list_sem _ _ _ _ _ X el ha).
    - (* tCase *)
      destruct (obind_inv _ _ _ e) as [pars' [epars e1]]. destruct (obind_inv _ _ _ e1) as [inds' [_ e2]].
      destruct (obind_inv _ _ _ e2) as [ret' [_ e3]]. destruct (obind_inv _ _ _ e3) as [c' [ec e4]].
      destruct (obind_inv _ _ _ e4) as [brs' [ebrs e5]].
      injection e5 as <-. apply mkApps_rel; [|exact hs].
      rw !interp_tCase. cbn [psort]. destruct Sort.is_propositional; [reflexivity|].
      destruct X as [hpars _].
      have hpv := abs_list_sem _ _ _ _ _ hpars epars ha.
      have hc := abs_nil IHt ec ha.
      refine (trans (case_val_args g v Ea _ _ brs' _ _ _ _ hpv hc) _).
      unfold case_val. apply fequal. apply mapi_rec_All2.
      have h2 := map_option_out_map_inv _ _ _ ebrs.
      eapply All2_impl; [exact (All2_All_mix_left X0 h2)|].
      intros br br'' [[_ hb] hbr]. destruct (obind_inv _ _ _ hbr) as [b' [eb e6]].
      injection e6 as <-. constructor. intros j. cbn.
      exact (abs_nil hb eb (agree_ctx _ _ _ _ _ _ (eqS_refl _) ha)).
    - (* tProj *)
      destruct (obind_inv _ _ _ e) as [pars' [_ e1]]. destruct (obind_inv _ _ _ e1) as [c' [ec e2]].
      injection e2 as <-. apply mkApps_rel; [|exact hs]. cbn.
      destruct Sort.is_propositional; [reflexivity|].
      exact (fequal (fun x => dnth _ (psnd x)) (abs_nil IHt ec ha)).
    - (* tFix *)
      destruct (obind_inv _ _ _ e) as [m' [em e1]]. injection e1 as <-.
      apply mkApps_rel; [|exact hs]. rw !interp_tFix.
      have h2 := map_option_out_map_inv _ _ _ em.
      have hlen := All2_length h2. rw -hlen.
      have h3 := All2_All_mix_left X h2.
      apply fix_val_ext.
      + unfold fix_tys. apply map_All2S. eapply All2_impl; [exact h3|].
        intros d d' [[hty _] hd]. destruct (obind_inv _ _ _ hd) as [ty [ety e2]].
        destruct (obind_inv _ _ _ e2) as [bo [_ e3]]. injection e3 as <-. constructor. cbn.
        exact (abs_nil hty ety ha).
      + unfold fix_bods. rw -hlen. apply nth_map_All2. eapply All2_impl; [exact h3|].
        intros d d' [[_ hbo] hd]. destruct (obind_inv _ _ _ hd) as [ty [_ e2]].
        destruct (obind_inv _ _ _ e2) as [bo [ebo e3]]. injection e3 as <-. constructor.
        intros vals. cbn. exact (abs_nil hbo ebo (agree_ctx _ _ _ _ _ _ (eqS_refl _) ha)).
    - (* tCoFix *)
      destruct (obind_inv _ _ _ e) as [m' [_ e1]]. injection e1 as <-.
      apply mkApps_rel; [reflexivity|exact hs].
    - (* tPrim *)
      destruct (obind_inv _ _ _ e) as [p' [_ e1]]. injection e1 as <-.
      apply mkApps_rel; [reflexivity|exact hs].
  Qed.
End AbsSem.

(** ** Closed forms of typing judgments

    A function [it_mkLambda_or_LetIn Δ T s t] in its product type gives, at
    every assignment of [Δ], its body in its type: the one proof [∅] when
    the type is a proposition. *)

Section ClosedForm.
  Context (g : genv) (v : valuation).

  Lemma sat_ass_app E Δ Δ' :
    sat_ass g v E (Δ ++ Δ') -> sat_ass g v E Δ ∧ sat_ass g v (fun i => E (#|Δ| + i)) Δ'.
  Proof.
    induction Δ as [|d Δ IH] in E |- *; cbn; intros h; [split; [exact ttS|exact h]|].
    destruct h as [h1 h2]. destruct (IH _ h1) as [h3 h4].
    split; [split; [exact h3|exact h2]|exact h4].
  Qed.

  Lemma it_type_sort Δ T s : (it_type_of_lambda_or_LetIn Δ (T, s)).2 = it_sort_of_prod Δ s.
  Proof.
    unfold it_type_of_lambda_or_LetIn, it_sort_of_prod.
    induction Δ as [|d Δ IH] in T, s |- *; cbn; [reflexivity|].
    destruct (type_of_lambda_or_LetIn d (T, s)) as [T' s'] eqn:e.
    rw IH. f_equal. unfold type_of_lambda_or_LetIn, sort_of_prod_or_LetIn in *.
    destruct decl_body; cbn in e; injection e as _ <-; reflexivity.
  Qed.

  Lemma ctx_env_snoc n vals a a' γ i :
    #|vals| = n -> a' ≡ a ->
    ctx_env (n + 1) (vals ++ [a]) γ i ≡ ctx_env n vals (scons a' γ) i.
  Proof.
    intros hl ea. unfold ctx_env.
    destruct (Nat.ltb_spec i (n + 1)), (Nat.ltb_spec i n); try lia.
    - rw app_nth1; [lia|reflexivity].
    - replace i with n by lia. rw app_nth2; [lia|]. rw hl Nat.sub_diag. cbn. now replace (n - n) with 0 by lia.
    - destruct (i - n) as [|j] eqn:hj; [lia|]. cbn. now replace (i - (n + 1)) with j by lia.
  Qed.

  Definition lam_prod_hyp (Δ : context) (t T : term) (s : sort) (γ : nat -> ZFSet) : SProp :=
    if Sort.is_propositional s then ∅ ∈ interp g v γ (it_mkProd_or_LetIn Δ s T)
    else interp g v γ (it_mkLambda_or_LetIn Δ T s t) ∈ interp g v γ (it_mkProd_or_LetIn Δ s T).

  Definition lam_prod_concl (t T : term) (s : sort) (E : nat -> ZFSet) : SProp :=
    if Sort.is_propositional s then ∅ ∈ interp g v E T else interp g v E t ∈ interp g v E T.

  Lemma lam_prod_concl_ext t T s E E' :
    (forall i, E i ≡ E' i) -> lam_prod_concl t T s E -> lam_prod_concl t T s E'.
  Proof.
    intros e. unfold lam_prod_concl. destruct Sort.is_propositional.
    - apply transpS. now apply interp_ext.
    - apply transp2S; now apply interp_ext.
  Qed.

  Lemma lam_prod_inst_box Δ : forall vals, #|vals| = #|Δ| ->
    Box (forall t T s γ, lam_prod_hyp Δ t T s γ -> sat_ass g v (ctx_env #|Δ| vals γ) Δ ->
           lam_prod_concl t T s (ctx_env #|Δ| vals γ)).
  Proof.
    induction Δ as [|d Δ IH] using rev_ind; intros vals hl.
    - destruct vals; [|discriminate]. constructor. intros t T s γ h _.
      apply (lam_prod_concl_ext _ _ _ γ).
      { intros i. unfold ctx_env. cbn. now rw Nat.sub_0_r. }
      exact h.
    - rw length_app in hl. cbn in hl.
      destruct vals as [|a vals _] using rev_ind; [cbn in hl; lia|].
      rw length_app in hl. cbn in hl.
      destruct (IH vals ltac:(lia)) as [IH'].
      constructor. intros t T s γ h hs.
      rw !length_app. cbn [length].
      rw length_app in hs. cbn [length] in hs.
      destruct (sat_ass_app _ _ _ hs) as [hs1 hs2]. cbn in hs2. destruct hs2 as [_ hd].
      unfold lam_prod_hyp in h.
      rw it_mkLambda_or_LetIn_app it_mkProd_or_LetIn_app it_type_sort in h. cbn in h.
      assert (eE : forall i, ctx_env (#|Δ| + 1) (vals ++ [a]) γ (#|Δ| + S i) ≡ γ i).
      { intros i. unfold ctx_env. destruct (Nat.ltb_spec (#|Δ| + S i) (#|Δ| + 1)); [lia|].
        now replace (#|Δ| + S i - (#|Δ| + 1)) with i by lia. }
      assert (ea : ctx_env (#|Δ| + 1) (vals ++ [a]) γ (#|Δ| + 0) ≡ a).
      { unfold ctx_env. destruct (Nat.ltb_spec (#|Δ| + 0) (#|Δ| + 1)); [|lia].
        rw app_nth2; [lia|]. replace (#|Δ| + 0 - #|vals|) with 0 by lia. reflexivity. }
      destruct d as [na [b|] ty sd]; cbn in h, hd.
      + (* a let *)
        have hb := trans (sym ea) (trans hd (interp_ext _ _ _ _ _ eE)).
        apply (lam_prod_concl_ext _ _ _ (ctx_env #|Δ| vals (scons (interp g v γ b) γ))).
        { intros i. apply sym. apply ctx_env_snoc; [lia|exact (sym hb)]. }
        apply IH'; [exact h|].
        refine (sat_ass_ext _ _ _ _ _ _ hs1). intros i. apply ctx_env_snoc; [lia|exact (sym hb)].
      + (* an assumption *)
        have ha := transp2S (fun x X => x ∈ X) ea (interp_ext _ _ _ _ _ eE) hd.
        apply (lam_prod_concl_ext _ _ _ (ctx_env #|Δ| vals (scons a γ))).
        { intros i. apply sym. apply ctx_env_snoc; [lia|reflexivity]. }
        apply IH'; [|refine (sat_ass_ext _ _ _ _ _ _ hs1); intros i; apply ctx_env_snoc; [lia|reflexivity]].
        unfold lam_prod_hyp. rw it_sort_of_prod_propositional in h.
        destruct (Sort.is_propositional s) eqn:hs'.
        * exact (propPi_app _ _ _ _ h ha).
        * refine (transpS (fun x => x ∈ _) (app_lam _ _ _ ha) (app_in_pi _ _ _ _ _ h ha)).
  Qed.
End ClosedForm.

End ModelFix.
