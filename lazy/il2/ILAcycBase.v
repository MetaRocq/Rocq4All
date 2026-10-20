(** * ILAcycBase.v — machine and IL facts for [ILAcyc] (M1)

    Heap allocation and update, the total-or-[None] list helpers, and the
    IL facts ([fvs] under shifts, atoms of a λ-nest's body, spines) the
    age-ordering proofs use.  Independent of [ILAcyc]'s definitions. *)

From Stdlib Require Import List Arith PArith Lia.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. The heap *)

Definition hfresh (h : ilheap) : Prop := forall l, (ih_next h <= l)%positive -> ih_get h l = None.

(** [h'] extends [h]. *)
Definition hsub (h h' : ilheap) : Prop := forall l o, ih_get h l = Some o -> ih_get h' l = Some o.

Lemma hsub_refl : forall h, hsub h h.
Proof. intros h l o G; exact G. Qed.

Lemma hsub_trans : forall h1 h2 h3, hsub h1 h2 -> hsub h2 h3 -> hsub h1 h3.
Proof. intros h1 h2 h3 A B l o G. apply B, A, G. Qed.

Lemma hfresh_lt : forall h l o, hfresh h -> ih_get h l = Some o -> (l < ih_next h)%positive.
Proof.
  intros h l o Hf G. destruct (Pos.lt_total l (ih_next h)) as [Hl|[Hl|Hl]]; [exact Hl| |];
    (rewrite (Hf l) in G; [discriminate|]); [rewrite Hl; apply Pos.le_refl|apply Pos.lt_le_incl; exact Hl].
Qed.

Lemma ih_alloc_spec : forall h o l h', hfresh h -> ih_alloc h o = (l, h') ->
  ih_get h' l = Some o /\ ih_get h l = None /\ (forall l0, l0 <> l -> ih_get h' l0 = ih_get h l0) /\
  hfresh h' /\ l = ih_next h /\ ih_next h' = Pos.succ l.
Proof.
  intros h o l h' Hf E. destruct (ih_alloc_inv _ _ _ _ E) as (-> & En & Go & Gn).
  split; [exact Go|]. split; [apply Hf, Pos.le_refl|].
  split; [exact Gn|].
  split; [|split; [reflexivity|exact En]].
  intros l0 Hl. rewrite En in Hl. rewrite Gn.
  - apply Hf. lia.
  - lia.
Qed.

Lemma ih_alloc_hsub : forall h o l h', hfresh h -> ih_alloc h o = (l, h') -> hsub h h'.
Proof.
  intros h o l h' Hf E l0 o0 G. destruct (ih_alloc_spec _ _ _ _ Hf E) as (_ & G0 & Go & _).
  rewrite Go; [exact G|]. intros ->. congruence.
Qed.

Lemma ih_alloc_fresh : forall h o l h', hfresh h -> ih_alloc h o = (l, h') -> hfresh h'.
Proof. intros. apply (ih_alloc_spec _ _ _ _ H H0). Qed.

Lemma ih_set_get_eq : forall h l o, ih_get (ih_set h l o) l = Some o.
Proof. intros. apply ih_get_set_eq. Qed.

Lemma ih_set_get_neq : forall h l o l0, l0 <> l -> ih_get (ih_set h l o) l0 = ih_get h l0.
Proof. intros. apply ih_get_set_neq. congruence. Qed.

Lemma ih_set_fresh : forall h l o o0, hfresh h -> ih_get h l = Some o0 -> hfresh (ih_set h l o).
Proof.
  intros h l o o0 Hf G l0 Hl. rewrite ih_next_set in Hl. rewrite ih_set_get_neq; [apply Hf; exact Hl|].
  intros ->. rewrite Hf in G by exact Hl. discriminate.
Qed.

(** Allocating a list: each allocation fresh, the results in order. *)
Lemma ih_allocs_spec : forall os h vs h', hfresh h -> ih_allocs h os = (vs, h') ->
  hfresh h' /\ hsub h h' /\ length vs = length os /\
  forall v, In v vs -> exists l o, v = Vblk l /\ In o os /\ ih_get h' l = Some o /\ ih_get h l = None.
Proof.
  induction os as [|o os IH]; intros h vs h' Hf E; cbn [ih_allocs] in E.
  - injection E as <- <-. split; [exact Hf|]. split; [apply hsub_refl|]. split; [reflexivity|]. intros v [].
  - destruct (ih_alloc h o) as [l h1] eqn:E1. destruct (ih_allocs h1 os) as [vs1 h2] eqn:E2.
    injection E as <- <-.
    destruct (ih_alloc_spec _ _ _ _ Hf E1) as (G1 & G0 & Go & Hf1 & _).
    destruct (IH _ _ _ Hf1 E2) as (Hf2 & S2 & L2 & I2).
    split; [exact Hf2|]. split; [exact (hsub_trans _ _ _ (ih_alloc_hsub _ _ _ _ Hf E1) S2)|].
    split; [cbn; rewrite L2; reflexivity|].
    intros v [<-|Iv].
    + exists l, o. split; [reflexivity|]. split; [left; reflexivity|]. split; [exact (S2 _ _ G1)|exact G0].
    + destruct (I2 v Iv) as (l' & o' & -> & Io & G' & N'). exists l', o'.
      split; [reflexivity|]. split; [right; exact Io|]. split; [exact G'|].
      destruct (Pos.eq_dec l' l) as [->|Hne]; [exact G0|]. rewrite <- (Go _ Hne). exact N'.
Qed.

(** ** 2. List helpers *)

Lemma inth_nth_error : forall (A : Type) i (l : list A), inth i l = nth_error l i.
Proof. intros A i; induction i as [|i IH]; intros [|x l]; cbn; auto. Qed.

Lemma In_inth : forall (A : Type) i (l : list A) x, inth i l = Some x -> In x l.
Proof. intros A i l x E. rewrite inth_nth_error in E. exact (nth_error_In _ _ E). Qed.

Lemma In_idrop : forall (A : Type) n (l l' : list A) x, idrop n l = Some l' -> In x l' -> In x l.
Proof.
  intros A n; induction n as [|n IH]; intros l l' x E I; cbn in E; [injection E as <-; exact I|].
  destruct l as [|y l]; [discriminate|]. right; eapply IH; eauto.
Qed.

Lemma In_itake : forall (A : Type) n (l l' : list A) x, itake n l = Some l' -> In x l' -> In x l.
Proof.
  intros A n; induction n as [|n IH]; intros l l' x E I; cbn in E; [injection E as <-; destruct I|].
  destruct l as [|y l]; [discriminate|]. destruct (itake n l) as [r|] eqn:Er; [|discriminate].
  injection E as <-. destruct I as [<-|I]; [left; reflexivity|right; eapply IH; eauto].
Qed.

Lemma idrop_spec : forall (A : Type) n (l l' : list A), idrop n l = Some l' -> l = firstn n l ++ l' /\ n <= length l.
Proof.
  intros A n; induction n as [|n IH]; intros l l' E; cbn in E; [injection E as <-; cbn; split; [reflexivity|lia]|].
  destruct l as [|y l]; [discriminate|]. destruct (IH _ _ E) as (E1 & L1). cbn. split; [f_equal; exact E1|lia].
Qed.

Lemma itake_spec : forall (A : Type) n (l l' : list A), itake n l = Some l' -> l' = firstn n l /\ length l' = n.
Proof.
  intros A n; induction n as [|n IH]; intros l l' E; cbn in E; [injection E as <-; split; reflexivity|].
  destruct l as [|y l]; [discriminate|]. destruct (itake n l) as [r|] eqn:Er; [|discriminate].
  injection E as <-. destruct (IH _ _ Er) as (-> & L). cbn. split; [reflexivity|lia].
Qed.

Lemma slot_vals_spec : forall top vs, ILMachine.slot_vals top = Some vs -> top = map Sarg vs.
Proof.
  induction top as [|[x|a b d e] top IH]; intros vs E; cbn in E.
  - injection E as <-. reflexivity.
  - destruct (ILMachine.slot_vals top) as [r|] eqn:E'; [|discriminate]. injection E as <-. cbn. f_equal. auto.
  - discriminate.
Qed.

Lemma stack_args_split : forall stk n vs rest, stack_args stk n = Some vs -> idrop n stk = Some rest ->
  stk = map Sarg vs ++ rest /\ length vs = n.
Proof.
  intros stk n vs rest E1 E2. unfold stack_args in E1. destruct (itake n stk) as [top|] eqn:Et; [|discriminate].
  apply slot_vals_spec in E1. destruct (itake_spec _ _ _ _ Et) as (-> & L).
  destruct (idrop_spec _ _ _ _ E2) as (E & _). rewrite E1 in E. split; [exact E|].
  rewrite <- (length_map Sarg vs), <- E1. exact L.
Qed.

Lemma itake_app : forall (A : Type) (l1 l2 : list A), itake (length l1) (l1 ++ l2) = Some l1.
Proof. intros A l1; induction l1 as [|x l1 IH]; intros l2; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma idrop_app : forall (A : Type) (l1 l2 : list A), idrop (length l1) (l1 ++ l2) = Some l2.
Proof. intros A l1; induction l1 as [|x l1 IH]; intros l2; cbn; [reflexivity|]. apply IH. Qed.

Lemma stack_val_args : forall vs stk r, r < length vs -> stack_val (map Sarg vs ++ stk) r = inth r vs.
Proof.
  induction vs as [|x vs IH]; intros stk r Hr; cbn in Hr; [lia|].
  destruct r as [|r]; [reflexivity|]. unfold stack_val in *. cbn. apply (IH stk r). lia.
Qed.

Fixpoint lreplace {A} (n : nat) (x : A) (l : list A) : list A :=
  match n, l with
  | O, _ :: tl => x :: tl
  | S n', y :: tl => y :: lreplace n' x tl
  | _, nil => nil
  end.

Lemma ireplace_args : forall vs stk r w, r < length vs ->
  ireplace r (Sarg w) (map Sarg vs ++ stk) = Some (map Sarg (lreplace r w vs) ++ stk).
Proof.
  induction vs as [|x vs IH]; intros stk r w Hr; cbn in Hr; [lia|].
  destruct r as [|r]; [reflexivity|]. cbn. rewrite (IH stk r w ltac:(lia)). reflexivity.
Qed.

Lemma In_lreplace : forall (A : Type) r (x : A) l y, In y (lreplace r x l) -> y = x \/ In y l.
Proof.
  intros A r; induction r as [|r IH]; intros x [|z l] y I; cbn in I |- *.
  - destruct I.
  - destruct I as [<-|I]; auto.
  - destruct I.
  - destruct I as [<-|I]; [right; left; reflexivity|]. destruct (IH x l y I); [left|right; right]; auto.
Qed.

Lemma In_rev' : forall (A : Type) (l : list A) x, In x (rev l) <-> In x l.
Proof. intros. symmetry. apply in_rev. Qed.

(** ** 3. IL facts *)

Lemma fvs_shift : forall t d k i, In (k + i) (fvs d t) -> In i (fvs (d + k) t).
Proof.
  induction t using il_ind'; intros d k j Hi; cbn [fvs] in Hi |- *; rewrite ?in_app_iff in *.
  - destruct (Nat.ltb_spec n d); [destruct Hi|]. destruct Hi as [E|[]].
    destruct (Nat.ltb_spec n (d + k)); [lia|]. left. lia.
  - destruct Hi.
  - destruct Hi as [H|H]; [left; auto|right]. replace (S (d + k)) with (S d + k) by lia. auto.
  - destruct Hi as [H|H]; [left; auto|right]. replace (S (d + k)) with (S d + k) by lia. auto.
  - destruct Hi as [H|[H|H]]; [left; auto|right; left; auto|right; right].
    replace (S (d + k)) with (S d + k) by lia. auto.
  - destruct Hi as [H|H]; [left|right]; auto.
  - destruct Hi.
  - rename H into Hpars, H0 into Hbrs. rewrite Forall_forall in Hpars, Hbrs. rewrite !in_flat_map in *.
    destruct Hi as [(x & Hx & H)|[H|[H|(x & Hx & H)]]].
    + left. exists x. split; [exact Hx|]. apply Hpars; auto.
    + right; left. replace (length (ci_pnames ci) + (d + k)) with (length (ci_pnames ci) + d + k) by lia. auto.
    + right; right; left. auto.
    + right; right; right. exists x. split; [exact Hx|].
      replace (length (fst x) + (d + k)) with (length (fst x) + d + k) by lia. apply (proj2 (Hbrs x Hx)). exact H.
  - auto.
  - rename H into Hm. rewrite Forall_forall in Hm. rewrite in_flat_map in *. destruct Hi as (x & Hx & H).
    exists x. split; [exact Hx|]. rewrite in_app_iff in *. destruct (Hm x Hx) as [Ht Hb].
    destruct H as [H|H]; [left; auto|right].
    replace (length mfix + (d + k)) with (length mfix + d + k) by lia. auto.
  - auto.
  - auto.
Qed.

Lemma fvs_nest_body : forall t i, In (nest_arity t + i) (fvs 0 (nest_body t)) -> In i (fvs 0 t).
Proof.
  assert (G : forall t d i, In (nest_arity t + i) (fvs d (nest_body t)) -> In i (fvs d t)).
  { induction t; intros d i H; unfold nest_arity, nest_body in *; cbn [lam_nest] in *;
      try (cbn [Nat.add] in H; exact H).
    destruct (lam_nest t2) as [[n ds] b] eqn:E. cbn [fvs]. apply in_app_iff. right.
    apply (IHt2 (S d) i). apply (fvs_shift b d 1 (n + i)) in H. replace (d + 1) with (S d) in H by lia.
    exact H. }
  intros t i H. apply (G t 0 i H).
Qed.

Lemma atoms_nest_body : forall t g, In g (atoms_of (nest_body t)) -> In g (atoms_of t).
Proof.
  induction t; intros g H; unfold nest_body in *; cbn [lam_nest] in *; try exact H.
  destruct (lam_nest t2) as [[n ds] b] eqn:E. cbn [atoms_of]. apply in_app_iff. right.
  apply IHt2. exact H.
Qed.

Lemma spine_acc_nonempty : forall t acc, acc <> [] -> snd (spine_acc t acc) <> [].
Proof. induction t; intros acc N; cbn; auto. apply IHt1. discriminate. Qed.

Lemma mkIApps_ctor_inj : forall r r' l1 l2, mkIApps (Ictor r) l1 = mkIApps (Ictor r') l2 -> r = r' /\ l1 = l2.
Proof.
  intros r r' l1 l2 E. assert (S : spine (mkIApps (Ictor r) l1) = spine (mkIApps (Ictor r') l2)) by (rewrite E; reflexivity).
  rewrite !spine_mkIApps_head in S by (intros; discriminate). injection S as -> ->. auto.
Qed.

Lemma ih_allocs_nth : forall os h vs h', hfresh h -> ih_allocs h os = (vs, h') ->
  length vs = length os /\
  (forall i l, nth_error vs i = Some (Vblk l) -> ih_get h' l = nth_error os i) /\
  (forall i v, nth_error vs i = Some v -> exists l, v = Vblk l) /\
  (forall l o, ih_get h' l = Some o -> ih_get h l = Some o \/ exists i, nth_error os i = Some o /\ nth_error vs i = Some (Vblk l)).
Proof.
  induction os as [|o os IH]; intros h vs h' Hf E; cbn [ih_allocs] in E.
  - injection E as <- <-. split; [reflexivity|]. split; [intros [|i] l E; discriminate|].
    split; [intros [|i] v E; discriminate|]. intros l o G. left; exact G.
  - destruct (ih_alloc h o) as [l h1] eqn:E1. destruct (ih_allocs h1 os) as [vs1 h2] eqn:E2.
    injection E as <- <-.
    destruct (ih_alloc_spec _ _ _ _ Hf E1) as (G1 & G0 & Go & Hf1 & _).
    destruct (IH _ _ _ Hf1 E2) as (L2 & N2 & B2 & R2).
    pose proof (proj1 (proj2 (ih_allocs_spec _ _ _ _ Hf1 E2))) as S2.
    split; [cbn; rewrite L2; reflexivity|]. split; [|split].
    + intros [|i] l' E; cbn in E |- *.
      * injection E as <-. exact (S2 _ _ G1).
      * exact (N2 i l' E).
    + intros [|i] v E; cbn in E; [injection E as <-; eauto|exact (B2 i v E)].
    + intros l' o' G. destruct (R2 l' o' G) as [G'|(i & Ei & Evi)].
      * destruct (Pos.eq_dec l' l) as [->|Hne].
        -- rewrite G1 in G'. injection G' as <-. right. exists 0. split; reflexivity.
        -- left. rewrite <- (Go _ Hne). exact G'.
      * right. exists (S i). split; assumption.
Qed.
