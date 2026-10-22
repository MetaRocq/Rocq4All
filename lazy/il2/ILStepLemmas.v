(** * ILStepLemmas.v — the facts the per-row simulation uses (M1, agent core)

    Lists and stacks, the heap under allocation and update, the heap
    invariants ([wf_iheap], [globals_ok], [hwf]) under allocation and
    update, the code and stack invariants under heap growth, scoping of
    subterms.  Ported from [model/theories/ILSim.v]/[ILInv.v]. *)

From Stdlib Require Import List Arith PArith Lia Relations.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode ILInv.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. Lists and stacks *)

Lemma inth_nth_error : forall (A : Type) n (l : list A), inth n l = nth_error l n.
Proof. intros A n; induction n; intros [|x l]; cbn; auto. Qed.

Lemma idrop_app : forall (A : Type) (l r : list A), idrop (length l) (l ++ r) = Some r.
Proof. induction l; cbn; auto. Qed.

Lemma itake_app_len : forall (A : Type) (l r : list A), itake (length l) (l ++ r) = Some l.
Proof. induction l; intros; cbn; auto. rewrite IHl; reflexivity. Qed.

Lemma slot_vals_map : forall vs, slot_vals (map Sarg vs) = Some vs.
Proof. induction vs; cbn; auto. rewrite IHvs; reflexivity. Qed.

Lemma stack_args_map : forall vs stk, stack_args (map Sarg vs ++ stk) (length vs) = Some vs.
Proof.
  intros vs stk. unfold stack_args. rewrite <- (length_map Sarg vs), itake_app_len.
  apply slot_vals_map.
Qed.

Lemma idrop_map : forall vs stk, idrop (length vs) (map Sarg vs ++ stk) = Some stk.
Proof. intros. rewrite <- (length_map Sarg vs). apply idrop_app. Qed.

Lemma stack_split : forall n vs stk, n <= length vs ->
  stack_args (map Sarg vs ++ stk) n = Some (firstn n vs) /\
  idrop n (map Sarg vs ++ stk) = Some (map Sarg (skipn n vs) ++ stk).
Proof.
  intros n vs stk Hn.
  assert (Es : map Sarg vs ++ stk = map Sarg (firstn n vs) ++ (map Sarg (skipn n vs) ++ stk)).
  { rewrite app_assoc, <- map_app, firstn_skipn. reflexivity. }
  assert (E : length (firstn n vs) = n) by (rewrite length_firstn; lia).
  rewrite Es. remember (firstn n vs) as v1. rewrite <- E.
  split; [apply stack_args_map|apply idrop_map].
Qed.

Lemma slot_vals_map_inv : forall top vs, slot_vals top = Some vs -> top = map Sarg vs.
Proof.
  induction top as [|[v|? ? ? ?] top IH]; intros vs H; cbn in H.
  - injection H; intros <-; reflexivity.
  - destruct (slot_vals top) as [r|] eqn:E; [|discriminate]. injection H; intros <-.
    cbn; f_equal; apply IH; reflexivity.
  - discriminate.
Qed.

Lemma itake_idrop : forall (A : Type) n (l top rest : list A),
  itake n l = Some top -> idrop n l = Some rest -> l = top ++ rest.
Proof.
  intros A n; induction n as [|n IH]; intros l top rest H1 H2; cbn in *.
  - injection H1; injection H2; intros <- <-; reflexivity.
  - destruct l as [|x l]; [discriminate|].
    destruct (itake n l) as [r|] eqn:E; [|discriminate]. injection H1; intros <-.
    cbn; f_equal; apply IH; assumption.
Qed.

Lemma stack_args_split : forall stk n vs rest,
  stack_args stk n = Some vs -> idrop n stk = Some rest -> stk = map Sarg vs ++ rest.
Proof.
  intros stk n vs rest H1 H2. unfold stack_args in H1.
  destruct (itake n stk) as [top|] eqn:E; [|discriminate].
  rewrite (itake_idrop _ _ _ _ _ E H2). f_equal. apply slot_vals_map_inv; exact H1.
Qed.

Lemma itake_length : forall (A : Type) n (l top : list A), itake n l = Some top -> length top = n.
Proof.
  intros A n; induction n as [|n IH]; intros l top H; cbn in H.
  - injection H; intros <-; reflexivity.
  - destruct l as [|x l]; [discriminate|].
    destruct (itake n l) as [r|] eqn:E; [|discriminate]. injection H; intros <-.
    cbn; f_equal; eapply IH; eauto.
Qed.

Lemma stack_args_length : forall stk n vs, stack_args stk n = Some vs -> length vs = n.
Proof.
  intros stk n vs H. unfold stack_args in H.
  destruct (itake n stk) as [top|] eqn:E; [|discriminate].
  apply slot_vals_map_inv in H. subst. apply itake_length in E. rewrite length_map in E. exact E.
Qed.

Lemma stack_val_map : forall vs stk r v, inth r vs = Some v -> stack_val (map Sarg vs ++ stk) r = Some v.
Proof.
  induction vs as [|x vs IH]; intros stk r v H; [destruct r; discriminate|].
  destruct r; cbn in *; [injection H; intros; subst; reflexivity|].
  unfold stack_val in *. cbn. apply (IH stk) in H. exact H.
Qed.

Lemma skipn_inth : forall (A : Type) (l : list A) n x, inth n l = Some x -> skipn n l = x :: skipn (S n) l.
Proof.
  intros A l; induction l as [|y l IH]; intros n x H; [destruct n; discriminate|].
  destruct n; cbn in *; [injection H; intros; subst; reflexivity|]. apply IH; exact H.
Qed.

Lemma inth_lt : forall (A : Type) (l : list A) n, n < length l -> exists x, inth n l = Some x.
Proof.
  intros A l; induction l as [|y l IH]; intros n H; cbn in H; [lia|].
  destruct n; cbn; [eauto|apply IH; lia].
Qed.

Lemma inth_firstn_none : forall (A : Type) (l : list A) n, inth n (firstn n l) = None.
Proof. intros A l; induction l as [|y l IH]; intros n; destruct n; cbn; auto. Qed.

Lemma inth_app_lt : forall (A : Type) (l1 l2 : list A) n, n < length l1 -> inth n (l1 ++ l2) = inth n l1.
Proof.
  intros A l1; induction l1 as [|x l1 IH]; intros l2 n H; cbn in H; [lia|].
  destruct n; cbn; [reflexivity|apply IH; lia].
Qed.

Lemma ireplace_map : forall vs stk r w, r < length vs ->
  ireplace r (Sarg w) (map Sarg vs ++ stk) = Some (map Sarg (firstn r vs ++ w :: skipn (S r) vs) ++ stk).
Proof.
  induction vs as [|x vs IH]; intros stk r w Hr; cbn in Hr; [lia|].
  destruct r; cbn; [reflexivity|]. rewrite IH by lia. reflexivity.
Qed.

Lemma inth_replaced : forall (A : Type) (l rest : list A) r w,
  r <= length l -> inth r (firstn r l ++ w :: rest) = Some w.
Proof.
  intros A l; induction l as [|x l IH]; intros rest r w Hr; destruct r; cbn in *; auto; [lia|].
  apply IH; lia.
Qed.

Lemma idrop_inth : forall (A : Type) r (l : list A) x t, idrop r l = Some (x :: t) -> inth r l = Some x.
Proof.
  induction r as [|r IH]; intros l x t E; destruct l as [|y l]; cbn in *; try discriminate.
  - injection E; intros; subst; reflexivity.
  - eapply IH; eauto.
Qed.

(** ** 2. The heap *)

Definition hfresh (h : ilheap) : Prop := forall l, (ih_next h <= l)%positive -> ih_get h l = None.

Lemma ih_alloc_get : forall h o l h', hfresh h -> ih_alloc h o = (l, h') ->
  ih_get h' l = Some o /\ ih_get h l = None /\
  (forall l0, l0 <> l -> ih_get h' l0 = ih_get h l0) /\ hfresh h'.
Proof.
  intros h o l h' Hf He. destruct (ih_alloc_inv _ _ _ _ He) as (-> & En & Go & Gn).
  unfold hfresh in *. split; [exact Go|]. split; [apply Hf; lia|].
  split.
  - exact Gn.
  - intros l0 Hle. rewrite En in Hle. rewrite Gn by lia. apply Hf; lia.
Qed.

Lemma ih_alloc_le : forall h o l h', hfresh h -> ih_alloc h o = (l, h') -> heap_le h h'.
Proof.
  intros h o l h' Hf He l0 o0 Hg.
  destruct (ih_alloc_get h o l h' Hf He) as (_ & Hn & Ho & _).
  exists o0; split; [|left; reflexivity].
  rewrite Ho; [assumption|]. intro; subst; congruence.
Qed.

Lemma ih_set_get_eq : forall h l o, ih_get (ih_set h l o) l = Some o.
Proof. intros; apply ih_get_set_eq. Qed.

Lemma ih_set_get_neq : forall h l o l0, l0 <> l -> ih_get (ih_set h l o) l0 = ih_get h l0.
Proof. intros; apply ih_get_set_neq; congruence. Qed.

Lemma ih_set_thunk_le : forall h l tg ov p rho ov',
  ih_get h l = Some (Othunk tg ov p rho) -> heap_le h (ih_set h l (Othunk tg ov' p rho)).
Proof.
  intros h l tg ov p rho ov' Hg l0 o0 Hg0.
  destruct (Pos.eq_dec l l0) as [<-|Hne].
  - rewrite ih_set_get_eq. rewrite Hg in Hg0; injection Hg0; intros <-.
    eexists; split; [reflexivity|right; do 5 eexists; split; reflexivity].
  - rewrite ih_set_get_neq by congruence. exists o0; split; [assumption|left; reflexivity].
Qed.

Lemma hfresh_set : forall h l o, hfresh h -> ih_get h l <> None -> hfresh (ih_set h l o).
Proof.
  intros h l o Hf Hl l0 Hle. rewrite ih_next_set in Hle. destruct (Pos.eq_dec l0 l) as [->|Hne].
  - exfalso. apply Hl. apply Hf. exact Hle.
  - rewrite ih_set_get_neq by exact Hne. apply Hf. exact Hle.
Qed.

Lemma ih_allocs_length : forall os h vs h', ih_allocs h os = (vs, h') -> length vs = length os.
Proof.
  induction os as [|o os IH]; intros h vs h' E; cbn [ih_allocs] in E.
  - injection E; intros; subst; reflexivity.
  - destruct (ih_alloc h o) as [l h1]. destruct (ih_allocs h1 os) as [vs1 h2] eqn:E2.
    injection E; intros; subst. cbn. f_equal. eapply IH; eauto.
Qed.

Lemma deref_get : forall h v o, deref h v = Some o -> exists l, ih_get h l = Some o.
Proof. intros h [l|l i|] o H; cbn in H; [eauto|eauto|discriminate]. Qed.

(** ** 3. The heap invariants under growth *)

Section Mono.
Variable c : ilconfig.

Lemma fn_nest_mono : forall h h' f t, heap_le h h' -> fn_nest h f t -> fn_nest h' f t.
Proof.
  intros h h' f t Hle [(l & rho & -> & Hg)|(l & i & mfix & rho & d & -> & Hg & Hi & Hb)].
  - left. exists l, rho. split; [reflexivity|]. eapply heap_le_nonthunk; eauto; congruence.
  - right. exists l, i, mfix, rho, d. repeat split; auto. eapply heap_le_nonthunk; eauto; congruence.
Qed.

Lemma ohwf_mono : forall h h' o, heap_le h h' -> ohwf c h o -> ohwf c h' o.
Proof.
  intros h h' o Hle H. destruct o as [t rho|f args skip|mfix rho|tg ov p rho|r pars prho fs|na vA vB|a args];
    cbn in *; auto.
  - destruct H as [(Hs & l & t & rho & -> & Hg & Hl)|(l & i & mfix & rho & d & -> & Hg & Hi & Hl)].
    + left. split; [exact Hs|]. exists l, t, rho. repeat split; auto.
      eapply heap_le_nonthunk; eauto; congruence.
    + right. exists l, i, mfix, rho, d. repeat split; auto. eapply heap_le_nonthunk; eauto; congruence.
  - destruct H as (l & t & rho & -> & Hg). exists l, t, rho. split; [reflexivity|].
    eapply heap_le_nonthunk; eauto; congruence.
  - destruct a; auto. destruct H as (lf & f & args0 & -> & Hg). exists lf, f, args0. split; [reflexivity|].
    eapply heap_le_nonthunk; eauto; congruence.
Qed.

Lemma wfc_code_ok : forall h k fn rho, wfc c (length rho) k -> code_ok c h k fn rho.
Proof.
  intros h k fn rho H. unfold code_ok. destruct k as [|op k]; [exact H|].
  destruct op; try exact H; inversion H.
Qed.

Lemma code_ok_mono : forall h h' code fn rho, heap_le h h' -> code_ok c h code fn rho -> code_ok c h' code fn rho.
Proof.
  intros h h' code fn rho Hle H. destruct code as [|op k]; [exact H|].
  destruct op; cbn in *; try exact H.
  - destruct H as (H1 & H2); split; [eapply fn_nest_mono; eauto|exact H2].
  - destruct H as (H1 & (l & j & mfix & rho0 & d & -> & Hg & Hi & Hr) & H3).
    split; [eapply fn_nest_mono; eauto|]. split; [|exact H3].
    exists l, j, mfix, rho0, d. repeat split; auto. eapply heap_le_nonthunk; eauto; congruence.
Qed.

Lemma regrab_frame_mono : forall h h' code f e n, heap_le h h' ->
  regrab_frame c h code f e n -> regrab_frame c h' code f e n.
Proof. intros h h' code f e n Hle (H1 & H2); split; [exact H1|eapply code_ok_mono; eauto]. Qed.

Lemma stack_ok_mono : forall h h' stk, heap_le h h' -> stack_ok c h stk -> stack_ok c h' stk.
Proof.
  intros h h' stk0 Hle.
  assert (G : forall n stk, length stk <= n -> stack_ok c h stk -> stack_ok c h' stk).
  { induction n as [|n IH]; intros stk Hl Hs.
    - destruct stk; [exact I|cbn in Hl; lia].
    - destruct stk as [|[v|code f e k] tl]; [exact I| |].
      + cbn in *. apply IH; [lia|exact Hs].
      + cbn in Hl. cbn in Hs |- *.
        destruct Hs as [(H1 & H2)|(H1 & H2 & H3 & [H4|H4])].
        * left; split; [exact H1|apply IH; [lia|exact H2]].
        * right; repeat split; auto. left; apply IH; [lia|exact H4].
        * right; repeat split; auto. right.
          destruct tl as [|[v|code' f' e' n'] tl']; try contradiction.
          destruct H4 as (H4 & H5 & H6). split; [eapply regrab_frame_mono; eauto|split; [exact H5|]].
          apply IH; [cbn in Hl; lia|exact H6]. }
  intros Hs. eapply G; [apply le_n|exact Hs].
Qed.

Lemma below_upd_mono : forall h h' w stk, heap_le h h' -> below_upd c h w stk -> below_upd c h' w stk.
Proof.
  intros h h' w stk Hle [H|H]; [left; eapply stack_ok_mono; eauto|right].
  destruct stk as [|[v|code' f' e' n'] tl']; try contradiction.
  destruct H as (H1 & H2 & H3). split; [eapply regrab_frame_mono; eauto|split; [exact H2|]].
  eapply stack_ok_mono; eauto.
Qed.

Lemma stack_ok_args : forall h vs tl, stack_ok c h (map Sarg vs ++ tl) <-> stack_ok c h tl.
Proof. intros h vs tl; induction vs; cbn; tauto. Qed.

End Mono.

Section HeapInv.
Variables (F : flags) (c : ilconfig) (glob : gidx -> il).

Definition hinv (h : ilheap) : Prop := wf_iheap F c glob h /\ globals_ok F c glob h /\ hwf c h.

(** The objects the machine allocates: scoped, not a global thunk, not an
    evaluated thunk, and a skip-pap only with its [skip_ok]. *)
Definition new_ok (h' : ilheap) (o : ilobj) : Prop :=
  ohwf c h' o /\ (forall tg ov p rho, o = Othunk tg ov p rho -> tg = None /\ ov = None) /\
  (forall f args, o = Opap f args true ->
     skip_ok h' f args /\ (skip_full h' f args -> f_fix F = true /\ f_beta F = true)).

(** A skip-pap's [skip_full] in a grown heap is its [skip_full] in the old one. *)
Lemma skip_full_back : forall h h' lp f args, hwf c h -> heap_le h h' -> ih_get h lp = Some (Opap f args true) ->
  skip_full h' f args -> skip_full h f args.
Proof.
  intros h h' lp f args Hh Hle Hp (l & i & mfix & rho & d & -> & Hg & Hi & Hr & Ha).
  pose proof (Hh _ _ Hp) as Ho. cbn in Ho.
  destruct Ho as [(_ & l0 & t0 & rho0 & E & _)|(l0 & i0 & mfix0 & rho0 & d0 & E & Hg0 & _)]; [discriminate|].
  injection E as <- <-. rewrite (heap_le_nonthunk _ _ _ _ Hle Hg0 ltac:(intros; discriminate)) in Hg.
  injection Hg as <- <-. exists l, i, mfix0, rho0, d. auto.
Qed.

Lemma hinv_alloc : forall h o l h', hinv h -> ih_alloc h o = (l, h') -> new_ok h' o ->
  hinv h' /\ heap_le h h' /\ ih_get h' l = Some o /\ ih_get h l = None /\
  (forall l0, l0 <> l -> ih_get h' l0 = ih_get h l0).
Proof.
  intros h o l h' (Hw & Hg & Hh) Ea (Ho & Ht & Hs).
  destruct (ih_alloc_get h o l h' (wfh_fresh _ _ _ _ Hw) Ea) as (Hl & Hn & Hne & Hf).
  pose proof (ih_alloc_le h o l h' (wfh_fresh _ _ _ _ Hw) Ea) as Hle.
  split; [|split; [exact Hle|split; [exact Hl|split; [exact Hn|exact Hne]]]].
  split; [|split].
  - constructor.
    + exact Hf.
    + intros l0 tg v p rho Hg0. destruct (Pos.eq_dec l0 l) as [->|Hne0].
      * rewrite Hl in Hg0; injection Hg0; intros; subst. destruct (Ht _ _ _ _ eq_refl); discriminate.
      * rewrite Hne in Hg0 by assumption.
        destruct (wfh_ev _ _ _ _ Hw _ _ _ _ _ Hg0) as (Tl & tv & H1 & H2 & H3).
        exists Tl, tv; repeat split; auto; eapply dval_mono1; eauto.
    + intros l0 f args Hg0. destruct (Pos.eq_dec l0 l) as [->|Hne0].
      * rewrite Hl in Hg0; injection Hg0; intros; subst. eapply Hs; reflexivity.
      * rewrite Hne in Hg0 by assumption. destruct (wfh_skip _ _ _ _ Hw _ _ _ Hg0) as [Hs0 Hf0].
        split; [eapply skip_ok_mono; eassumption|]. intros Hsf. apply Hf0. eapply skip_full_back; eauto.
  - constructor.
    + exact (gl_slot _ _ _ _ Hg).
    + intros g l0 Hs0. destruct (gl_obj _ _ _ _ Hg g l0 Hs0) as [(Hd & ov & p & E & Ep)|(Hd & E)].
      * left. split; [exact Hd|]. exists ov, p. split; [|exact Ep].
        rewrite Hne; [exact E|]. intros ->. congruence.
      * right. split; [exact Hd|]. rewrite Hne; [exact E|]. intros ->. congruence.
    + exact (gl_inj _ _ _ _ Hg).
    + intros l0 g ov p rho Hg0. destruct (Pos.eq_dec l0 l) as [->|Hne0].
      * rewrite Hl in Hg0; injection Hg0; intros; subst. destruct (Ht _ _ _ _ eq_refl); discriminate.
      * rewrite Hne in Hg0 by assumption. eapply gl_tag; eauto.
  - intros l0 o0 Hg0. destruct (Pos.eq_dec l0 l) as [->|Hne0].
    + rewrite Hl in Hg0; injection Hg0; intros <-; exact Ho.
    + rewrite Hne in Hg0 by assumption. eapply ohwf_mono; eauto.
Qed.

(** The update of a thunk's value field, with the soundness fact. *)
Lemma hinv_update : forall h l tg ov p rho v,
  hinv h -> ih_get h l = Some (Othunk tg ov p rho) ->
  (exists Tl tv, dval h (Vblk l) Tl /\ dval h v tv /\ ired (rdc c) glob F Tl tv) ->
  hinv (ih_set h l (Othunk tg (Some v) p rho)) /\ heap_le h (ih_set h l (Othunk tg (Some v) p rho)).
Proof.
  intros h l tg ov p rho v (Hw & Hg & Hh) Hl (Tl & tv & H1 & H2 & H3).
  set (h' := ih_set h l (Othunk tg (Some v) p rho)).
  pose proof (ih_set_thunk_le h l tg ov p rho (Some v) Hl) as Hle. fold h' in Hle.
  assert (Hne : forall l0, l0 <> l -> ih_get h' l0 = ih_get h l0) by (intros; apply ih_set_get_neq; assumption).
  assert (Hl' : ih_get h' l = Some (Othunk tg (Some v) p rho)) by apply ih_set_get_eq.
  split; [|exact Hle]. split; [|split].
  - constructor.
    + apply hfresh_set; [exact (wfh_fresh _ _ _ _ Hw)|congruence].
    + intros l0 tg0 v0 p0 rho0 Hg0. destruct (Pos.eq_dec l0 l) as [->|Hn].
      * rewrite Hl' in Hg0. injection Hg0; intros; subst.
        exists Tl, tv; repeat split; auto; eapply dval_mono1; eauto.
      * rewrite Hne in Hg0 by assumption.
        destruct (wfh_ev _ _ _ _ Hw _ _ _ _ _ Hg0) as (Tl0 & tv0 & G1 & G2 & G3).
        exists Tl0, tv0; repeat split; auto; eapply dval_mono1; eauto.
    + intros l0 f args Hg0. destruct (Pos.eq_dec l0 l) as [->|Hn].
      * rewrite Hl' in Hg0. discriminate.
      * rewrite Hne in Hg0 by assumption. destruct (wfh_skip _ _ _ _ Hw _ _ _ Hg0) as [Hs0 Hf0].
        split; [eapply skip_ok_mono; eassumption|]. intros Hsf. apply Hf0. eapply skip_full_back; eauto.
  - constructor.
    + exact (gl_slot _ _ _ _ Hg).
    + intros g l0 Hs0. destruct (gl_obj _ _ _ _ Hg g l0 Hs0) as [(Hd & ov0 & p0 & E & Ep)|(Hd & E)].
      * left. split; [exact Hd|]. destruct (Pos.eq_dec l0 l) as [->|Hn].
        -- rewrite Hl in E. injection E; intros; subst. exists (Some v), p0. split; [exact Hl'|exact Ep].
        -- exists ov0, p0. rewrite Hne by exact Hn. split; [exact E|exact Ep].
      * right. split; [exact Hd|]. destruct (Pos.eq_dec l0 l) as [->|Hn].
        -- rewrite Hl in E. discriminate.
        -- rewrite Hne by exact Hn. exact E.
    + exact (gl_inj _ _ _ _ Hg).
    + intros l0 g ov0 p0 rho0 Hg0. destruct (Pos.eq_dec l0 l) as [->|Hn].
      * rewrite Hl' in Hg0. injection Hg0; intros; subst. eapply gl_tag; eauto.
      * rewrite Hne in Hg0 by assumption. eapply gl_tag; eauto.
  - intros l0 o0 Hg0. destruct (Pos.eq_dec l0 l) as [->|Hn].
    + rewrite Hl' in Hg0. injection Hg0; intros <-. cbn. exact (Hh _ _ Hl).
    + rewrite Hne in Hg0 by assumption. eapply ohwf_mono; eauto.
Qed.

End HeapInv.

(** ** 4. Readings: spines and λ-nests *)

Lemma spine_acc_props : forall t acc h args, spine_acc t acc = (h, args) ->
  (forall f a, h <> Iapp f a) /\ mkIApps h args = mkIApps t acc.
Proof.
  induction t; intros acc h args E; cbn in E; try (injection E; intros <- <-; split; [intros ? ? ?; discriminate|reflexivity]).
  destruct (IHt1 _ _ _ E) as [H1 H2]. split; [exact H1|]. rewrite H2. reflexivity.
Qed.

Lemma spine_acc_nonnil : forall t acc h args, spine_acc t acc = (h, args) -> acc <> [] -> args <> [].
Proof.
  induction t; intros acc h args E Hacc; cbn in E; try (injection E; intros <- <-; exact Hacc).
  eapply IHt1; [exact E|discriminate].
Qed.

Lemma spine_app : forall f a h args, spine (Iapp f a) = (h, args) ->
  (forall f a, h <> Iapp f a) /\ Iapp f a = mkIApps h args /\ args <> [].
Proof.
  intros f a h args E. unfold spine in E. cbn in E.
  destruct (spine_acc_props _ _ _ _ E) as [H1 H2]. split; [exact H1|]. split; [rewrite H2; reflexivity|].
  eapply spine_acc_nonnil; [exact E|discriminate].
Qed.

Lemma nest_arity_lam : forall na A b, nest_arity (Ilam na A b) = S (nest_arity b).
Proof. intros. unfold nest_arity. cbn. destruct (lam_nest b) as [[n ds] body]. reflexivity. Qed.

Lemma nest_body_lam : forall na A b, nest_body (Ilam na A b) = nest_body b.
Proof. intros. unfold nest_body. cbn. destruct (lam_nest b) as [[n ds] body]. reflexivity. Qed.

Lemma nest_nonlam : forall t, is_lam t = false -> nest_arity t = 0 /\ nest_body t = t.
Proof. intros t H. destruct t; try discriminate; split; reflexivity. Qed.

Lemma is_lam_arity : forall t, is_lam t = true <-> nest_arity t <> 0.
Proof.
  intros t. destruct t; cbn; try (split; [discriminate|intros H; exfalso; apply H; reflexivity]).
  rewrite nest_arity_lam. split; [discriminate|reflexivity].
Qed.

(** ** 5. Scoping of subterms ([cwf]) *)

Lemma forallb_flat_map {A B} (f : B -> bool) (g : A -> list B) : forall l,
  forallb f (flat_map g l) = forallb (fun x => forallb f (g x)) l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|]. rewrite forallb_app, IH. reflexivity. Qed.

Section Scope.
Variable c : ilconfig.

Lemma cwf_split : forall n t, cwf c n t <->
  iclosed n t = true /\ ifix_ok t = true /\ forallb (fun g => Nat.ltb (gidx_to_nat g) (ng c)) (atoms_of t) = true.
Proof.
  intros n t. unfold cwf, iscoped.
  rewrite (forallb_ext (fun g => gidx_ltb g (gidx_of_nat (ng c))) (fun g => Nat.ltb (gidx_to_nat g) (ng c)))
    by (intros; apply gidx_ltb_of_nat).
  rewrite !Bool.andb_true_iff. tauto.
Qed.

Ltac cwf_parts H := apply cwf_split in H; cbn [iclosed ifix_ok atoms_of] in H; unfold fix_hdr_ok in H;
  rewrite ?forallb_app, ?Bool.andb_true_iff in H.
Ltac cwf_goal := apply cwf_split; cbn [iclosed ifix_ok atoms_of]; unfold fix_hdr_ok; rewrite ?forallb_app, ?Bool.andb_true_iff.

Lemma cwf_prod : forall n na A B, cwf c n (Iprod na A B) -> cwf c n (Ilam na A B) /\ cwf c n A.
Proof. intros n na A B H. cwf_parts H. split; cwf_goal; tauto. Qed.

Lemma cwf_let : forall n na d A b, cwf c n (Ilet na d A b) -> cwf c n d /\ cwf c n A /\ cwf c (S n) b.
Proof. intros n na d A b H. cwf_parts H. split; [|split]; cwf_goal; tauto. Qed.

Lemma cwf_mkIApps : forall n f args, cwf c n (mkIApps f args) <-> cwf c n f /\ Forall (cwf c n) args.
Proof.
  intros n f args; revert f; induction args as [|a args IH]; intros f; cbn.
  - split; [intros H; split; [exact H|constructor]|tauto].
  - rewrite IH. rewrite Forall_cons_iff. unfold cwf, iscoped. cbn [iclosed ifix_ok atoms_of].
    rewrite ?forallb_app, ?Bool.andb_true_iff. tauto.
Qed.

Lemma cwf_proj : forall n p t, cwf c n (Iproj p t) -> cwf c n t.
Proof. intros n p t H. cwf_parts H. cwf_goal. tauto. Qed.

Lemma cwf_thunk : forall n p, cwf c n (Ithunk p) -> cwf c n p.
Proof. intros n p H. cwf_parts H. cwf_goal. tauto. Qed.

Lemma cwf_force : forall n p, cwf c n (Iforce p) -> cwf c n p.
Proof. intros n p H. cwf_parts H. cwf_goal. tauto. Qed.

Lemma cwf_rel : forall n i, cwf c n (Irel i) -> i < n.
Proof. intros n i H. cwf_parts H. apply Nat.ltb_lt. tauto. Qed.

Lemma cwf_atom : forall n g, cwf c n (Iatom g) -> gidx_to_nat g < ng c.
Proof. intros n g H. cwf_parts H. destruct H as (_ & _ & H). cbn [forallb] in H. rewrite Bool.andb_true_r in H. apply Nat.ltb_lt. exact H. Qed.

Lemma cwf_fix_idx : forall n mfix i, cwf c n (Ifix mfix i) -> i < length mfix.
Proof. intros n mfix i H. cwf_parts H. apply Nat.ltb_lt. tauto. Qed.

Lemma cwf_fix_any : forall n mfix i j, cwf c n (Ifix mfix i) -> j < length mfix -> cwf c n (Ifix mfix j).
Proof.
  intros n mfix i j H Hj. cwf_parts H. cwf_goal. apply Nat.ltb_lt in Hj. tauto.
Qed.

Lemma cwf_fix_body : forall n mfix i j d, cwf c n (Ifix mfix i) -> nth_error mfix j = Some d ->
  cwf c (length mfix + n) (fd_body d).
Proof.
  intros n mfix i j d H E. apply nth_error_In in E. cwf_parts H. destruct H as (H1 & (_ & H2) & H3).
  rewrite forallb_forall in H1, H2. rewrite forallb_flat_map in H3.
  rewrite forallb_forall in H3.
  specialize (H1 d E). specialize (H2 d E). specialize (H3 d E).
  destruct d as [[[na ty] ra] b]. cbn in *. rewrite ?forallb_app, ?Bool.andb_true_iff in *. cwf_goal. tauto.
Qed.

Lemma cwf_case_scr : forall n ci pars pr t brs, cwf c n (Icase ci pars pr t brs) ->
  cwf c n t /\ cwf c n (Icase ci pars pr (Ictor gidx_first) brs).
Proof. intros n ci pars pr t brs H. cwf_parts H. split; cwf_goal; cbn; tauto. Qed.

Lemma cwf_nest : forall t n, cwf c n t -> cwf c (nest_arity t + n) (nest_body t).
Proof.
  induction t; intros m H; try (exact H).
  rewrite nest_arity_lam, nest_body_lam. cwf_parts H.
  replace (S (nest_arity t2) + m) with (nest_arity t2 + S m) by lia. apply IHt2. cwf_goal. tauto.
Qed.

Lemma cwf_nest_lam : forall t n, cwf c n t -> cwf c (nest_arity t + n) (nest_body t) /\ cwf c n t.
Proof. intros t n H. split; [apply cwf_nest; exact H|exact H]. Qed.

(** The branch of a [SWITCH] and its prologue. *)
Lemma cwf_branch : forall n ci pars pr brs j ctx b, cwf c n (Icase ci pars pr (Ictor gidx_first) brs) ->
  nth_error brs j = Some (ctx, b) ->
  cwf c n (Icase ci pars (Ictor gidx_first) (Ictor gidx_first) [(ctx, Ictor gidx_first)]) /\ cwf c (length ctx + n) b.
Proof.
  intros n ci pars pr brs j ctx b H E. apply nth_error_In in E. cwf_parts H.
  destruct H as ((((Hp & Hr) & Hc) & Hb) & (((Fp & Fr) & Fc) & Fb) & Ap & Ar & Ac & Ab).
  rewrite forallb_forall in Hb, Fb. specialize (Hb _ E). specialize (Fb _ E).
  rewrite forallb_flat_map in Ab. rewrite forallb_forall in Ab. specialize (Ab _ E).
  cbn [fst snd] in Hb, Fb, Ab. apply andb_prop in Hb as [Hb1 Hb2]. apply andb_prop in Fb as [Fb1 Fb2].
  rewrite forallb_app in Ab. apply andb_prop in Ab as [Ab1 Ab2].
  split; cwf_goal; cbn [forallb fst snd flat_map app];
    rewrite ?Bool.andb_true_r, ?app_nil_r, ?forallb_app, ?Bool.andb_true_iff; tauto.
Qed.

Lemma cwf_bindfields_pars : forall n ci pars ctx, cwf c n (Icase ci pars (Ictor gidx_first) (Ictor gidx_first) [(ctx, Ictor gidx_first)]) ->
  Forall (cwf c n) pars.
Proof.
  intros n ci pars ctx H. cwf_parts H.
  destruct H as ((((Hp & _) & _) & _) & (((Fp & _) & _) & _) & Ap & _).
  rewrite forallb_forall in Hp, Fp. rewrite forallb_flat_map, forallb_forall in Ap.
  apply Forall_forall. intros x Hx. cwf_goal. auto.
Qed.

End Scope.


(** ** 6. [expand] keeps the code scoped *)

Lemma Forall_firstn_ {A} (P : A -> Prop) : forall n l, Forall P l -> Forall P (firstn n l).
Proof.
  intros n l H. rewrite Forall_forall in *. intros x Hx. apply H. rewrite <- (firstn_skipn n l).
  apply in_or_app. left. exact Hx.
Qed.

Lemma Forall_skipn_ {A} (P : A -> Prop) : forall n l, Forall P l -> Forall P (skipn n l).
Proof.
  intros n l H. rewrite Forall_forall in *. intros x Hx. apply H. rewrite <- (firstn_skipn n l).
  apply in_or_app. right. exact Hx.
Qed.

Section Wfc.
Variable c : ilconfig.

Lemma wfc_args_code : forall n args K, wfc c n K -> Forall (cwf c n) args -> wfc c n (args_code args K).
Proof.
  intros n args; induction args as [|a args IH]; intros K HK Ha; cbn; [exact HK|].
  inversion Ha as [|? ? Ha1 Ha2]; subst.
  destruct args as [|b args'].
  - constructor; assumption.
  - apply IH; [|exact Ha2]. constructor. constructor; assumption.
Qed.

Lemma wfc_expand : forall mr n u k, wfc c n (OPeval u :: k) -> wfc c n (expand mr u k).
Proof.
  intros mr n u k H. inversion H as [| ? ? ? Hu Hk | | | | | | | | | | | | | | | | | | | | | | |]; subst.
  destruct u as [i|g|na A B|na A b|na d A b|f a|r|ci pars pr t brs|p t|mfix i|p|p]; cbn [expand].
  - constructor; [apply (cwf_rel c) in Hu; exact Hu|exact Hk].
  - constructor; [apply (cwf_atom c) in Hu; exact Hu|exact Hk].
  - destruct (cwf_prod c _ _ _ _ Hu) as [H1 H2].
    constructor; [reflexivity|exact H1|]. constructor. constructor; [exact H2|]. constructor. exact Hk.
  - constructor; [reflexivity|exact Hu|exact Hk].
  - destruct (cwf_let c _ _ _ _ _ Hu) as (H1 & H2 & H3).
    constructor; [exact H1|]. constructor; [exact H2|]. constructor; [exact H3|].
    constructor; [lia|]. replace (S n - 1) with n by lia. exact Hk.
  - destruct (spine (Iapp f a)) as [h args] eqn:Es.
    destruct (spine_app _ _ _ _ Es) as (_ & E & _). rewrite E in Hu.
    apply (cwf_mkIApps c) in Hu as [Hh Ha].
    assert (Happ : wfc c n (app_code h args k)).
    { unfold app_code. destruct (il_tailcall k); [|destruct (Nat.leb (length args) 4)].
      - apply wfc_args_code; [|exact Ha]. constructor. constructor; [exact Hh|]. constructor.
      - apply wfc_args_code; [|exact Ha]. constructor. constructor; [exact Hh|]. constructor. exact Hk.
      - constructor; [exact Hk|]. apply wfc_args_code; [|exact Ha]. constructor. constructor; [exact Hh|].
        constructor. }
    destruct h; try exact Happ.
    destruct (Nat.eqb _ _); [|exact Happ].
    unfold block_code. destruct (skipn _ args) eqn:Esk.
    + apply wfc_makeblock; [|exact Hk]. apply Forall_firstn_. exact Ha.
    + rewrite <- Esk. apply wfc_args_code; [|apply Forall_skipn_; exact Ha].
      apply wfc_makeblock; [apply Forall_firstn_; exact Ha|exact Hk].
  - destruct (Nat.eqb _ 0); [apply wfc_makeblock; auto|apply wfc_ctor; auto].
  - destruct (cwf_case_scr c _ _ _ _ _ _ Hu) as [H1 H2].
    destruct (il_tailcall k).
    + constructor; [exact H1|]. constructor; [exact H2|exact Hk].
    + constructor; [exact H1|]. constructor; [exact Hk|]. constructor; [exact H2|]. constructor.
  - constructor; [exact (cwf_proj c _ _ _ Hu)|]. constructor. exact Hk.
  - constructor; [exact Hu|exact Hk].
  - constructor; [exact (cwf_thunk c _ _ Hu)|exact Hk].
  - constructor; [exact (cwf_force c _ _ Hu)|]. constructor. exact Hk.
Qed.

End Wfc.

(** ** 7. Inversions of the value decoding by heap object *)

Ltac dv_inv Hd Hg :=
  inversion Hd; subst;
  repeat match goal with H : ih_get _ _ = Some _ |- _ => rewrite Hg in H; injection H; intros; subst; clear H end;
  try discriminate.

Lemma dval_clos_inv : forall h l t rho tf, ih_get h l = Some (Oclos t rho) -> dval h (Vblk l) tf ->
  exists es, tf = dsubst es 0 t /\ dvals h rho es /\ iclosed (length rho) t = true /\ is_lam t = true.
Proof.
  intros h l t rho tf Hg Hd. inversion Hd; subst; rewrite Hg in *; try discriminate.
  match goal with E : Some _ = Some _ |- _ => injection E; intros; subst end. eauto.
Qed.

Lemma dval_pap_inv : forall h l f args skip t, ih_get h l = Some (Opap f args skip) -> dval h (Vblk l) t ->
  exists tf ts, t = mkIApps tf ts /\ dval h f tf /\ dvals h args ts /\ (skip = true -> skip_full h f args).
Proof.
  intros h l f args skip t Hg Hd. inversion Hd; subst; rewrite Hg in *; try discriminate.
  match goal with E : Some _ = Some _ |- _ => injection E; intros; subst end. eauto 6.
Qed.

Lemma dval_fix_inv : forall h l i mfix rho t, ih_get h l = Some (Ofix mfix rho) -> dval h (Vfixc l i) t ->
  exists es, t = dsubst es 0 (Ifix mfix i) /\ i < length mfix /\ dvals h rho es /\ iclosed (length rho) (Ifix mfix i) = true.
Proof.
  intros h l i mfix rho t Hg Hd. inversion Hd; subst; rewrite Hg in *; try discriminate.
  match goal with E : Some _ = Some _ |- _ => injection E; intros; subst end. eauto.
Qed.

Lemma dval_vfixc_inv : forall h l i t, dval h (Vfixc l i) t ->
  exists mfix rho es, ih_get h l = Some (Ofix mfix rho) /\ t = dsubst es 0 (Ifix mfix i) /\ i < length mfix /\
                      dvals h rho es /\ iclosed (length rho) (Ifix mfix i) = true.
Proof. intros h l i t Hd. inversion Hd; subst. eauto 10. Qed.

Lemma dval_thunk_inv : forall h l ov p rho t, ih_get h l = Some (Othunk None ov p rho) -> dval h (Vblk l) t ->
  exists es, t = dsubst es 0 p /\ dvals h rho es /\ iclosed (length rho) p = true.
Proof.
  intros h l ov p rho t Hg Hd. inversion Hd; subst; rewrite Hg in *; try discriminate.
  match goal with E : Some _ = Some _ |- _ => injection E; intros; subst end. eauto.
Qed.

Lemma dval_gthunk_inv : forall h l g ov p rho t, ih_get h l = Some (Othunk (Some g) ov p rho) -> dval h (Vblk l) t ->
  t = Iatom g.
Proof.
  intros h l g ov p rho t Hg Hd. inversion Hd; subst; rewrite Hg in *; try discriminate.
  match goal with E : Some _ = Some _ |- _ => injection E; intros; subst end. reflexivity.
Qed.

Lemma dval_blk_inv : forall h l r pars prho fs t, ih_get h l = Some (Oblock r pars prho fs) -> dval h (Vblk l) t ->
  exists es ts, t = mkIApps (Ictor r) (map (dsubst es 0) pars ++ ts) /\ dvals h prho es /\
    forallb (iclosed (length prho)) pars = true /\ dvals h fs ts.
Proof.
  intros h l r pars prho fs t Hg Hd. inversion Hd; subst; rewrite Hg in *; try discriminate.
  match goal with E : Some _ = Some _ |- _ => injection E; intros; subst end. eauto 6.
Qed.

Lemma dval_prod_inv : forall h l na vA vB t, ih_get h l = Some (Oprod na vA vB) -> dval h (Vblk l) t ->
  exists tA na' A' B', t = Iprod na tA B' /\ dval h vA tA /\ dval h vB (Ilam na' A' B').
Proof.
  intros h l na vA vB t Hg Hd. inversion Hd; subst; rewrite Hg in *; try discriminate.
  match goal with E : Some _ = Some _ |- _ => injection E; intros; subst end. eauto 7.
Qed.

Lemma dval_accu_inv : forall h l a args t, ih_get h l = Some (Oaccu a args) -> dval h (Vblk l) t ->
  exists ta ts, t = mkIApps ta ts /\ datom h a ta /\ dvals h args ts.
Proof.
  intros h l a args t Hg Hd. inversion Hd; subst; rewrite Hg in *; try discriminate.
  match goal with E : Some _ = Some _ |- _ => injection E; intros; subst end. eauto.
Qed.

Lemma dval_vdummy : forall h t, ~ dval h Vdummy t.
Proof. intros h t H. inversion H. Qed.

(** ** 8. Shapes of continuations and prologues *)

Definition consumer (k : icont) : Prop :=
  match k with
  | OPstop :: _ | OPreturn :: _ | OPjump :: _ | OPunbind _ :: _ | OPletbind _ _ :: _
  | OPpushretaddr _ :: _ | OPswitch _ _ _ _ _ :: _ | OPmakeswitch _ _ _ _ :: _
  | OPproj _ :: _ | OPforce :: _ | OPupdate :: _ | OPpusharg :: _ | OPmakeprod _ :: _
  | OPmakeblock _ _ _ :: _ | OPapplyn _ :: _ | OPapply _ :: _ | OPappterm _ :: _
  | OPgrabrec _ _ :: _ => True
  | _ => False
  end.

Lemma argtail_consumer : forall pend fin, consumer fin -> consumer (argtail pend fin).
Proof. intros [|a l] fin H; cbn; auto. Qed.

Lemma dk_consumer : forall rd glob F h k fn rho stk ea t T, dk rd glob F h k fn rho stk ea t T -> consumer k.
Proof.
  intros rd glob F h k fn rho stk ea t T H; inversion H; subst; cbn; auto;
    apply argtail_consumer; cbn; auto.
Qed.

Lemma prologue_shape : forall h fn code rho, prologue h fn = Some (code, rho) ->
  (exists t, code = OPgrab t false :: OPeval (nest_body t) :: OPreturn :: nil) \/
  code = OPrestart :: nil \/ code = OPaccumulate :: nil \/
  (exists r t, code = OPgrabrec r t :: OPgrab t true :: OPeval (nest_body t) :: OPreturn :: nil).
Proof.
  intros h fn code rho H. unfold prologue in H.
  destruct fn as [l|l i|]; [| |discriminate].
  - destruct (ih_get h l) as [o|]; [|discriminate].
    destruct o; try discriminate; injection H; intros; subst; eauto 6.
  - destruct (ih_get h l) as [o|]; [|discriminate].
    destruct o; try discriminate. destruct (nth_error _ i); [|discriminate].
    injection H; intros; subst; eauto 6.
Qed.

Ltac not_consumer :=
  match goal with
  | H : dk _ _ _ _ ?k _ _ _ _ _ _ |- _ =>
      let C := fresh in pose proof (dk_consumer _ _ _ _ _ _ _ _ _ _ _ H) as C;
      cbn in C; contradiction
  end.

Ltac not_prologue :=
  match goal with
  | H : prologue _ _ = Some (?code, _) |- _ =>
      let P := fresh in
      destruct (prologue_shape _ _ _ _ H) as [(? & P)|[P|[P|(? & ? & P)]]];
      try discriminate P;
      match goal with
      | N : forall t skip k', _ <> _ |- _ => exfalso; eapply N; exact P
      | N : forall u k', _ <> _ |- _ => exfalso; eapply N; exact P
      end
  end.

Lemma argtail_snoc : forall l a k, argtail (l ++ [a]) k = argtail l (OPpusharg :: OPeval a :: k).
Proof. induction l; intros; cbn; [reflexivity|f_equal; f_equal; auto]. Qed.

Lemma args_code_argtail : forall l x k, args_code (l ++ [x]) k = OPeval x :: argtail (List.rev l) k.
Proof.
  induction l as [|a l IH]; intros x k; [reflexivity|].
  change ((a :: l) ++ [x]) with (a :: (l ++ [x])).
  cbn [args_code].
  destruct (l ++ [x]) eqn:E; [apply app_eq_nil in E; destruct E; discriminate|].
  rewrite <- E, IH. cbn. rewrite argtail_snoc. reflexivity.
Qed.

Lemma args_split : forall (l : list il), l <> nil -> exists l' x, l = l' ++ [x].
Proof. intros l Hl. destruct (exists_last Hl) as (l' & x & E). eauto. Qed.

(** ** 9. Continuation helpers *)

Ltac kill_argtail :=
  match goal with
  | E : argtail ?p _ = _ |- _ => destruct p; cbn in E; try discriminate; rename E into Etail
  | E : _ = argtail ?p _ |- _ => symmetry in E; destruct p; cbn in E; try discriminate; rename E into Etail
  end.

Section DK.
Variables (rd : readings) (glob : gidx -> il) (F : flags).

Lemma dret_frame0 : forall h stk t T, dret rd glob F h stk 0 t T ->
  exists code f e n tl, stk = Sframe code f e n :: tl /\ dk rd glob F h code f e tl n t T.
Proof.
  intros h stk t T H. inversion H as [vs ts code f e n tl ea t0 T0 Hl Hv Hk]; subst.
  destruct vs; [|discriminate]. inversion Hv; subst. cbn in Hk.
  cbn. do 5 eexists; split; [reflexivity|exact Hk].
Qed.

Lemma dret_inv : forall h stk ea t T, dret rd glob F h stk ea t T ->
  exists vs ts code f e n tl, stk = map Sarg vs ++ Sframe code f e n :: tl /\
    length vs = ea /\ dvals h vs ts /\ dk rd glob F h code f e tl n (mkIApps t ts) T.
Proof. intros h stk ea t T H; inversion H; subst; do 7 eexists; eauto. Qed.

Lemma dret_zero : forall h code f e n tl t T,
  dk rd glob F h code f e tl n t T -> dret rd glob F h (Sframe code f e n :: tl) 0 t T.
Proof.
  intros. apply (dret_frame rd glob F h nil nil code f e n tl 0 t T); [reflexivity|constructor|].
  cbn; assumption.
Qed.

Lemma dret_push : forall h vs ts code f e n tl t T,
  dvals h vs ts -> dk rd glob F h code f e tl n (mkIApps t ts) T ->
  dret rd glob F h (map Sarg vs ++ Sframe code f e n :: tl) (length vs) t T.
Proof. intros; eapply dret_frame; eauto. Qed.

(** Pushing more arguments on a return. *)
Lemma dret_app : forall h vs ts stk ea t T, dvals h vs ts -> dret rd glob F h stk ea (mkIApps t ts) T ->
  dret rd glob F h (map Sarg vs ++ stk) (length vs + ea) t T.
Proof.
  intros h vs ts stk ea t T Hv Hr. destruct (dret_inv _ _ _ _ _ Hr) as (vs2 & ts2 & code & f & e & n & tl & -> & Hl & Hv2 & Hk).
  rewrite app_assoc, <- map_app. rewrite <- Hl, <- length_app. apply (dret_push _ _ (ts ++ ts2)); [apply dvals_app; assumption|].
  rewrite mkIApps_app. exact Hk.
Qed.

Lemma tailcall_dret : forall k h fn rho stk ea t T,
  il_tailcall k = true -> dk rd glob F h k fn rho stk ea t T -> dret rd glob F h stk ea t T.
Proof.
  induction k as [|op k IH]; intros h fn rho stk ea t T Ht Hk; [discriminate|].
  destruct op; cbn in Ht; try discriminate.
  - inversion Hk; subst; try kill_argtail. eapply IH; eauto.
  - inversion Hk; subst; auto; kill_argtail.
Qed.

Lemma operands_push : forall es p pend t ts,
  operands es (p :: pend) t ts = operands es pend (dsubst es 0 p) (t :: ts).
Proof. intros. unfold operands. cbn. rewrite <- app_assoc. reflexivity. Qed.

Lemma operands_init : forall es l t, operands es (List.rev l) t nil = map (dsubst es 0) l ++ [t].
Proof. intros. unfold operands. rewrite map_rev, rev_involutive. reflexivity. Qed.

Lemma operands_app_init : forall es l f t,
  operands es (List.rev l ++ [f]) t nil = dsubst es 0 f :: map (dsubst es 0) l ++ [t].
Proof.
  intros. unfold operands. rewrite map_app, map_rev, rev_app_distr. cbn. rewrite rev_involutive. reflexivity.
Qed.

End DK.
