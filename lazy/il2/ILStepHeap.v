(** * ILStepHeap.v — what one IL-machine step does to the heap (M1)

    Ported in spirit from [model/theories/ILStepHeap.v]: generic facts on
    the heap operations ([ih_alloc], [ih_allocs], [ih_set], [bind_ctx],
    [ctor_args_from], [ctor_arg]), heap growth ([heap_le]) under freshness,
    and the freshness half of the old [step_evol]: no step creates an
    [Aid] atom ([sh_step_no_new_aid], used by [ILProvenance.step_no_new_aid]).
    The accumulator-shape half moved to M2 (R4 §3). *)

From Stdlib Require Import List Arith PArith Lia.
From MetaRocq.Common Require Import BasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode ILInv.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. Trees and heaps *)

Lemma sh_get_alloc : forall h o l h', ih_alloc h o = (l, h') ->
  l = ih_next h /\ ih_next h' = Pos.succ (ih_next h) /\ ih_get h' l = Some o /\
  forall l', l' <> l -> ih_get h' l' = ih_get h l'.
Proof.
  intros h o l h' E. destruct (ih_alloc_inv _ _ _ _ E) as (-> & En & Go & Gn).
  split; [reflexivity|]. split; [exact En|]. split; [exact Go|]. exact Gn.
Qed.

Lemma sh_get_set : forall h l o l', ih_get (ih_set h l o) l' = if Pos.eqb l l' then Some o else ih_get h l'.
Proof.
  intros h l o l'. apply ih_get_set.
Qed.

Definition sh_fresh (h : ilheap) : Prop := forall l, (ih_next h <= l)%positive -> ih_get h l = None.

Lemma sh_fresh_alloc : forall h o l h', sh_fresh h -> ih_alloc h o = (l, h') -> sh_fresh h'.
Proof.
  intros h o l h' Hf E l' Hl. destruct (sh_get_alloc _ _ _ _ E) as (-> & Hn & _ & Ho).
  rewrite Ho by lia. apply Hf. lia.
Qed.

Lemma sh_fresh_set : forall h l o, sh_fresh h -> ih_get h l <> None -> sh_fresh (ih_set h l o).
Proof.
  intros h l o Hf G l' Hl. rewrite sh_get_set. rewrite ih_next_set in Hl. destruct (Pos.eqb_spec l l') as [<-|].
  - exfalso. apply G, Hf, Hl.
  - apply Hf, Hl.
Qed.

Lemma sh_heap_le_refl : forall h, heap_le h h.
Proof. intros h l o G. exists o. split; [exact G|left; reflexivity]. Qed.

Lemma sh_obj_le_trans : forall o1 o2 o3, obj_le o1 o2 -> obj_le o2 o3 -> obj_le o1 o3.
Proof.
  intros o1 o2 o3 [<-|(tg & ov & ov' & p & rho & -> & ->)] H2; [exact H2|].
  destruct H2 as [<-|(tg2 & ov2 & ov2' & p2 & rho2 & E & ->)]; [right; eauto 10|].
  injection E as <- <- <- <-. right. eauto 10.
Qed.

Lemma sh_heap_le_trans : forall h1 h2 h3, heap_le h1 h2 -> heap_le h2 h3 -> heap_le h1 h3.
Proof.
  intros h1 h2 h3 L1 L2 l o G. destruct (L1 l o G) as (o2 & G2 & O2).
  destruct (L2 l o2 G2) as (o3 & G3 & O3). exists o3. split; [exact G3|eapply sh_obj_le_trans; eauto].
Qed.

Lemma sh_heap_le_alloc : forall h o l h', sh_fresh h -> ih_alloc h o = (l, h') -> heap_le h h'.
Proof.
  intros h o l h' Hf E l0 o0 G. destruct (sh_get_alloc _ _ _ _ E) as (-> & _ & _ & Ho).
  exists o0. split; [|left; reflexivity]. rewrite Ho; [exact G|].
  intros ->. rewrite Hf in G; [discriminate|lia].
Qed.

Lemma sh_heap_le_set : forall h l tg ov ov' p rho, ih_get h l = Some (Othunk tg ov p rho) ->
  heap_le h (ih_set h l (Othunk tg ov' p rho)).
Proof.
  intros h l tg ov ov' p rho G l0 o0 G0. rewrite sh_get_set. destruct (Pos.eqb_spec l l0) as [<-|].
  - rewrite G in G0. injection G0 as <-. eexists; split; [reflexivity|right; eauto 10].
  - exists o0; split; [exact G0|left; reflexivity].
Qed.

(** [heap_le] keeps a non-thunk object as it is. *)
Lemma sh_heap_le_get : forall h h' l o, heap_le h h' -> ih_get h l = Some o ->
  (forall tg ov p rho, o <> Othunk tg ov p rho) -> ih_get h' l = Some o.
Proof.
  intros h h' l o L G N. destruct (L l o G) as (o' & G' & [<-|(tg & ov & ov' & p & rho & -> & _)]); [exact G'|].
  exfalso; eapply N; reflexivity.
Qed.

Lemma sh_heap_le_thunk : forall h h' l tg ov p rho, heap_le h h' -> ih_get h l = Some (Othunk tg ov p rho) ->
  exists ov', ih_get h' l = Some (Othunk tg ov' p rho).
Proof.
  intros h h' l tg ov p rho L G. destruct (L l _ G) as (o' & G' & [<-|(tg1 & ov1 & ov1' & p1 & rho1 & E & ->)]); [eauto|].
  injection E as <- <- <- <-. eauto.
Qed.

(** ** 2. Several allocations *)

Lemma sh_alloc_keep : forall h o l h', ih_alloc h o = (l, h') ->
  forall l0, (l0 < ih_next h)%positive -> ih_get h' l0 = ih_get h l0.
Proof. intros h o l h' E l0 H. destruct (sh_get_alloc _ _ _ _ E) as (-> & _ & _ & Go). apply Go. lia. Qed.

Lemma sh_allocs : forall os h vs h', ih_allocs h os = (vs, h') -> sh_fresh h ->
  sh_fresh h' /\ heap_le h h' /\ length vs = length os /\ (ih_next h <= ih_next h')%positive /\
  (forall l0, (l0 < ih_next h)%positive -> ih_get h' l0 = ih_get h l0) /\
  (Forall2 (fun v o => exists l, v = Vblk l /\ ih_get h' l = Some o /\ ih_get h l = None) vs os) /\
  (forall l o, ih_get h' l = Some o -> ih_get h l = Some o \/ In o os).
Proof.
  induction os as [|o os IH]; intros h vs h' E Hf; cbn [ih_allocs] in E.
  - injection E as <- <-. split; [exact Hf|]. split; [apply sh_heap_le_refl|]. split; [reflexivity|].
    split; [lia|]. split; [auto|]. split; [constructor|]. intros; left; assumption.
  - destruct (ih_alloc h o) as [l h1] eqn:E1. destruct (ih_allocs h1 os) as [vs1 h2] eqn:E2.
    injection E as <- <-.
    pose proof (sh_fresh_alloc _ _ _ _ Hf E1) as Hf1. pose proof (sh_heap_le_alloc _ _ _ _ Hf E1) as L1.
    destruct (sh_get_alloc _ _ _ _ E1) as (-> & Hn & G1 & Go).
    destruct (IH h1 vs1 h2 E2 Hf1) as (Hf' & L2 & Hl & Hnx & Hk & F2 & Hin).
    split; [exact Hf'|]. split; [eapply sh_heap_le_trans; eauto|]. split; [cbn; lia|].
    split; [lia|].
    split; [intros l0 Hl0; rewrite Hk by lia; apply Go; lia|].
    split.
    + constructor.
      * exists (ih_next h). split; [reflexivity|]. split.
        -- rewrite Hk by lia. exact G1.
        -- apply Hf; lia.
      * eapply Forall2_impl; [|exact F2]. intros v o0 (l0 & -> & G & N). exists l0.
        split; [reflexivity|]. split; [exact G|].
        destruct (Pos.eq_dec l0 (ih_next h)) as [->|Hne]; [rewrite G1 in N; discriminate|].
        rewrite <- (Go l0 Hne); exact N.
    + intros l0 o0 G. destruct (Hin l0 o0 G) as [G'|I]; [|right; right; exact I].
      destruct (Pos.eq_dec l0 (ih_next h)) as [->|Hne].
      * rewrite G1 in G'. injection G' as <-. right; left; reflexivity.
      * left. rewrite <- (Go l0 Hne). exact G'.
Qed.

(** ** 3. No step creates an [Aid] atom *)

Definition sh_aid_in (h : ilheap) (g : nat) : Prop :=
  exists l args, ih_get h l = Some (Oaccu (Aid g) args).

(** [h'] has no [Aid] that [h] lacks. *)
Definition sh_hstep (h h' : ilheap) : Prop := forall g, sh_aid_in h' g -> sh_aid_in h g.

Definition sh_noaid (o : ilobj) : Prop := forall g args, o <> Oaccu (Aid g) args.

Lemma sh_hstep_refl : forall h, sh_hstep h h.
Proof. intros h g H; exact H. Qed.

Lemma sh_hs_alloc : forall h h0 o l h1, sh_hstep h h0 -> ih_alloc h0 o = (l, h1) ->
  (sh_noaid o \/ exists g args, o = Oaccu (Aid g) args /\ sh_aid_in h g) -> sh_hstep h h1.
Proof.
  intros h h0 o l h1 H E Ho g (l' & args & G). destruct (sh_get_alloc _ _ _ _ E) as (-> & _ & G1 & Go).
  destruct (Pos.eq_dec l' (ih_next h0)) as [->|Hne].
  - rewrite G1 in G. injection G as Eo; subst o. destruct Ho as [N|(g' & args' & E' & A)].
    + exfalso; eapply N; reflexivity.
    + injection E' as E1 E2; subst; exact A.
  - rewrite Go in G by exact Hne. apply H. exists l', args; exact G.
Qed.

Lemma sh_hs_allocs : forall os h h0 vs h1, sh_hstep h h0 -> ih_allocs h0 os = (vs, h1) ->
  Forall sh_noaid os -> sh_hstep h h1.
Proof.
  induction os as [|o os IH]; intros h h0 vs h1 H E N; cbn [ih_allocs] in E.
  - injection E as <- <-. exact H.
  - destruct (ih_alloc h0 o) as [l h2] eqn:E1. destruct (ih_allocs h2 os) as [vs2 h3] eqn:E2.
    injection E as <- <-. inversion N; subst.
    eapply IH; [|exact E2|assumption]. eapply sh_hs_alloc; [exact H|exact E1|left; assumption].
Qed.

Lemma sh_hs_set : forall h h0 l o, sh_hstep h h0 -> sh_noaid o -> sh_hstep h (ih_set h0 l o).
Proof.
  intros h h0 l o H N g (l' & args & G). rewrite sh_get_set in G. destruct (Pos.eqb l l').
  - injection G as E. exfalso; eapply N; exact E.
  - apply H; exists l', args; exact G.
Qed.

Lemma sh_noaid_thunks : forall ps rho, Forall sh_noaid (map (fun p => Othunk None None p rho) ps).
Proof. intros ps rho. apply Forall_map, Forall_forall. intros p _ g args E; discriminate. Qed.

Lemma sh_hs_bind_ctx : forall ctx h h0 parv rf sv h1, sh_hstep h h0 ->
  bind_ctx h0 parv ctx rf = (sv, h1) -> sh_hstep h h1.
Proof.
  induction ctx as [|[b|] ctx IH]; intros h h0 parv rf sv h1 H E; cbn [bind_ctx] in E.
  - injection E as <- <-. exact H.
  - destruct (bind_ctx h0 parv ctx rf) as [s h2] eqn:E1. destruct (ih_alloc h2 _) as [l h3] eqn:E2.
    injection E as <- <-. eapply sh_hs_alloc; [eapply IH; eauto|exact E2|left; intros ? ? ?; discriminate].
  - destruct rf as [|a rf].
    + injection E as <- <-. exact H.
    + destruct (bind_ctx h0 parv ctx rf) as [s h2] eqn:E1. injection E as <- <-. eapply IH; eauto.
Qed.

Lemma sh_hs_ctor_args_from : forall h h0 n v fs h1, sh_hstep h h0 ->
  ctor_args_from h0 n v = Some (fs, h1) -> sh_hstep h h1.
Proof.
  intros h h0 n v fs h1 H E. unfold ctor_args_from in E.
  destruct (deref h0 v) as [[| | | | r pars prho fs0 | |[] args]|]; try discriminate.
  - destruct (ih_allocs h0 _) as [ths h2] eqn:E1. injection E as <- <-.
    eapply sh_hs_allocs; [exact H|exact E1|apply sh_noaid_thunks].
  - injection E as <- <-. exact H.
Qed.

Lemma sh_hs_ctor_arg : forall h h0 i v w h1, sh_hstep h h0 ->
  ctor_arg h0 i v = Some (w, h1) -> sh_hstep h h1.
Proof.
  intros h h0 i v w h1 H E. unfold ctor_arg in E.
  destruct (deref h0 v) as [[| | | | r pars prho fs0 | |[] args]|]; try discriminate.
  - destruct (nth_error pars i) as [p|].
    + destruct (ih_alloc h0 _) as [l h2] eqn:E1. injection E as <- <-.
      eapply sh_hs_alloc; [exact H|exact E1|left; intros ? ? ?; discriminate].
    + destruct (nth_error fs0 _); [injection E as <- <-; exact H|discriminate].
  - destruct (nth_error args i); [injection E as <- <-; exact H|discriminate].
Qed.

Lemma sh_force_heap : forall s v k s', il_force s v k = Some (IRunning s') -> is_heap s' = is_heap s.
Proof.
  intros s v k s' E. unfold il_force in E.
  destruct (il_read_through _ _ v) as [w|]; [|discriminate].
  destruct (deref _ w) as [[| | |tg [ov|] p rho| | | ]|]; try discriminate;
    injection E as <-; reflexivity.
Qed.

Lemma sh_enter_heap : forall v stk ea h s', ienter v stk ea h = Some (IRunning s') -> is_heap s' = h.
Proof.
  intros v stk ea h s' E. unfold ienter in E. destruct (prologue h v) as [[code rho]|]; [|discriminate].
  injection E as <-. reflexivity.
Qed.

Local Ltac sh_solve :=
  repeat first
  [ discriminate
  | progress cbn [is_heap] in *
  | match goal with
    | H : Some (IRunning _) = Some (IRunning _) |- _ => injection H as <-
    | H : il_force _ _ _ = Some (IRunning ?s') |- sh_hstep _ (is_heap ?s') =>
        rewrite (sh_force_heap _ _ _ _ H); apply sh_hstep_refl
    | H : ienter _ _ _ _ = Some (IRunning ?s') |- sh_hstep _ (is_heap ?s') =>
        rewrite (sh_enter_heap _ _ _ _ _ H); apply sh_hstep_refl
    | |- sh_hstep ?h ?h => apply sh_hstep_refl
    | H : (_, _) = (_, _) |- _ => injection H; intros; subst
    | E : ih_alloc ?h0 _ = (_, ?h1) |- sh_hstep _ ?h1 =>
        eapply (sh_hs_alloc _ h0); [|exact E|left; intros ? ? ?; discriminate]
    | E : ih_allocs ?h0 _ = (_, ?h1) |- sh_hstep _ ?h1 =>
        eapply (sh_hs_allocs _ _ h0); [|exact E|apply sh_noaid_thunks]
    | E : bind_ctx ?h0 _ _ _ = (_, ?h1) |- sh_hstep _ ?h1 =>
        eapply (sh_hs_bind_ctx _ _ h0); [|exact E]
    | E : ctor_args_from ?h0 _ _ = Some (_, ?h1) |- sh_hstep _ ?h1 =>
        eapply (sh_hs_ctor_args_from _ h0); [|exact E]
    | E : ctor_arg ?h0 _ _ = Some (_, ?h1) |- sh_hstep _ ?h1 =>
        eapply (sh_hs_ctor_arg _ h0); [|exact E]
    | |- sh_hstep _ (ih_set _ _ _) => apply sh_hs_set; [|intros ? ? ?; discriminate]
    | H : context [match ?x with _ => _ end] |- _ => destruct x eqn:?
    end ].

Lemma sh_step_no_new_aid : forall F c s s', istep_opt F c s = Some (IRunning s') ->
  sh_hstep (is_heap s) (is_heap s').
Proof.
  intros F c [code a fn rho stk ea h] s' E. destruct code as [|op k]; [discriminate|].
  unfold istep_opt in E; cbn [is_code is_heap is_stack is_ea is_accu is_env is_fn] in *.
  destruct op; sh_solve.
  (* [ACCUMULATE]: the atom is the function's *)
  match goal with E : ih_alloc h (Oaccu ?a0 _) = (_, _), D : deref h fn = Some (Oaccu ?a0 ?old) |- _ =>
    eapply sh_hs_alloc; [apply sh_hstep_refl|exact E|] end.
  match goal with at_ : ilatom |- _ => destruct at_ as [g| | | | | | |]; try (left; intros ? ? ?; discriminate) end.
  right. eexists _, _; split; [reflexivity|].
  destruct fn as [lf|lf ix|]; cbn in *; try discriminate; eexists _, _; eassumption.
Qed.

(** ** 4. Stack arithmetic *)

Lemma sh_itake_inv : forall {A} n (l top : list A), itake n l = Some top ->
  exists rest, l = top ++ rest /\ length top = n /\ idrop n l = Some rest.
Proof.
  intros A n; induction n as [|n IH]; intros l top E; cbn in E.
  - injection E as <-. exists l. auto.
  - destruct l as [|x l]; [discriminate|]. destruct (itake n l) as [r|] eqn:E1; [|discriminate].
    injection E as <-. destruct (IH l r E1) as (rest & -> & <- & D). exists rest. cbn. auto.
Qed.

Lemma sh_slot_vals_inv : forall top vs, ILMachine.slot_vals top = Some vs -> top = map Sarg vs.
Proof.
  induction top as [|[v|] top IH]; intros vs E; cbn in E.
  - injection E as <-. reflexivity.
  - destruct (ILMachine.slot_vals top) as [r|] eqn:E1; [|discriminate]. injection E as <-. cbn. f_equal. auto.
  - discriminate.
Qed.

Lemma sh_stack_args_inv : forall stk n vs, stack_args stk n = Some vs ->
  exists s, stk = map Sarg vs ++ s /\ length vs = n /\ idrop n stk = Some s.
Proof.
  intros stk n vs E. unfold stack_args in E. destruct (itake n stk) as [top|] eqn:E1; [|discriminate].
  destruct (sh_itake_inv n stk top E1) as (rest & -> & Hl & D). apply sh_slot_vals_inv in E. subst top.
  exists rest. rewrite length_map in Hl. auto.
Qed.

Lemma sh_stack_args_app : forall vs s, stack_args (map Sarg vs ++ s) (length vs) = Some vs.
Proof.
  induction vs as [|v vs IH]; intros s; [reflexivity|]. unfold stack_args in *. cbn.
  specialize (IH s). destruct (itake (length vs) (map Sarg vs ++ s)) as [top|]; [|discriminate].
  cbn. rewrite IH. reflexivity.
Qed.

Lemma sh_idrop_app : forall vs s n, n <= length vs ->
  idrop n (map Sarg vs ++ s) = Some (map Sarg (skipn n vs) ++ s).
Proof.
  induction vs as [|v vs IH]; intros s n H; destruct n; cbn in *; auto; [lia|]. apply IH. lia.
Qed.

Lemma sh_idrop_app_full : forall vs s, idrop (length vs) (map Sarg vs ++ s) = Some s.
Proof. intros vs s. rewrite sh_idrop_app by lia. rewrite skipn_all. reflexivity. Qed.

Lemma sh_stack_args_app_le : forall vs s n, n <= length vs ->
  stack_args (map Sarg vs ++ s) n = Some (firstn n vs).
Proof.
  intros vs s n H. rewrite <- (firstn_skipn n vs) at 1. rewrite map_app, <- app_assoc.
  pose proof (sh_stack_args_app (firstn n vs) (map Sarg (skipn n vs) ++ s)) as X.
  rewrite length_firstn in X. replace (Nat.min n (length vs)) with n in X by lia. exact X.
Qed.

Lemma sh_args_frame_eq : forall vs vs' c f e n tl c' f' e' n' tl',
  map Sarg vs ++ Sframe c f e n :: tl = map Sarg vs' ++ Sframe c' f' e' n' :: tl' ->
  vs = vs' /\ c = c' /\ f = f' /\ e = e' /\ n = n' /\ tl = tl'.
Proof.
  induction vs as [|v vs IH]; intros vs' c f e n tl c' f' e' n' tl' E; destruct vs' as [|v' vs']; cbn in E;
    try discriminate.
  - injection E as -> -> -> -> ->. auto 10.
  - injection E as -> E. destruct (IH _ _ _ _ _ _ _ _ _ _ _ E) as (-> & ?). auto.
Qed.

Lemma sh_stack_val_in : forall stk r v, stack_val stk r = Some v -> In (Sarg v) stk.
Proof.
  unfold stack_val. induction stk as [|x stk IH]; intros r v E; destruct r; cbn in E; try discriminate.
  - destruct x; [injection E as ->; left; reflexivity|discriminate].
  - right. eapply IH; eauto.
Qed.

Lemma sh_ireplace_in : forall {A} r (x : A) l l', ireplace r x l = Some l' -> forall y, In y l' -> y = x \/ In y l.
Proof.
  intros A r; induction r as [|r IH]; intros x l l' E y Hy; destruct l as [|z l]; cbn in E; try discriminate.
  - injection E as <-. destruct Hy as [<-|Hy]; [left; reflexivity|right; right; exact Hy].
  - destruct (ireplace r x l) as [m|] eqn:E1; [|discriminate]. injection E as <-.
    destruct Hy as [<-|Hy]; [right; left; reflexivity|]. destruct (IH x l m E1 y Hy); auto. right; right; auto.
Qed.

Lemma sh_ireplace_app : forall r w vs s stk', r < length vs ->
  ireplace r (Sarg w) (map Sarg vs ++ s) = Some stk' ->
  exists vs', stk' = map Sarg vs' ++ s /\ length vs' = length vs /\
    (forall v, In v vs' -> v = w \/ In v vs).
Proof.
  induction r as [|r IH]; intros w vs s stk' H E; destruct vs as [|v vs]; cbn in *; try lia.
  - injection E as <-. exists (w :: vs). split; [reflexivity|]. split; [reflexivity|].
    intros u [<-|Hu]; auto.
  - destruct (ireplace r (Sarg w) (map Sarg vs ++ s)) as [m|] eqn:E1; [|discriminate]. injection E as <-.
    destruct (IH w vs s m ltac:(lia) E1) as (vs' & -> & Hl & Hin). exists (v :: vs').
    split; [reflexivity|]. split; [cbn; lia|]. intros u [<-|Hu]; [auto|]. destruct (Hin u Hu); auto.
Qed.

Lemma sh_idrop_in : forall {A} n (l l' : list A), idrop n l = Some l' -> forall y, In y l' -> In y l.
Proof.
  intros A n; induction n as [|n IH]; intros l l' E y Hy; cbn in E.
  - injection E as <-. exact Hy.
  - destruct l; [discriminate|]. right. eapply IH; eauto.
Qed.

Lemma sh_itake_in : forall {A} n (l l' : list A), itake n l = Some l' -> forall y, In y l' -> In y l.
Proof.
  intros A n l l' E y Hy. destruct (sh_itake_inv n l l' E) as (rest & -> & _). apply in_or_app; auto.
Qed.

Lemma sh_inth_in : forall {A} n (l : list A) x, inth n l = Some x -> In x l.
Proof.
  intros A n; induction n as [|n IH]; intros l x E; destruct l; cbn in E; try discriminate.
  - injection E as ->; left; reflexivity.
  - right; eauto.
Qed.

Lemma sh_inth_nth : forall {A} n (l : list A), inth n l = nth_error l n.
Proof. intros A n; induction n; destruct l; cbn; auto. Qed.

Lemma sh_Forall2_in_l : forall {A B} (Q : A -> B -> Prop) l1 l2 x, Forall2 Q l1 l2 -> In x l1 ->
  exists y, In y l2 /\ Q x y.
Proof.
  intros A B Q l1 l2 x H; induction H as [|a b l1 l2 Hab H IH]; intros Hx; [destruct Hx|].
  destruct Hx as [<-|Hx]; [exists b; split; [left|]; auto|]. destruct (IH Hx) as (y & Hy & Q'). exists y; split; [right|]; auto.
Qed.

Lemma sh_stack_args_app' : forall vs s n, length vs = n -> stack_args (map Sarg vs ++ s) n = Some vs.
Proof. intros vs s n <-. apply sh_stack_args_app. Qed.

Lemma sh_idrop_app_full' : forall vs s n, length vs = n -> idrop n (map Sarg vs ++ s) = Some s.
Proof. intros vs s n <-. apply sh_idrop_app_full. Qed.

(** ** 5. Runs *)

Lemma sh_istep_running : forall F c s s', istep F c s = IRunning s' -> istep_opt F c s = Some (IRunning s').
Proof.
  intros F c s s' E. unfold istep in E. destruct (istep_opt F c s) as [o|]; [congruence|].
  destruct (is_code s); discriminate.
Qed.

Lemma sh_istep_halted : forall F c s v h, istep F c s = IHalted v h -> istep_opt F c s = Some (IHalted v h).
Proof.
  intros F c s v h E. unfold istep in E. destruct (istep_opt F c s) as [o|]; [congruence|].
  destruct (is_code s); discriminate.
Qed.

Lemma sh_reaches_trans : forall F c s1 s2 s3, reaches F c s1 s2 -> reaches F c s2 s3 -> reaches F c s1 s3.
Proof. intros F c s1 s2 s3 R1; induction R1; intros R2; [exact R2|]. econstructor; eauto. Qed.

Lemma sh_irunp : forall F c fuel s,
  (forall s', irunp F c fuel s = IRunning s' -> reaches F c s s') /\
  (forall v h, irunp F c fuel s = IHalted v h -> exists sf, reaches F c s sf /\ istep_opt F c sf = Some (IHalted v h)).
Proof.
  intros F c fuel; induction fuel as [f IH|f IH|]; intros s; cbn [irunp].
  - split.
    + intros s' E. destruct (istep F c s) as [s1| |] eqn:E1; try discriminate.
      destruct (irunp F c f s1) as [s2| |] eqn:E2; try discriminate.
      econstructor; [exact (sh_istep_running _ _ _ _ E1)|].
      eapply sh_reaches_trans; [exact (proj1 (IH s1) s2 E2)|exact (proj1 (IH s2) s' E)].
    + intros v h E. destruct (istep F c s) as [s1| |] eqn:E1; try discriminate.
      * destruct (irunp F c f s1) as [s2| |] eqn:E2; try discriminate.
        -- destruct (proj2 (IH s2) v h E) as (sf & R & H). exists sf. split; [|exact H].
           econstructor; [exact (sh_istep_running _ _ _ _ E1)|].
           eapply sh_reaches_trans; [exact (proj1 (IH s1) s2 E2)|exact R].
        -- injection E as -> ->. destruct (proj2 (IH s1) _ _ E2) as (sf & R & H). exists sf.
           split; [|exact H]. econstructor; [exact (sh_istep_running _ _ _ _ E1)|exact R].
      * injection E as -> ->. exists s. split; [constructor|exact (sh_istep_halted _ _ _ _ _ E1)].
  - split.
    + intros s' E. destruct (irunp F c f s) as [s1| |] eqn:E1; try discriminate.
      eapply sh_reaches_trans; [exact (proj1 (IH s) s1 E1)|exact (proj1 (IH s1) s' E)].
    + intros v h E. destruct (irunp F c f s) as [s1| |] eqn:E1; try discriminate.
      * destruct (proj2 (IH s1) v h E) as (sf & R & H). exists sf. split; [|exact H].
        eapply sh_reaches_trans; [exact (proj1 (IH s) s1 E1)|exact R].
      * injection E as -> ->. exact (proj2 (IH s) _ _ E1).
  - split.
    + intros s' E. econstructor; [exact (sh_istep_running _ _ _ _ E)|constructor].
    + intros v h E. exists s. split; [constructor|exact (sh_istep_halted _ _ _ _ _ E)].
Qed.

Lemma sh_run_stopped : forall F c fuel s v h, il_run F c fuel s = IStopped v h ->
  exists sf, reaches F c s sf /\ istep_opt F c sf = Some (IHalted v h).
Proof.
  intros F c fuel s v h E. unfold il_run in E.
  destruct (irunp F c fuel s) as [s'|v' h'|e s'] eqn:E1; try discriminate.
  injection E as -> ->. exact (proj2 (sh_irunp F c fuel s) _ _ E1).
Qed.

Lemma sh_force_running : forall s v k o, il_force s v k = Some o -> exists s', o = IRunning s'.
Proof.
  intros s v k o E. unfold il_force in E.
  destruct (il_read_through _ _ v) as [w|]; [|discriminate].
  destruct (deref _ w) as [[| | |tg [ov|] p rho| | | ]|]; try discriminate; injection E as <-; eauto.
Qed.

Lemma sh_enter_running : forall v stk ea h o, ienter v stk ea h = Some o -> exists s', o = IRunning s'.
Proof.
  intros v stk ea h o E. unfold ienter in E. destruct (prologue h v) as [[code rho]|]; [|discriminate].
  injection E as <-. eauto.
Qed.

Lemma sh_halted : forall F c s v h, istep_opt F c s = Some (IHalted v h) ->
  h = is_heap s /\ v = is_accu s /\ exists k, is_code s = OPstop :: k.
Proof.
  intros F c [[|op k] a fn rho stk ea hf] v h E; [discriminate|]. unfold istep_opt in E.
  cbn [is_code is_heap is_stack is_ea is_accu is_env is_fn] in *.
  destruct op; repeat match goal with
    | H : il_force _ _ _ = Some (IHalted _ _) |- _ => destruct (sh_force_running _ _ _ _ H); discriminate
    | H : ienter _ _ _ _ = Some (IHalted _ _) |- _ => destruct (sh_enter_running _ _ _ _ _ H); discriminate
    | H : Some (IRunning _) = Some (IHalted _ _) |- _ => discriminate
    | H : context [match ?x with _ => _ end] |- _ => destruct x; try discriminate
    end.
  injection E as <- <-. eauto.
Qed.

(** Counting steps. *)
Fixpoint sh_iln (F : flags) (c : ilconfig) (n : nat) (s : istate) : ioutcome :=
  match n with
  | O => IRunning s
  | S n' => match istep F c s with IRunning s' => sh_iln F c n' s' | o => o end
  end.

Lemma sh_iln_add : forall F c a b s,
  sh_iln F c (a + b) s = match sh_iln F c a s with IRunning s' => sh_iln F c b s' | o => o end.
Proof.
  intros F c a; induction a as [|a IH]; intros b s; [reflexivity|]. cbn.
  destruct (istep F c s) as [s'| |]; [apply IH|destruct b; reflexivity|destruct b; reflexivity].
Qed.

Lemma sh_irunp_iln : forall F c p s, irunp F c p s = sh_iln F c (Pos.to_nat p) s.
Proof.
  intros F c p; induction p as [p IH|p IH|]; intros s.
  - rewrite Pos2Nat.inj_xI. cbn [irunp]. replace (S (2 * Pos.to_nat p)) with (S (Pos.to_nat p + Pos.to_nat p)) by lia.
    cbn [sh_iln]. destruct (istep F c s) as [s1| |]; [|reflexivity|reflexivity].
    rewrite sh_iln_add, IH. destruct (sh_iln F c (Pos.to_nat p) s1); [apply IH|reflexivity|reflexivity].
  - rewrite Pos2Nat.inj_xO. cbn [irunp]. replace (2 * Pos.to_nat p) with (Pos.to_nat p + Pos.to_nat p) by lia.
    rewrite sh_iln_add, IH. destruct (sh_iln F c (Pos.to_nat p) s); [apply IH|reflexivity|reflexivity].
  - change (Pos.to_nat 1) with 1. cbn [irunp sh_iln]. destruct (istep F c s); reflexivity.
Qed.

Lemma sh_halts_run : forall F c s sf v h, reaches F c s sf -> istep_opt F c sf = Some (IHalted v h) ->
  exists fuel, il_run F c fuel s = IStopped v h.
Proof.
  intros F c s sf v h R H.
  assert (N : exists n, sh_iln F c (S n) s = IHalted v h).
  { induction R as [s|s s1 s' E R IH].
    - exists 0. cbn. unfold istep. rewrite H. reflexivity.
    - destruct (IH H) as (n & Hn). exists (S n). cbn. unfold istep at 1. rewrite E. exact Hn. }
  destruct N as (n & Hn). exists (Pos.of_succ_nat n). unfold il_run.
  rewrite sh_irunp_iln, SuccNat2Pos.id_succ, Hn. reflexivity.
Qed.

Lemma sh_itake_app : forall {A} (l r : list A), itake (length l) (l ++ r) = Some l.
Proof. intros A l; induction l as [|x l IH]; intros r; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma sh_stack_val_pre : forall vs s r, r < length vs -> stack_val (map Sarg vs ++ s) r = nth_error vs r.
Proof.
  unfold stack_val. induction vs as [|v vs IH]; intros s r H; cbn in H; [lia|].
  destruct r; [reflexivity|]. cbn. apply IH. lia.
Qed.

Lemma sh_ireplace_map : forall vs s r w, r < length vs ->
  ireplace r (Sarg w) (map Sarg vs ++ s) = Some (map Sarg (firstn r vs ++ w :: skipn (S r) vs) ++ s).
Proof.
  induction vs as [|v vs IH]; intros s r w H; cbn in H; [lia|].
  destruct r; [reflexivity|]. cbn. rewrite IH by lia. reflexivity.
Qed.

Lemma sh_allocs_len : forall os h vs h', ih_allocs h os = (vs, h') -> length vs = length os.
Proof.
  induction os as [|o os IH]; intros h vs h' E; cbn [ih_allocs] in E.
  - injection E as <- <-. reflexivity.
  - destruct (ih_alloc h o) as [l h1]. destruct (ih_allocs h1 os) as [vs1 h2] eqn:E1.
    injection E as <- <-. cbn. f_equal. eapply IH; eauto.
Qed.
