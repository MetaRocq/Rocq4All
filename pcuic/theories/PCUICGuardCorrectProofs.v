(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
     PCUICTyping PCUICSigmaCalculus PCUICWeakeningEnv PCUICGuardCorrectSpec.
Import GuardDef.

(** * The properties of the guard of [PCUICGuardSpec.v]

    The guard only fails on an occurrence of a recursive function, so every
    property is an instance of one fact: the check survives replacing the
    specification of each variable by a more informative one and each
    variable by a term at least as informative.  Renamings, instantiations
    and changes of the environment are such replacements. *)

Set Default Goal Selector "!".

(** Closes a goal left by [solve_all] with an induction hypothesis, called on
    an empty stack. *)
Ltac close_ih :=
  solve [ match goal with h : _ |- _ => eapply (h _ _ _ []); eauto end
        | match goal with h : _ |- _ => eapply (h _ _ []); eauto end
        | match goal with h : _ |- _ => eapply (h _ []); eauto end ].

(** ** The information order on specifications *)

Definition spec_le (s s' : subterm_spec) : Prop :=
  match s, s' with
  | NoInfo, (NoInfo | Large | Strict) => True
  | Large, (Large | Strict) => True
  | Strict, Strict => True
  | Rec r, Rec r' => r = r'
  | _, _ => False
  end.

Lemma spec_le_refl s : spec_le s s.
Proof. destruct s; cbn; auto. Qed.

Lemma spec_le_trans s s' s'' : spec_le s s' -> spec_le s' s'' -> spec_le s s''.
Proof. destruct s, s', s''; cbn; intros; subst; auto; contradiction. Qed.

(** A specification that is not a recursive function. *)
Definition not_rec (s : subterm_spec) : Prop :=
  match s with Rec _ => False | _ => True end.

Lemma spec_le_noinfo s : not_rec s -> spec_le NoInfo s.
Proof. destruct s; cbn; auto. Qed.

Lemma spec_le_informative s s' : spec_le s s' -> informative s -> informative s'.
Proof. destruct s, s'; cbn; auto. Qed.

Lemma spec_at_nil i : spec_at [] i = NoInfo.
Proof. destruct i; reflexivity. Qed.

Lemma spec_at_app_lt l ρ i : i < #|l| -> spec_at (l ++ ρ) i = spec_at l i.
Proof. intros h. unfold spec_at. now rw app_nth1. Qed.

Lemma spec_at_app_ge l ρ i : #|l| <= i -> spec_at (l ++ ρ) i = spec_at ρ (i - #|l|).
Proof. intros h. unfold spec_at. now rw app_nth2. Qed.

Lemma spec_at_repeat k i : spec_at (repeat NoInfo k) i = NoInfo.
Proof. unfold spec_at. apply nth_repeat. Qed.

(** ** [spec_of]

    [spec_of] and [is_strict] are only ever unfolded on a variable or on a
    term that is known not to be one, so that [cbn] never exposes their
    bodies. *)

Lemma rel_or_not t : {i | t = tRel i} + (forall i, t <> tRel i).
Proof.
  destruct t; try (right; intros ? ?; discriminate).
  left. now eexists.
Qed.

Lemma spec_of_rel ρ i :
  spec_of ρ (tRel i) =
  match spec_at ρ i with Large => Large | Strict => Strict | _ => NoInfo end.
Proof. reflexivity. Qed.

Lemma is_strict_rel ρ i :
  is_strict ρ (tRel i) = match spec_at ρ i with Strict => true | _ => false end.
Proof. reflexivity. Qed.

Lemma spec_of_nonrel ρ t : (forall i, t <> tRel i) ->
  spec_of ρ t = if is_strict ρ t then Strict else NoInfo.
Proof. destruct t; intros h; try reflexivity. now specialize (h n). Qed.

Lemma spec_of_not_rec ρ t : not_rec (spec_of ρ t).
Proof.
  destruct (rel_or_not t) as [[i ->]|h].
  - rw spec_of_rel. destruct spec_at; exact I.
  - rw spec_of_nonrel //. destruct is_strict; exact I.
Qed.

Lemma spec_of_strict ρ t : spec_of ρ t = Strict -> is_strict ρ t.
Proof.
  destruct (rel_or_not t) as [[i ->]|h].
  - rw spec_of_rel is_strict_rel. destruct spec_at; congruence.
  - rw spec_of_nonrel //. destruct is_strict; congruence.
Qed.

Lemma is_strict_spec_of ρ t : is_strict ρ t -> spec_of ρ t = Strict.
Proof.
  destruct (rel_or_not t) as [[i ->]|h].
  - rw spec_of_rel is_strict_rel. destruct spec_at; congruence.
  - rw spec_of_nonrel //. now intros ->.
Qed.

Lemma spec_of_large ρ t : spec_of ρ t = Large ->
  exists i, t = tRel i /\ spec_at ρ i = Large.
Proof.
  destruct (rel_or_not t) as [[i ->]|h].
  - rw spec_of_rel. destruct spec_at eqn:e; try congruence. now eexists.
  - rw spec_of_nonrel //. destruct is_strict; congruence.
Qed.

(** The specification of a term grows when it is strict wherever the first
    one is, and informative wherever the first one is the recursive
    argument. *)
Lemma spec_of_le ρ ρ' t t' :
  (is_strict ρ t -> is_strict ρ' t') ->
  (forall i, t = tRel i -> spec_at ρ i = Large -> informative (spec_of ρ' t')) ->
  spec_le (spec_of ρ t) (spec_of ρ' t').
Proof.
  intros hstrict hlarge.
  destruct (spec_of ρ t) eqn:e.
  - apply spec_le_noinfo, spec_of_not_rec.
  - apply spec_of_large in e as [i [-> hi]].
    specialize (hlarge i eq_refl hi).
    pose proof (spec_of_not_rec ρ' t').
    destruct (spec_of ρ' t'); cbn in *; auto.
  - apply spec_of_strict in e.
    now rw (is_strict_spec_of _ _ (hstrict e)).
  - pose proof (spec_of_not_rec ρ t). now rw e in H.
Qed.

(** ** [branch_specs]

    [ra_le Σ Σ'] says that [Σ'] knows at least the recursive arguments [Σ]
    knows; that is all the guard reads from an environment. *)

Lemma branch_specs_length Σ ind c n info : #|branch_specs Σ ind c n info| = n.
Proof. unfold branch_specs. now rw length_map length_seq. Qed.

Lemma spec_at_branch_specs Σ ind c n info m :
  spec_at (branch_specs Σ ind c n info) m =
  if (m <? n) && info && recursive_position Σ ind c m then Strict else NoInfo.
Proof.
  unfold spec_at, branch_specs.
  destruct (Nat.ltb_spec m n) as [h|h]; cbn.
  - rw (nth_indep _ _ ((fun m => if info && recursive_position Σ ind c m
                                     then Strict else NoInfo) 0));
      [now rw length_map length_seq|].
    now rw map_nth seq_nth.
  - apply nth_overflow. now rw length_map length_seq.
Qed.

Definition ra_le (Σ Σ' : global_env) : Prop :=
  forall ind c m, recursive_position Σ ind c m -> recursive_position Σ' ind c m.

Lemma ra_le_refl Σ : ra_le Σ Σ.
Proof. intros ind c m h; exact h. Qed.

Lemma branch_specs_le Σ Σ' ind c n (info info' : bool) m :
  ra_le Σ Σ' -> (info -> info') ->
  spec_le (spec_at (branch_specs Σ ind c n info) m)
    (spec_at (branch_specs Σ' ind c n info') m).
Proof.
  intros hra hinfo. rw !spec_at_branch_specs.
  destruct (m <? n); cbn; [|exact I].
  destruct info; cbn; [|destruct (info' && _); exact I].
  rw (hinfo eq_refl).
  destruct (recursive_position Σ ind c m) eqn:e; cbn.
  - now rw (hra _ _ _ e).
  - destruct (recursive_position Σ' ind c m); exact I.
Qed.

(** ** Renaming

    A renaming may move a variable to one with a more informative
    specification, and must send a recursive function to itself. *)

Definition ren_ok (ρ ρ' : list subterm_spec) (f : nat -> nat) : Prop :=
  forall i, spec_le (spec_at ρ i) (spec_at ρ' (f i)).

Lemma ren_ok_shift l l' ρ ρ' f :
  #|l| = #|l'| ->
  (forall i, spec_le (spec_at l i) (spec_at l' i)) ->
  ren_ok ρ ρ' f ->
  ren_ok (l ++ ρ) (l' ++ ρ') (shiftn #|l| f).
Proof.
  intros hlen hl hf i. unfold shiftn.
  destruct (Nat.ltb_spec i #|l|) as [h|h].
  - rw !spec_at_app_lt; try lia. apply hl.
  - rw spec_at_app_ge // spec_at_app_ge; try lia.
    replace (#|l| + f (i - #|l|) - #|l'|) with (f (i - #|l|)) by lia.
    apply hf.
Qed.

Lemma ren_ok_branch Σ Σ' ind n k (info info' : bool) ρ ρ' f :
  ra_le Σ Σ' -> (info -> info') -> ren_ok ρ ρ' f ->
  ren_ok (branch_specs Σ ind n k info ++ ρ) (branch_specs Σ' ind n k info' ++ ρ')
    (shiftn k f).
Proof.
  intros hra hinfo hf.
  pose proof (ren_ok_shift (branch_specs Σ ind n k info) (branch_specs Σ' ind n k info')
    ρ ρ' f) as h.
  rw !branch_specs_length in h. apply h; auto.
  intros m. now apply branch_specs_le.
Qed.

Lemma ren_ok_cons s s' ρ ρ' f :
  spec_le s s' -> ren_ok ρ ρ' f -> ren_ok (s :: ρ) (s' :: ρ') (shiftn 1 f).
Proof.
  intros hs hf. apply (ren_ok_shift [s] [s']); auto.
  intros [|[|i]]; cbn; auto using spec_le_refl.
Qed.

Lemma ren_ok_repeat k ρ ρ' f :
  ren_ok ρ ρ' f -> ren_ok (repeat NoInfo k ++ ρ) (repeat NoInfo k ++ ρ') (shiftn k f).
Proof.
  intros hf.
  pose proof (ren_ok_shift (repeat NoInfo k) (repeat NoInfo k) ρ ρ' f) as h.
  rw repeat_length in h. apply h; auto.
  intros i. rw spec_at_repeat. exact I.
Qed.

Lemma guard_app_head_rename f t :
  guard_app_head (rename f t) = rename f (guard_app_head t).
Proof. induction t; cbn; auto. Qed.

Lemma is_strict_rename ρ ρ' f t :
  ren_ok ρ ρ' f -> is_strict ρ t -> is_strict ρ' (rename f t).
Proof.
  intros hf. unfold is_strict. rw guard_app_head_rename.
  destruct (guard_app_head t); cbn; auto.
  specialize (hf n). destruct (spec_at ρ n); try discriminate.
  destruct (spec_at ρ' (f n)); cbn in hf; tauto.
Qed.

Lemma spec_of_rename ρ ρ' f t :
  ren_ok ρ ρ' f -> spec_le (spec_of ρ t) (spec_of ρ' (rename f t)).
Proof.
  intros hf. apply spec_of_le; [now apply is_strict_rename|].
  intros i -> hi. cbn. specialize (hf i). rw hi in hf.
  destruct (spec_at ρ' (f i)); cbn in *; auto.
Qed.

Lemma guarded_rename Σ Σ' t : ra_le Σ Σ' ->
  forall ρ ρ' f stk, ren_ok ρ ρ' f ->
  guarded Σ ρ stk t -> guarded Σ' ρ' (map (rename f) stk) (rename f t).
Proof.
  intros hra.
  induction t using term_forall_list_ind; intros ρ ρ' f stk hf; cbn [guarded rename];
    intros; rtoProp.
  all: try reflexivity.
  - (* tRel *)
    pose proof (hf n) as hn.
    destruct (spec_at ρ n) eqn:e; destruct (spec_at ρ' (f n)); cbn in hn;
      try contradiction; auto.
    subst. rw nth_error_map. destruct (nth_error stk _); cbn in *; auto.
    now apply (is_strict_rename ρ).
  - (* tEvar *)
    rw forallb_map. solve_all; close_ih.
  - (* tProd *)
    split; [eapply (IHt1 _ _ _ []); eauto|].
    apply (IHt2 (NoInfo :: ρ) (NoInfo :: ρ') _ []); auto.
    now apply ren_ok_cons.
  - (* tLambda *)
    repeat split; [eapply (IHt1 _ _ _ []); eauto| |].
    + apply (IHt2 (NoInfo :: ρ) (NoInfo :: ρ') _ []); auto. now apply ren_ok_cons.
    + apply (IHt3 (NoInfo :: ρ) (NoInfo :: ρ') _ []); auto. now apply ren_ok_cons.
  - (* tLetIn *)
    have hb := ren_ok_cons _ _ _ _ f (spec_of_rename ρ ρ' f t1 hf) hf.
    repeat split; [eapply (IHt1 _ _ _ []); eauto|eapply (IHt2 _ _ _ []); eauto| |].
    + eapply (IHt3 _ _ _ []); eauto.
    + eapply (IHt4 _ _ _ []); eauto.
  - (* tApp *)
    repeat split; [eapply (IHt1 _ _ _ []); eauto| | eapply (IHt4 _ _ _ []); eauto|].
    + apply (IHt2 (NoInfo :: ρ) (NoInfo :: ρ') _ []); auto. now apply ren_ok_cons.
    + eapply (IHt3 _ _ _ (t4 :: stk)); eauto.
  - (* tInd *)
    rw forallb_map. solve_all; close_ih.
  - (* tConstruct *)
    rw forallb_map. solve_all; close_ih.
  - (* tCase *)
    destruct X as [hpars [hinds [_ hret]]].
    have hinfo : informative (spec_of ρ t) -> informative (spec_of ρ' (rename f t)).
    { apply spec_le_informative, spec_of_rename, hf. }
    repeat split.
    + rw forallb_map. solve_all; close_ih.
    + rw forallb_map. solve_all; close_ih.
    + cbn. eapply (hret _ _ _ []); eauto. now apply ren_ok_repeat.
    + eapply (IHt _ _ _ []); eauto.
    + match goal with h : is_true (_ 0 l) |- _ => revert h end.
      generalize 0.
      induction X0 as [|br brs [_ hbr] hbrs IH]; intros n; cbn; auto.
      move/andP => [hb hrest]. apply/andP; split; [|now apply IH].
      eapply (hbr _ _ _ []); [|exact hb].
      apply ren_ok_branch; auto.
  - (* tProj *)
    split; [rw forallb_map; solve_all; close_ih|eapply (IHt _ _ _ []); eauto].
  - (* tFix *)
    rw length_map forallb_map. unfold tFixProp in X.
    eapply All_forallb'; [eapply All_mix; [exact X|exact (forallb_All _ _ H)]|].
    intros d [[ht hb] hd]. cbn. move/andP: hd => [h1 h2]. apply/andP; split.
    + eapply (ht _ _ _ []); eauto.
    + eapply (hb _ _ _ []); eauto. now apply ren_ok_repeat.
  - (* tCoFix *)
    rw length_map forallb_map. unfold tFixProp in X.
    eapply All_forallb'; [eapply All_mix; [exact X|exact (forallb_All _ _ H)]|].
    intros d [[ht hb] hd]. cbn. move/andP: hd => [h1 h2]. apply/andP; split.
    + eapply (ht _ _ _ []); eauto.
    + eapply (hb _ _ _ []); eauto. now apply ren_ok_repeat.
  - (* tPrim *)
    rw test_prim_mapu. apply primProp_test_prim.
    eapply tPrimProp_impl;
      [exact (tPrimProp_prod X (test_prim_primProp ltac:(eassumption)))|].
    intros x [ih hx]. eapply (ih _ _ _ []); eauto.
Qed.

Lemma guarded_lambdas_rename Σ Σ' rarg t : ra_le Σ Σ' ->
  forall ρ ρ' f, ren_ok ρ ρ' f ->
  guarded_lambdas Σ ρ rarg t -> guarded_lambdas Σ' ρ' rarg (rename f t).
Proof.
  intros hra. induction rarg in t |- *; intros ρ ρ' f hf;
    destruct t; cbn; try discriminate; intros; rtoProp.
  - repeat split.
    + eapply (guarded_rename Σ Σ' _ hra _ _ _ []); eauto.
    + eapply (guarded_rename Σ Σ' _ hra (Large :: ρ) (Large :: ρ') _ []); eauto.
      apply ren_ok_cons; auto. exact I.
    + eapply (guarded_rename Σ Σ' _ hra (Large :: ρ) (Large :: ρ') _ []); eauto.
      apply ren_ok_cons; auto. exact I.
  - repeat split.
    + eapply (guarded_rename Σ Σ' _ hra _ _ _ []); eauto.
    + eapply (guarded_rename Σ Σ' _ hra (NoInfo :: ρ) (NoInfo :: ρ') _ []); eauto.
      apply ren_ok_cons; auto. exact I.
    + eapply IHrarg; eauto. apply ren_ok_cons; auto. exact I.
Qed.

(** The guard only looks at the specifications of the variables, so changing
    the environment only matters through [recursive_position]. *)
Lemma guarded_fix_env Σ Σ' mfix :
  ra_le Σ Σ' -> guarded_fix Σ mfix -> guarded_fix Σ' mfix.
Proof.
  intros hra. unfold guarded_fix. intros h.
  eapply All_forallb'; [exact (forallb_All _ _ h)|]. intros d hd.
  pose proof (guarded_lambdas_rename Σ Σ' (rarg d) (dbody d) hra
    (fix_specs mfix) (fix_specs mfix) ren_id) as h'.
  rw (rename_ren_id (dbody d)) in h'. apply h'; auto.
  intros i. apply spec_le_refl.
Qed.

Lemma fix_specs_map (f g : term -> term) mfix :
  fix_specs (map (map_def f g) mfix) = fix_specs mfix.
Proof. unfold fix_specs. now rw map_map. Qed.

Lemma fix_specs_length mfix : #|fix_specs mfix| = #|mfix|.
Proof. unfold fix_specs. now rw List.length_rev length_map. Qed.

Lemma guarded_fix_rename Σ mfix f :
  guarded_fix Σ mfix ->
  guarded_fix Σ (map (map_def (rename f) (rename (shiftn #|mfix| f))) mfix).
Proof.
  unfold guarded_fix. rw fix_specs_map forallb_map. intros h.
  eapply All_forallb'; [exact (forallb_All _ _ h)|]. intros d hd. cbn.
  have hok : ren_ok (fix_specs mfix ++ []) (fix_specs mfix ++ [])
    (shiftn #|fix_specs mfix| f).
  { apply ren_ok_shift; [reflexivity|intros i; apply spec_le_refl|].
    intros i. rw !spec_at_nil. exact I. }
  rw app_nil_r fix_specs_length in hok.
  exact (guarded_lambdas_rename Σ Σ _ _ (ra_le_refl Σ) _ _ _ hok hd).
Qed.

(** ** Instantiation

    A substitution must send a recursive function to itself, and any other
    variable to a guarded term at least as informative. *)

Definition inst_ok Σ (ρ ρ' : list subterm_spec) (σ : nat -> term) : Prop :=
  forall i,
    match spec_at ρ i with
    | Rec r => exists j, σ i = tRel j /\ spec_at ρ' j = Rec r
    | s => guarded Σ ρ' [] (σ i) /\ spec_le s (spec_of ρ' (σ i))
    end.

(** More arguments never hurt: a call is checked on the arguments it has. *)
Lemma guarded_stack_app Σ t : forall ρ stk stk',
  guarded Σ ρ stk t -> guarded Σ ρ (stk ++ stk') t.
Proof.
  induction t; intros ρ stk stk'; cbn; auto.
  - destruct spec_at as [| | |r]; auto.
    destruct (nth_error stk r) eqn:e; [|discriminate].
    rw nth_error_app1; [now eapply nth_error_Some_length|]. now rw e.
  - move/andP => [/andP [/andP [h1 h2] h3] h4].
    now rw h1 h2 h3 (IHt3 _ (t4 :: stk)).
Qed.

Lemma guard_app_head_inst σ t :
  guard_app_head (inst σ t) = guard_app_head (inst σ (guard_app_head t)).
Proof. induction t; cbn; auto. Qed.

Lemma is_strict_inst Σ ρ ρ' σ t :
  inst_ok Σ ρ ρ' σ -> is_strict ρ t -> is_strict ρ' (inst σ t).
Proof.
  intros hσ. unfold is_strict at 1.
  destruct (guard_app_head t) eqn:e; try discriminate.
  intros hn. specialize (hσ n).
  destruct (spec_at ρ n); try discriminate. destruct hσ as [_ hle].
  unfold is_strict. rw guard_app_head_inst e. cbn.
  destruct (spec_of ρ' (σ n)) eqn:es; cbn in hle; try contradiction.
  apply spec_of_strict in es. exact es.
Qed.

Lemma spec_of_inst Σ ρ ρ' σ t :
  inst_ok Σ ρ ρ' σ -> spec_le (spec_of ρ t) (spec_of ρ' (inst σ t)).
Proof.
  intros hσ. apply spec_of_le; [now eapply is_strict_inst|].
  intros i -> hi. cbn. specialize (hσ i). rw hi in hσ.
  destruct hσ as [_ hle].
  destruct (spec_of ρ' (σ i)); cbn in *; auto.
Qed.

(** Without recursive functions in scope, every term is guarded; this is what
    [inst_ok] needs for the variables bound outside a fixpoint. *)

Lemma not_rec_cons s ρ : not_rec s -> (forall i, not_rec (spec_at ρ i)) ->
  forall i, not_rec (spec_at (s :: ρ) i).
Proof. intros hs hρ [|i]; cbn; auto. apply hρ. Qed.

Lemma not_rec_app l ρ : (forall i, not_rec (spec_at l i)) ->
  (forall i, not_rec (spec_at ρ i)) -> forall i, not_rec (spec_at (l ++ ρ) i).
Proof.
  intros hl hρ i. destruct (Nat.ltb_spec i #|l|).
  - rw spec_at_app_lt //.
  - rw spec_at_app_ge //.
Qed.

Lemma not_rec_repeat k i : not_rec (spec_at (repeat NoInfo k) i).
Proof. rw spec_at_repeat. exact I. Qed.

Lemma not_rec_branch_specs Σ ind c n info i :
  not_rec (spec_at (branch_specs Σ ind c n info) i).
Proof. rw spec_at_branch_specs. destruct (_ && _); exact I. Qed.

Lemma guarded_norec Σ t : forall ρ stk,
  (forall i, not_rec (spec_at ρ i)) -> guarded Σ ρ stk t.
Proof.
  induction t using term_forall_list_ind; intros ρ stk hρ; cbn [guarded]; rtoProp.
  all: try reflexivity.
  all:have hno := not_rec_cons NoInfo ρ I hρ.
  - specialize (hρ n). destruct spec_at; auto. contradiction.
  - solve_all; close_ih.
  - auto.
  - auto.
  - have hb := not_rec_cons _ _ (spec_of_not_rec ρ t1) hρ. auto.
  - repeat split; auto.
  - solve_all; close_ih.
  - solve_all; close_ih.
  - destruct X as [hpars [hinds [_ hret]]].
    repeat split; [solve_all; close_ih|solve_all; close_ih| |auto|].
    + apply hret, not_rec_app; auto using not_rec_repeat.
    + generalize 0. induction X0 as [|br brs [_ hbr] hbrs IH]; cbn; auto.
      intros n. apply/andP; split; auto.
      apply hbr, not_rec_app; auto using not_rec_branch_specs.
  - split; [solve_all; close_ih|auto].
  - solve_all. apply b, not_rec_app; auto using not_rec_repeat.
  - solve_all. apply b, not_rec_app; auto using not_rec_repeat.
  - apply primProp_test_prim.
    eapply tPrimProp_impl; [exact X|]. intros x ih. now apply ih.
Qed.

Lemma inst_ok_shift Σ l l' ρ ρ' σ :
  #|l| = #|l'| ->
  (forall i, spec_le (spec_at l i) (spec_at l' i)) ->
  inst_ok Σ ρ ρ' σ ->
  inst_ok Σ (l ++ ρ) (l' ++ ρ') (up #|l| σ).
Proof.
  intros hlen hl hσ i. unfold up.
  destruct (Nat.leb_spec #|l| i) as [h|h].
  - rw spec_at_app_ge //. specialize (hσ (i - #|l|)).
    have hren : ren_ok ρ' (l' ++ ρ') (Nat.add #|l|).
    { intros j. rw spec_at_app_ge; [lia|].
      replace (#|l| + j - #|l'|) with j by lia. apply spec_le_refl. }
    destruct (spec_at ρ (i - #|l|)).
    1-3:destruct hσ as [hg hle]; split;
      [exact (guarded_rename Σ Σ _ (ra_le_refl Σ) _ _ _ [] hren hg)
      |eapply spec_le_trans; [exact hle|now apply spec_of_rename]].
    destruct hσ as [j [-> hj]]. exists (#|l| + j). split; auto.
    rw spec_at_app_ge; [lia|]. now replace (#|l| + j - #|l'|) with j by lia.
  - rw spec_at_app_lt //.
    have hl' : spec_at (l' ++ ρ') i = spec_at l' i by rw spec_at_app_lt //; lia.
    specialize (hl i).
    destruct (spec_at l i); destruct (spec_at l' i) eqn:e; cbn in hl;
      try contradiction; subst.
    all: try (exists i; split; [reflexivity|now rw hl']).
    all: split; [cbn [guarded]; rw hl'; reflexivity|rw spec_of_rel hl'; exact I].
Qed.

Lemma inst_ok_branch Σ ind n k (info info' : bool) ρ ρ' σ :
  (info -> info') -> inst_ok Σ ρ ρ' σ ->
  inst_ok Σ (branch_specs Σ ind n k info ++ ρ) (branch_specs Σ ind n k info' ++ ρ')
    (up k σ).
Proof.
  intros hinfo hσ.
  pose proof (inst_ok_shift Σ (branch_specs Σ ind n k info) (branch_specs Σ ind n k info')
    ρ ρ' σ) as h.
  rw !branch_specs_length in h. apply h; auto.
  intros m. apply branch_specs_le; auto. apply ra_le_refl.
Qed.

Lemma inst_ok_cons Σ s s' ρ ρ' σ :
  spec_le s s' -> inst_ok Σ ρ ρ' σ -> inst_ok Σ (s :: ρ) (s' :: ρ') (up 1 σ).
Proof.
  intros hs hσ. apply (inst_ok_shift Σ [s] [s']); auto.
  intros [|[|i]]; cbn; auto using spec_le_refl.
Qed.

Lemma inst_ok_repeat Σ k ρ ρ' σ :
  inst_ok Σ ρ ρ' σ ->
  inst_ok Σ (repeat NoInfo k ++ ρ) (repeat NoInfo k ++ ρ') (up k σ).
Proof.
  intros hσ.
  pose proof (inst_ok_shift Σ (repeat NoInfo k) (repeat NoInfo k) ρ ρ' σ) as h.
  rw repeat_length in h. apply h; auto.
  intros i. rw spec_at_repeat. exact I.
Qed.

Lemma guarded_inst Σ t : forall ρ ρ' σ stk, inst_ok Σ ρ ρ' σ ->
  guarded Σ ρ stk t -> guarded Σ ρ' (map (inst σ) stk) (inst σ t).
Proof.
  induction t using term_forall_list_ind; intros ρ ρ' σ stk hσ; cbn [guarded inst];
    intros; rtoProp.
  all: try reflexivity.
  - (* tRel *)
    pose proof (hσ n) as hn.
    destruct (spec_at ρ n) eqn:e.
    1-3:destruct hn as [hg _]; exact (guarded_stack_app Σ _ _ [] _ hg).
    destruct hn as [j [-> hj]]. cbn. rw hj nth_error_map.
    destruct (nth_error stk _); cbn in *; auto.
    now eapply is_strict_inst.
  - (* tEvar *)
    rw forallb_map. solve_all; close_ih.
  - (* tProd *)
    split; [eapply (IHt1 _ _ _ []); eauto|].
    apply (IHt2 (NoInfo :: ρ) (NoInfo :: ρ') _ []); auto.
    apply inst_ok_cons; auto. exact I.
  - (* tLambda *)
    repeat split; [eapply (IHt1 _ _ _ []); eauto| |].
    + apply (IHt2 (NoInfo :: ρ) (NoInfo :: ρ') _ []); auto.
      apply inst_ok_cons; auto. exact I.
    + apply (IHt3 (NoInfo :: ρ) (NoInfo :: ρ') _ []); auto.
      apply inst_ok_cons; auto. exact I.
  - (* tLetIn *)
    have hb := inst_ok_cons _ _ _ _ _ σ (spec_of_inst Σ ρ ρ' σ t1 hσ) hσ.
    repeat split; [eapply (IHt1 _ _ _ []); eauto|eapply (IHt2 _ _ _ []); eauto| |].
    + eapply (IHt3 _ _ _ []); eauto.
    + eapply (IHt4 _ _ _ []); eauto.
  - (* tApp *)
    repeat split; [eapply (IHt1 _ _ _ []); eauto| | eapply (IHt4 _ _ _ []); eauto|].
    + apply (IHt2 (NoInfo :: ρ) (NoInfo :: ρ') _ []); auto.
      apply inst_ok_cons; auto. exact I.
    + eapply (IHt3 _ _ _ (t4 :: stk)); eauto.
  - (* tInd *)
    rw forallb_map. solve_all; close_ih.
  - (* tConstruct *)
    rw forallb_map. solve_all; close_ih.
  - (* tCase *)
    destruct X as [hpars [hinds [_ hret]]].
    have hinfo : informative (spec_of ρ t) -> informative (spec_of ρ' (inst σ t)).
    { apply spec_le_informative, (spec_of_inst Σ), hσ. }
    repeat split.
    + rw forallb_map. solve_all; close_ih.
    + rw forallb_map. solve_all; close_ih.
    + cbn. eapply (hret _ _ _ []); eauto. now apply inst_ok_repeat.
    + eapply (IHt _ _ _ []); eauto.
    + match goal with h : is_true (_ 0 l) |- _ => revert h end.
      generalize 0.
      induction X0 as [|br brs [_ hbr] hbrs IH]; intros n; cbn; auto.
      move/andP => [hb hrest]. apply/andP; split; [|now apply IH].
      eapply (hbr _ _ _ []); [|exact hb].
      apply inst_ok_branch; auto.
  - (* tProj *)
    split; [rw forallb_map; solve_all; close_ih|eapply (IHt _ _ _ []); eauto].
  - (* tFix *)
    rw length_map forallb_map. unfold tFixProp in X.
    eapply All_forallb'; [eapply All_mix; [exact X|exact (forallb_All _ _ H)]|].
    intros d [[ht hb] hd]. cbn. move/andP: hd => [h1 h2]. apply/andP; split.
    + eapply (ht _ _ _ []); eauto.
    + eapply (hb _ _ _ []); eauto. now apply inst_ok_repeat.
  - (* tCoFix *)
    rw length_map forallb_map. unfold tFixProp in X.
    eapply All_forallb'; [eapply All_mix; [exact X|exact (forallb_All _ _ H)]|].
    intros d [[ht hb] hd]. cbn. move/andP: hd => [h1 h2]. apply/andP; split.
    + eapply (ht _ _ _ []); eauto.
    + eapply (hb _ _ _ []); eauto. now apply inst_ok_repeat.
  - (* tPrim *)
    rw test_prim_mapu. apply primProp_test_prim.
    eapply tPrimProp_impl;
      [exact (tPrimProp_prod X (test_prim_primProp ltac:(eassumption)))|].
    intros x [ih hx]. eapply (ih _ _ _ []); eauto.
Qed.

Lemma guarded_lambdas_inst Σ rarg t :
  forall ρ ρ' σ, inst_ok Σ ρ ρ' σ ->
  guarded_lambdas Σ ρ rarg t -> guarded_lambdas Σ ρ' rarg (inst σ t).
Proof.
  induction rarg in t |- *; intros ρ ρ' σ hσ;
    destruct t; cbn; try discriminate; intros; rtoProp.
  - repeat split.
    + eapply (guarded_inst Σ _ _ _ _ []); eauto.
    + eapply (guarded_inst Σ _ (Large :: ρ) (Large :: ρ') _ []); eauto.
      apply inst_ok_cons; auto. exact I.
    + eapply (guarded_inst Σ _ (Large :: ρ) (Large :: ρ') _ []); eauto.
      apply inst_ok_cons; auto. exact I.
  - repeat split.
    + eapply (guarded_inst Σ _ _ _ _ []); eauto.
    + eapply (guarded_inst Σ _ (NoInfo :: ρ) (NoInfo :: ρ') _ []); eauto.
      apply inst_ok_cons; auto. exact I.
    + eapply IHrarg; eauto. apply inst_ok_cons; auto. exact I.
Qed.

Lemma guarded_fix_inst Σ mfix σ :
  guarded_fix Σ mfix ->
  guarded_fix Σ (map (map_def (inst σ) (inst (up #|mfix| σ))) mfix).
Proof.
  unfold guarded_fix. rw fix_specs_map forallb_map. intros h.
  eapply All_forallb'; [exact (forallb_All _ _ h)|]. intros d hd. cbn.
  have hok : inst_ok Σ (fix_specs mfix ++ []) (fix_specs mfix ++ [])
    (up #|fix_specs mfix| σ).
  { apply inst_ok_shift; [reflexivity|intros i; apply spec_le_refl|].
    intros i. rw spec_at_nil. split.
    - apply guarded_norec. intros j. rw spec_at_nil. exact I.
    - apply spec_le_noinfo, spec_of_not_rec. }
  rw app_nil_r fix_specs_length in hok.
  exact (guarded_lambdas_inst Σ _ _ _ _ _ hok hd).
Qed.

(** ** Universe instances *)

Lemma guard_app_head_subst_instance u t :
  guard_app_head (subst_instance u t) = subst_instance u (guard_app_head t).
Proof. induction t; cbn; auto. Qed.

Lemma is_strict_subst_instance ρ u t :
  is_strict ρ (subst_instance u t) = is_strict ρ t.
Proof.
  unfold is_strict. rw guard_app_head_subst_instance.
  destruct (guard_app_head t); reflexivity.
Qed.

Lemma spec_of_subst_instance ρ u t :
  spec_of ρ (subst_instance u t) = spec_of ρ t.
Proof.
  destruct t; try reflexivity.
  all:unfold spec_of at 2; rw -(is_strict_subst_instance ρ u); reflexivity.
Qed.

Lemma guarded_subst_instance Σ u t : forall ρ stk,
  guarded Σ ρ stk t ->
  guarded Σ ρ (map (subst_instance u) stk) (subst_instance u t).
Proof.
  induction t using term_forall_list_ind; intros ρ stk;
    cbn [guarded subst_instance subst_instance_constr]; intros; rtoProp.
  all: try reflexivity.
  - destruct spec_at; auto. rw nth_error_map.
    destruct (nth_error stk _); cbn in *; auto.
    now rw is_strict_subst_instance.
  - rw forallb_map. solve_all; close_ih.
  - split; [eapply (IHt1 _ [])|eapply (IHt2 _ [])]; eauto.
  - repeat split; [eapply (IHt1 _ [])|eapply (IHt2 _ [])|eapply (IHt3 _ [])]; eauto.
  - rw spec_of_subst_instance.
    repeat split;
      [eapply (IHt1 _ [])|eapply (IHt2 _ [])|eapply (IHt3 _ [])|eapply (IHt4 _ [])];
      eauto.
  - repeat split; [eapply (IHt1 _ []); eauto|eapply (IHt2 _ []); eauto
                  |eapply (IHt4 _ []); eauto|].
    eapply (IHt3 _ (t4 :: stk)); eauto.
  - rw forallb_map. solve_all; close_ih.
  - rw forallb_map. solve_all; close_ih.
  - destruct X as [hpars [hinds [_ hret]]].
    rw spec_of_subst_instance.
    repeat split.
    + rw forallb_map. solve_all; close_ih.
    + rw forallb_map. solve_all; close_ih.
    + now apply (hret _ []).
    + eapply (IHt _ []); eauto.
    + match goal with h : is_true (_ 0 l) |- _ => revert h end.
      generalize 0.
      induction X0 as [|br brs [_ hbr] hbrs IH]; intros n; cbn; auto.
      move/andP => [hb hrest]. apply/andP; split; [|now apply IH].
      now apply (hbr _ []).
  - split; [rw forallb_map; solve_all; close_ih|eapply (IHt _ []); eauto].
  - rw length_map forallb_map. unfold tFixProp in X.
    eapply All_forallb'; [eapply All_mix; [exact X|exact (forallb_All _ _ H)]|].
    intros d [[ht hb] hd]. cbn. move/andP: hd => [h1 h2]. apply/andP; split.
    + eapply (ht _ []); eauto.
    + eapply (hb _ []); eauto.
  - rw length_map forallb_map. unfold tFixProp in X.
    eapply All_forallb'; [eapply All_mix; [exact X|exact (forallb_All _ _ H)]|].
    intros d [[ht hb] hd]. cbn. move/andP: hd => [h1 h2]. apply/andP; split.
    + eapply (ht _ []); eauto.
    + eapply (hb _ []); eauto.
  - rw test_prim_mapu. apply primProp_test_prim.
    eapply tPrimProp_impl;
      [exact (tPrimProp_prod X (test_prim_primProp ltac:(eassumption)))|].
    intros x [ih hx]. eapply (ih _ []); eauto.
Qed.

Lemma guarded_lambdas_subst_instance Σ u rarg t : forall ρ,
  guarded_lambdas Σ ρ rarg t -> guarded_lambdas Σ ρ rarg (subst_instance u t).
Proof.
  induction rarg in t |- *; intros ρ; destruct t; cbn; try discriminate;
    intros; rtoProp.
  - repeat split; eapply (guarded_subst_instance Σ u _ _ []); eauto.
  - repeat split; [eapply (guarded_subst_instance Σ u _ _ []); eauto
                  |eapply (guarded_subst_instance Σ u _ _ []); eauto|eapply IHrarg; eauto].
Qed.

Lemma guarded_fix_subst_instance Σ mfix u :
  guarded_fix Σ mfix -> guarded_fix Σ (subst_instance_mfix mfix u).
Proof.
  unfold guarded_fix, subst_instance_mfix.
  have -> : fix_specs (map (map_def_su (subst_instance_sort u) (subst_instance u)
                                         (subst_instance u)) mfix) = fix_specs mfix.
  { unfold fix_specs. now rw map_map. }
  rw forallb_map. intros h.
  eapply All_forallb'; [exact (forallb_All _ _ h)|]. intros d hd. cbn.
  now apply guarded_lambdas_subst_instance.
Qed.

(** ** Environments *)

Lemma ra_le_lookup_agree Σ Σ' : lookup_agree Σ Σ' -> ra_le Σ Σ'.
Proof.
  intros [_ hlook _ _] ind c m. unfold recursive_position.
  destruct (lookup_env Σ _) eqn:e; [|discriminate].
  now rw (hlook _ _ e).
Qed.

Lemma ra_le_arities_env Σ kn md : ra_le (arities_env Σ kn md).1 Σ.1.
Proof.
  intros ind c m. unfold recursive_position, arities_env, lookup_env; cbn.
  destruct (eqb_spec (inductive_mind ind) kn); auto.
  cbn. rw nth_error_map.
  destruct (nth_error (ind_bodies md) _); cbn; [|discriminate].
  now destruct c.
Qed.

(** ** The properties *)

Lemma guard_iff b Σ Γ mfix :
  guard b Σ Γ mfix <-> structural_guard b Σ.1 mfix.
Proof. exact (Guard.guard_spec b Σ Γ mfix). Qed.

Module GuardCorrect : GuardCorrectSig.
  Lemma guard_checking_correct `{checker_flags} : GuardCheckerCorrect.
  Proof.
    constructor; intros;
      match goal with h : guard _ _ _ _ |- _ => apply guard_iff in h end;
      apply guard_iff; destruct b; cbn [structural_guard fst] in *; try discriminate;
      unfold inst_mfix, rename_mfix.
    - eapply guarded_fix_env; [eapply ra_le_lookup_agree|]; eassumption.
    - eapply guarded_fix_env; [apply ra_le_arities_env|eassumption].
    - assumption.
    - now apply guarded_fix_subst_instance.
    - now apply guarded_fix_inst.
    - now apply guarded_fix_rename.
  Qed.
End GuardCorrect.
