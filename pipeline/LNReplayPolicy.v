(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
Import ListNotations.

(** The same branches run in the native hooks. State tokens sequence table
    operations even when the native implementation uses unit and mutation. *)
Definition replay {A S R} (known : option A) (verify : bool)
    (reference : S -> A) (store : A -> S -> S) (hit : S -> S)
    (check : A -> A -> S -> S) (finish : A -> S -> R) (s : S) : R :=
  match known with
  | None => let fresh := reference s in finish fresh (store fresh s)
  | Some old =>
      let s := hit s in
      if verify then let fresh := reference s in finish fresh (check old fresh s)
      else finish old s
  end.

(** Renaming has no hit counter and returns the result directly.
    Pass the destination and key separately so the native loop does not
    allocate a store closure on each visited node. *)
Definition replay_at {A S T K} (known : option A) (verify : bool)
    (reference : S -> A) (store : T -> K -> A -> S -> S)
    (table : T) (key : K) (check : A -> A -> S -> S) (finish : A -> S -> A) (s : S) : A :=
  match known with
  | None => let fresh := reference s in
      finish fresh (store table key fresh s)
  | Some old => if verify then let fresh := reference s in
      finish fresh (check old fresh s)
    else finish old s
  end.

Lemma replay_at_eq {A S T K} known verify (reference : S -> A)
    (store : T -> K -> A -> S -> S) table key check s :
  replay_at known verify reference store table key check (fun a _ => a) s =
  replay known verify reference (store table key) (fun x => x) check (fun a _ => a) s.
Proof. destruct known, verify; reflexivity. Qed.

Definition retain {A S} (owner_matches full : S -> bool) (keep : A -> bool)
    (clear : S -> S) (put : A -> S -> S) (a : A) (s : S) :=
  if owner_matches s && keep a then put a (if full s then clear s else s) else s.

Definition at_capacity (capacity size : nat) := capacity <=? size.

(** A finite-map replacement adds at most one entry, while clear empties
    the table. Disabled retention and scope changes preserve the bound. *)
Lemma retain_bounded {A State} (measure : State -> nat) capacity owner_matches keep
    (clear : State -> State) (put : A -> State -> State) a s :
  0 < capacity -> measure s <= capacity ->
  (forall s', measure (clear s') = 0) ->
  (forall x s', measure (put x s') <= S (measure s')) ->
  measure (retain owner_matches (fun s' => at_capacity capacity (measure s'))
    keep clear put a s) <= capacity.
Proof.
  intros P B C I. unfold retain. destruct (owner_matches s && keep a); auto.
  unfold at_capacity. destruct (capacity <=? measure s) eqn:E.
  - specialize (I a (clear s)). rewrite C in I. lia.
  - apply Nat.leb_gt in E. specialize (I a s). lia.
Qed.

(** The lookup and store have the usual finite-map contract. [observed] may
    be a partial computation's graph: this proof assumes no totality.
    Clear, scope change, eviction and replacement by a nested request can all
    occur between lookups. *)
Section Table.
  Context {K A : Type}.
  Variable observed : K -> A -> Prop.
  Definition valid (t : K -> option A) :=
    forall k a, t k = Some a -> observed k a.

  Lemma empty_valid : valid (fun _ => None).
  Proof. intros k a H; discriminate. Qed.

  Lemma forget_valid t t' :
    valid t -> (forall k a, t' k = Some a -> t k = Some a) -> valid t'.
  Proof. intros V F k a E. exact (V _ _ (F _ _ E)). Qed.

  Variable eq_key : K -> K -> bool.
  Hypothesis eq_key_sound : forall x y, eq_key x y = true -> x = y.
  Definition insert t k (a : A) k' := if eq_key k' k then Some a else t k'.

  Lemma insert_valid t k a :
    valid t -> observed k a -> valid (insert t k a).
  Proof.
    intros V H k' a'. unfold insert. destruct (eq_key k' k) eqn:E.
    - intros [= <-]. now rewrite (eq_key_sound _ _ E).
    - apply V.
  Qed.

  Inductive history : (K -> option A) -> Prop :=
  | start : history (fun _ => None)
  | evict t t' : history t -> (forall k a, t' k = Some a -> t k = Some a) -> history t'
  | complete t k a : history t -> observed k a -> history (insert t k a).

  Definition last_lookup (entry : option (K * A)) k :=
    match entry with Some (old, a) => if eq_key k old then Some a else None | None => None end.

  Lemma last_history entry :
    (forall k a, entry = Some (k,a) -> observed k a) -> history (last_lookup entry).
  Proof.
    intros O. destruct entry as [[k a]|]; [|apply start].
    change (history (insert (fun _ => None) k a)). apply complete; [apply start|].
    apply O. reflexivity.
  Qed.

  Theorem history_valid t : history t -> valid t.
  Proof. induction 1; eauto using empty_valid, forget_valid, insert_valid. Qed.

  Theorem retain_history t k a owner_matches full keep :
    history t -> observed k a ->
    history (retain owner_matches full keep (fun _ _ => None)
      (fun ans t' => insert t' k ans) a t).
  Proof.
    intros H O. unfold retain. destruct (owner_matches t && keep a); auto.
    apply complete; auto. destruct (full t); auto using start.
  Qed.

  Theorem replay_observed {S} t k verify (reference : S -> A) store hit check s :
    valid t -> (forall s', observed k (reference s')) ->
    observed k (replay (t k) verify reference store hit check (fun a _ => a) s).
  Proof.
    intros V H. unfold replay. destruct (t k) as [a|] eqn:E; [destruct verify|]; auto.
  Qed.
End Table.

(** Native identifiers distinguish scopes and their interned environments and
    contexts. Each equality parameter only needs positive answers to be sound. *)
Section Keys.
  Context {Scope Id Param N Term : Type}.
  Record request := Request {
    owner : Scope; environment : Id; context : Id; options : list Param;
    opening : option (N * N * option Id); subject : Term; other : option Term
  }.
  Definition opt_eq {X} (eq : X -> X -> bool) (x y : option X) :=
    match x,y with Some a,Some b => eq a b | None,None => true | _,_ => false end.
  Fixpoint params_eq (eq : Param -> Param -> bool) (xs ys : list Param) :=
    match xs,ys with
    | [],[] => true | x::xs,y::ys => eq x y && params_eq eq xs ys | _,_ => false end.
  Variables (scope_eq : Scope -> Scope -> bool) (id_eq : Id -> Id -> bool)
    (param_eq : Param -> Param -> bool) (n_eq : N -> N -> bool) (term_eq : Term -> Term -> bool).
  Definition opening_eq (x y : N * N * option Id) :=
    let '(s,d,c) := x in let '(s',d',c') := y in
    n_eq s s' && n_eq d d' && opt_eq id_eq c c'.
  Definition matches x y :=
    term_eq (subject x) (subject y) && opt_eq term_eq (other x) (other y) &&
    scope_eq (owner x) (owner y) && id_eq (environment x) (environment y) &&
    id_eq (context x) (context y) && opt_eq opening_eq (opening x) (opening y) &&
    params_eq param_eq (options x) (options y).
  Definition sound {X} (eq : X -> X -> bool) := forall x y, eq x y = true -> x = y.
  Lemma opt_sound {X} (eq : X -> X -> bool) : sound eq -> sound (opt_eq eq).
  Proof. intros H [x|] [y|]; simpl; intros E; try discriminate; auto. now rewrite (H _ _ E). Qed.
  Lemma params_sound : sound param_eq -> sound (params_eq param_eq).
  Proof.
    intros H xs. induction xs as [|x xs IH]; intros [|y ys]; simpl; try discriminate; auto.
    rewrite andb_true_iff. intros [E F]. now rewrite (H _ _ E), (IH _ F).
  Qed.
  Lemma matches_sound :
    sound scope_eq -> sound id_eq -> sound param_eq -> sound n_eq -> sound term_eq -> sound matches.
  Proof.
    intros Sc Ids Pa Ns Te.
    assert (O : sound opening_eq).
    { intros [[s d] c] [[s' d'] c']. unfold opening_eq. rewrite !andb_true_iff.
      intros [[E F] G]. now rewrite (Ns _ _ E), (Ns _ _ F), (opt_sound _ Ids _ _ G). }
    intros [s e c p o a b] [s' e' c' p' o' a' b']. unfold matches; simpl.
    rewrite !andb_true_iff. intros [[[[[[A B] S] E] C] D] P].
    now rewrite (Sc _ _ S), (Ids _ _ E), (Ids _ _ C), (params_sound Pa _ _ P),
      (opt_sound _ O _ _ D), (Te _ _ A), (opt_sound _ Te _ _ B).
  Qed.
End Keys.

(** Both producers retain their validators and the current staged view. *)
Definition producer_eq {P} (eq : P -> P -> bool)
    (x y : (bool * (P * P)) * option P) :=
  let '((shortcut,(s,i)),g) := x in let '((shortcut',(s',i')),g') := y in
  Bool.eqb shortcut shortcut' && eq s s' && eq i i' && opt_eq eq g g'.
Lemma producer_eq_sound {P} (eq : P -> P -> bool) :
  sound eq -> sound (producer_eq eq).
Proof.
  intros H [[b [s i]] g] [[b' [s' i']] g']. unfold producer_eq.
  rewrite !andb_true_iff. intros [[[B E] F] G].
  apply Bool.eqb_prop in B. now rewrite B, (H _ _ E), (H _ _ F), (opt_sound _ H _ _ G).
Qed.

Record registration_key (P Name : Type) := RegistrationKey {
  producer : (bool * (P * P)) * option P;
  reg_environment : P; reg_universes : P; natural : Name; boolean : Name
}.
Arguments producer {_ _}. Arguments reg_environment {_ _}. Arguments reg_universes {_ _}.
Arguments natural {_ _}. Arguments boolean {_ _}.
Definition registration_matches {P Name} (ptr : P -> P -> bool) (name : Name -> Name -> bool)
    (x y : registration_key P Name) :=
  producer_eq ptr (producer x) (producer y) && ptr (reg_environment x) (reg_environment y) &&
  ptr (reg_universes x) (reg_universes y) && name (natural x) (natural y) &&
  name (boolean x) (boolean y).
Lemma registration_matches_sound {P Name} (ptr : P -> P -> bool) (name : Name -> Name -> bool) :
  sound ptr -> sound name -> sound (registration_matches ptr name).
Proof.
  intros Poke N [p d u i b] [p' d' u' i' b']. unfold registration_matches; simpl.
  rewrite !andb_true_iff. intros [[[[A B] C] D] E].
  now rewrite (producer_eq_sound _ Poke _ _ A), (Poke _ _ B), (Poke _ _ C), (N _ _ D), (N _ _ E).
Qed.

(** Direct metadata lookup vs the previous bounded binary search. [None]
    represents a disabled summary, noncanonical syntax or overflow. *)
Definition word_cutoff (unknown summary : Z) :=
  if (summary <? 0)%Z || (summary =? unknown)%Z then None else Some summary.
Lemma word_cutoff_exact unknown summary cutoff :
  word_cutoff unknown summary = Some cutoff <->
  (0 <= summary)%Z /\ summary <> unknown /\ cutoff = summary.
Proof.
  unfold word_cutoff. destruct ((summary <? 0)%Z || (summary =? unknown)%Z) eqn:E.
  - apply orb_true_iff in E. split; [discriminate|]. intros [H [U _]].
    destruct E as [N|B]; [apply Z.ltb_lt in N; lia|apply Z.eqb_eq in B; contradiction].
  - apply orb_false_iff in E as [N U]. apply Z.ltb_ge in N. apply Z.eqb_neq in U.
    split; [intros [= ->]; auto|intros [_ [_ ->]]; reflexivity].
Qed.
Definition closed_at (summary : option nat) bound :=
  match summary with Some n => n <=? bound | None => false end.
Fixpoint search fuel (test : nat -> bool) lo hi :=
  match fuel with
  | 0 => lo
  | S f => if lo <? hi then
      let mid := (lo + hi) / 2 in
      if test mid then search f test lo mid else search f test (S mid) hi
    else lo
  end.
Lemma search_exact fuel n lo hi :
  lo <= n <= hi -> hi - lo <= fuel ->
  search fuel (closed_at (Some n)) lo hi = n.
Proof.
  revert lo hi. induction fuel as [|f IH]; intros lo hi H B; cbn [search closed_at]; [lia|].
  destruct (lo <? hi) eqn:E; [apply Nat.ltb_lt in E|apply Nat.ltb_ge in E; lia].
  assert (M := Nat.div_mod (lo+hi) 2 ltac:(lia)).
  assert (R := Nat.mod_upper_bound (lo+hi) 2 ltac:(lia)).
  destruct (n <=? (lo+hi)/2) eqn:C; [apply Nat.leb_le in C|apply Nat.leb_gt in C];
    apply IH; lia.
Qed.

Definition cover {X} (size : unit -> nat) (drop : nat -> X -> X) (empty locals : X)
    (left right : option nat) :=
  match left,right with
  | Some l,Some r =>
      let wanted := Nat.pred (Nat.max l r) in
      if wanted =? 0 then empty else drop (size tt - wanted) locals
  | _,_ => locals
  end.
Definition old_cover {X} (locals : list X) l r :=
  let size := length locals in let bound := S size in
  if (size =? 0) || negb (closed_at l bound && closed_at r bound) then locals
  else let cutoff s := search bound (closed_at s) 0 bound in
       let wanted := Nat.pred (Nat.max (cutoff l) (cutoff r)) in
       if size <=? wanted then locals else skipn (size-wanted) locals.

Theorem cover_exact {X} (locals : list X) l r :
  cover (fun _ => length locals) (@skipn X) [] locals l r = old_cover locals l r.
Proof.
  unfold old_cover, cover. destruct locals as [|x xs].
  - destruct l as [l|], r as [r|]; simpl; auto. destruct (Nat.pred (Nat.max l r) =? 0); auto.
  - set (size := length (x::xs)). assert (Hsize : size <> 0) by (unfold size; simpl; lia).
    rewrite (proj2 (Nat.eqb_neq _ _) Hsize). simpl orb.
    destruct l as [l|], r as [r|]; cbn [closed_at]; try reflexivity.
    2: now rewrite andb_false_r.
    destruct ((l <=? S size) && (r <=? S size)) eqn:B; simpl negb.
    + apply andb_true_iff in B as [L R]. apply Nat.leb_le in L,R.
      rewrite !search_exact by lia.
      destruct (Nat.pred (Nat.max l r) =? 0) eqn:Z.
      * apply Nat.eqb_eq in Z. rewrite Z, Nat.sub_0_r.
        rewrite (proj2 (Nat.leb_gt size 0) ltac:(lia)). symmetry. apply skipn_all.
      * destruct (size <=? Nat.pred (Nat.max l r)) eqn:C; auto.
        apply Nat.leb_le in C. rewrite (proj2 (Nat.sub_0_le _ _) C). reflexivity.
    + apply andb_false_iff in B. assert (size <= Nat.pred (Nat.max l r)).
      { destruct B as [B|B]; apply Nat.leb_gt in B; lia. }
      rewrite (proj2 (Nat.eqb_neq (Nat.pred (Nat.max l r)) 0) ltac:(lia)), (proj2 (Nat.sub_0_le _ _) H). reflexivity.
Qed.

Definition chain {S} (cleanup previous : S -> S) (s : S) := previous (cleanup s).
Fixpoint callbacks {S} (registered : list (S -> S)) (s : S) :=
  match registered with [] => s | f::fs => callbacks fs (f s) end.
Lemma register_cleanup {S} (cleanup : S -> S) previous registered :
  (forall s, previous s = callbacks registered s) ->
  forall s, chain cleanup previous s = callbacks (cleanup::registered) s.
Proof. unfold chain; simpl; auto. Qed.

(** LN names count from the outside, starting at one. Walk the unary
    name and the context together, stopping at the end of either one.
    Only the length of an actual suffix is used as a machine index.
    A name of zero indexes one past the end and therefore also fails. *)
Fixpoint outer_offset {A Name} (zero : Name -> bool) (pred : Name -> Name)
    (xs rest : list A) (name : Name) : option A :=
  if zero name then nth_error xs (length rest)
  else match rest with
       | [] => None
       | _ :: tail => outer_offset zero pred xs tail (pred name)
       end.

Definition outer_lookup {A Name} zero pred (xs : list A) (name : Name) :=
  outer_offset zero pred xs xs name.

Lemma outer_offset_exact {A} (xs rest : list A) n :
  outer_offset (Nat.eqb 0) Nat.pred xs rest n =
  if n <=? length rest then nth_error xs (length rest - n) else None.
Proof.
  revert n. induction rest as [|x rest IH]; intros [|n]; cbn;
    try reflexivity; try apply IH.
Qed.

Lemma outer_lookup_exact {A} (xs : list A) n :
  outer_lookup (Nat.eqb 0) Nat.pred xs n =
  if (0 <? n) && (n <=? length xs) then nth_error xs (length xs - n) else None.
Proof.
  unfold outer_lookup. rewrite outer_offset_exact.
  destruct n; [|reflexivity]. rewrite Nat.sub_0_r.
  apply nth_error_None. lia.
Qed.

(** A direct slot is used only for the exact successor of a small
    index. Saturation is outside the table. *)
Definition small_index (capacity bound : nat) := bound <=? capacity.

(** The support pass counts successors starting at one. Once it
    saturates it returns the out-of-range sentinel, never a small key. *)
Fixpoint rel_bound (limit unknown acc i : nat) :=
  match i with
  | O => acc
  | S j => if acc <? limit then rel_bound limit unknown (S acc) j
           else unknown
  end.

Lemma rel_bound_spec limit unknown acc i :
  acc <= limit ->
  rel_bound limit unknown acc i =
    if acc + i <=? limit then acc + i else unknown.
Proof.
  revert acc. induction i as [|i IH]; intros acc H; cbn [rel_bound].
  - rewrite Nat.add_0_r, (proj2 (Nat.leb_le _ _) H). reflexivity.
  - destruct (acc <? limit) eqn:E.
    + apply Nat.ltb_lt in E. rewrite IH by lia. now replace (S acc + i) with (acc + S i) by lia.
    + apply Nat.ltb_ge in E. rewrite (proj2 (Nat.leb_gt _ _)) by lia. reflexivity.
Qed.

Lemma small_rel_exact capacity limit unknown i :
  1 <= limit -> capacity < unknown ->
  let bound := rel_bound limit unknown 1 i in
  small_index capacity bound = true -> bound = S i.
Proof.
  intros L H. rewrite rel_bound_spec by assumption. change (1 + i) with (S i).
  destruct (S i <=? limit); [reflexivity|].
  unfold small_index. intro E. apply Nat.leb_le in E. lia.
Qed.

(** The native table contains one shared unary value per length.
    Large lengths are still computed by the original extraction. *)
Lemma shared_length_exact {A} (xs : list A) (capacity : nat) (table : nat -> nat) :
  (forall n, n <= capacity -> table n = n) ->
  (if small_index capacity (length xs) then table (length xs) else length xs)
  = length xs.
Proof.
  intro H. unfold small_index. destruct (_ <=? _) eqn:E; [|reflexivity].
  apply H, Nat.leb_le, E.
Qed.

(** Prefix comparison on two compact slices. The native caller supplies a
    byte comparison at a relative offset, never beyond either slice. *)
Fixpoint prefix_at (same : nat -> bool) (offset remaining : nat) : bool :=
  match remaining with
  | O => true
  | S k => if same offset then prefix_at same (S offset) k else false
  end.

Definition slice_prefix (same : nat -> bool) (m n : nat) :=
  if m <=? n then prefix_at same 0 m else false.

Lemma prefix_at_spec same i m :
  prefix_at same i m = true <-> forall j, j < m -> same (i + j) = true.
Proof.
  revert i. induction m as [|m IH]; intros i; simpl.
  - split; [intros; lia | reflexivity].
  - destruct (same i) eqn:E.
    + rewrite IH. split.
      * intros H [|j] Hj.
        -- now rewrite Nat.add_0_r.
        -- rewrite Nat.add_succ_r. apply (H j). lia.
      * intros H j Hj. specialize (H (S j) ltac:(lia)).
        now rewrite Nat.add_succ_r in H.
    + split; [discriminate | intros H].
      specialize (H 0 ltac:(lia)). now rewrite Nat.add_0_r, E in H.
Qed.

Lemma slice_prefix_spec same m n :
  slice_prefix same m n = true <->
  m <= n /\ forall j, j < m -> same j = true.
Proof.
  unfold slice_prefix. destruct (m <=? n) eqn:E.
  - apply Nat.leb_le in E. rewrite prefix_at_spec. simpl. tauto.
  - apply Nat.leb_gt in E. split; [discriminate | intros [H _]; lia].
Qed.

(** Simultaneous substitution. The array reader is used only in bounds.
    Use the original relative index below the binder cutoff. *)
Definition inst_index {A R : Type} (size : nat) (get : nat -> A)
  (k i : nat) (keep : nat -> R) (lift_arg : A -> R) :=
  if k <=? i then
    let j := i - k in
    if j <? size then lift_arg (get j) else keep (i - size)
  else keep i.

Lemma inst_index_exact {A R : Type} (args : list A) (get : nat -> A)
  (k i : nat) (keep : nat -> R) (lift_arg : A -> R) :
  (forall j, j < length args -> nth_error args j = Some (get j)) ->
  inst_index (length args) get k i keep lift_arg =
    if k <=? i then
      match nth_error args (i-k) with
      | Some x => lift_arg x
      | None => keep (i - length args)
      end
    else keep i.
Proof.
  intro read. unfold inst_index. destruct (k <=? i); [|reflexivity].
  destruct (i-k <? length args) eqn:E.
  - apply Nat.ltb_lt in E. now rewrite (read _ E).
  - apply Nat.ltb_ge in E. apply nth_error_None in E. now rewrite E.
Qed.

(** Inserting a substitution argument at the root needs no lifting.
    Under a binder, test only the argument actually selected. *)
Definition inst_arg {A : Type} (k : nat) (closed : A -> bool)
    (lift_arg : A -> A) (a : A) :=
  if (k =? 0) || closed a then a else lift_arg a.

Lemma inst_arg_exact {A : Type} (k : nat) (closed : A -> bool)
    (lift_arg : A -> A) (a : A) :
  (k = 0 -> lift_arg a = a) ->
  (closed a = true -> lift_arg a = a) ->
  inst_arg k closed lift_arg a = lift_arg a.
Proof.
  intros root safe. unfold inst_arg.
  destruct (k =? 0) eqn:E.
  - apply Nat.eqb_eq in E. symmetry. apply root, E.
  - destruct (closed a) eqn:C; [symmetry; apply safe; reflexivity|reflexivity].
Qed.

Definition inst_select {A : Type} (size : nat) (get : nat -> A)
    (k i : nat) (keep : nat -> A) (closed : A -> bool) (lift_arg : A -> A) :=
  inst_index size get k i keep (inst_arg k closed lift_arg).

(** Pass the vector, source and lifting context separately. In native code
    this avoids partial applications at each variable. A shifted entry is
    optional and must denote the very same lift as the general callback. *)
Definition inst_at {A V S K : Type} (get : V -> nat -> A) (vector : V)
    (size k i : nat) (keep : A -> nat -> nat -> A) (source : A)
    (shifted : nat -> A -> option A) (lift : S -> K -> K -> A -> A)
    (state : S) (depth zero : K) :=
  inst_index size (get vector) k i (keep source i)
    (fun a => if k =? 0 then a else
              match shifted k a with
              | Some x => x
              | None => lift state depth zero a
              end).

(** In conversion's type reader, consuming a visible product need not
    traverse its codomain yet. The newest argument is raw. Older arguments
    have already had their application spines normalized once. *)
Module DelayedSpine.
Section Reader.
  Context {T R : Type} (codomain : T -> option T)
    (subst : list T -> T -> T) (head : T -> R)
    (bind : R -> (T -> R) -> R) (ret : option T -> R).

  Definition force (pending : list T) (body : T) :=
    match pending with [] => body | _ => subst pending body end.

  Definition push (a : T) (pending : list T) :=
    match pending with
    | [] => [a]
    | newest :: older => a :: subst [] newest :: older
    end.

  Fixpoint apply_pending (pending : list T) (body : T) (args : list T) : R :=
    match args with
    | [] => ret (Some (force pending body))
    | a :: rest =>
        match codomain body with
        | Some b => apply_pending (push a pending) b rest
        | None =>
            bind (head (force pending body)) (fun exposed =>
              match codomain exposed with
              | Some b => apply_pending [a] b rest
              | None => ret None
              end)
        end
    end.

  (** Retain the original sequence of requests for arbitrary head readers. *)
  Fixpoint apply_eager (body : T) (args : list T) : R :=
    match args with
    | [] => ret (Some body)
    | a :: rest =>
        bind (head body) (fun exposed =>
          match codomain exposed with
          | Some b => apply_eager (subst [a] b) rest
          | None => ret None
          end)
    end.
End Reader.
End DelayedSpine.

(** Probe for an application using its transformed children before
    allocating a list or a syntax node. The index and hash are hints. *)
Module AppSpine.
Section Search.
  Context {A : Type}.
  Variable get : nat -> option A.
  Variable next : nat -> nat.
  Variable matches : A -> bool.
  Variable build : unit -> A.
  Variable insert : nat -> A -> A.
  Fixpoint probe_spec (i fuel : nat) : A :=
    match get i with
    | None => insert i (build tt)
    | Some old => if matches old then old else
      match fuel with O => build tt | S n => probe_spec (next i) n end
    end.
  (** The native counter is an integer. A structural match on it extracts
      to an eliminator with two closures per collision. Recursing on the
      erased accessibility proof lets the loop test the counter directly. *)
  Definition probe_step (fuel : nat)
      (go : forall n, (n < fuel)%nat -> nat -> A) (i : nat) : A :=
    match get i with
    | None => insert i (build tt)
    | Some old => if matches old then old else
      (if Nat.eqb fuel 0 as b return (Nat.eqb fuel 0 = b -> A)
       then fun _ => build tt
       else fun h => go (fuel - 1)%nat (ltac:(apply Nat.eqb_neq in h; lia)) (next i)) eq_refl
    end.

  Definition probe (i fuel : nat) : A :=
    Fix lt_wf (fun _ => nat -> A) (probe_step) fuel i.

  Lemma probe_spec_eq (i fuel : nat) :
    probe i fuel = probe_spec i fuel.
  Proof.
    unfold probe, Fix. generalize (lt_wf fuel). revert i.
    induction fuel as [|n IH]; intros i acc; rewrite <- Fix_F_eq;
      unfold probe_step at 1; cbn [probe_spec]; destruct (get i) as [old|]; try reflexivity;
      destruct (matches old); try reflexivity.
    destruct n; apply IH.
  Qed.

  Lemma probe_exact answer i fuel :
    build tt = answer ->
    (forall x, matches x = true -> x = answer) ->
    (forall j x, insert j x = x) -> probe i fuel = answer.
  Proof.
    intros fresh exact_hit put. rewrite probe_spec_eq. revert i. induction fuel; intro i;
      cbn [probe_spec]; destruct (get i) as [x|]; try now rewrite put.
    all: destruct (matches x) eqn:H; auto.
  Qed.
End Search.

(** A hit must account for the entire argument list, including its end. *)
Fixpoint matches_from {A : Type} (eq : A -> A -> bool)
    (read : nat -> A) (limit i : nat) (xs : list A) : bool :=
  match xs with
  | [] => i =? limit
  | x :: rest => (i <? limit) && eq x (read i) &&
                  matches_from eq read limit (S i) rest
  end.

Lemma matches_exact {A : Type} (eq : A -> A -> bool)
    (read : nat -> A) (limit i : nat) (xs ys : list A) :
  (forall x y, eq x y = true -> x = y) ->
  i + length ys = limit ->
  (forall j, j < length ys -> nth_error ys j = Some (read (i+j))) ->
  matches_from eq read limit i xs = true -> xs = ys.
Proof.
  intros sound. revert i ys. induction xs as [|x xs ih]; intros i [|y ys] len contents ok;
    cbn [length] in len; cbn [matches_from] in ok; try reflexivity.
  - apply Nat.eqb_eq in ok. lia.
  - repeat rewrite andb_true_iff in ok. destruct ok as [[lt _] _].
    apply Nat.ltb_lt in lt. lia.
  - repeat rewrite andb_true_iff in ok. destruct ok as [[lt same] tail].
    specialize (sound _ _ same). pose proof (contents 0 (Nat.lt_0_succ _)) as first.
    rewrite Nat.add_0_r in first. cbn in first. f_equal; [congruence|].
    apply (ih (S i)); [lia| |exact tail].
    intros j bound. replace (S i + j) with (i + S j) by lia.
    exact (contents (S j) (proj1 (Nat.succ_lt_mono _ _) bound)).
Qed.
End AppSpine.

(** Each completed recursive substitution records which argument positions
    its source inspected. A set bit names an index in the substitution list,
    independently of the binder depth. Negative one conservatively selects
    every position. Length matters even for variables beyond the vector. *)
Module SubstReads.
Definition agrees {A : Type} (m : Z) (xs ys : list A) :=
  length xs = length ys /\
  forall i, Z.testbit m (Z.of_nat i) = true -> nth_error xs i = nth_error ys i.

Definition advance (m : Z) := (m / 2)%Z.
Fixpoint compatible {A : Type} (same : A -> A -> bool)
    (tail : list A -> list A -> bool) (m : Z) (xs ys : list A) : bool :=
  if tail xs ys then true else
  match xs, ys with
  | [], [] => true
  | x :: l, y :: r =>
     (negb (Z.odd m) || same x y) && compatible same tail (advance m) l r
  | _, _ => false
  end.

Lemma compatible_exact {A : Type} same tail m (xs ys : list A) :
  (forall x y, same x y = true -> x = y) ->
  (forall x y, tail x y = true -> x = y) ->
  compatible same tail m xs ys = true -> agrees m xs ys.
Proof.
  intros eq elt. induction xs as [|x xs IH] in m, ys |- *;
    cbn [compatible]; destruct (tail _ _) eqn:T.
  all: try solve [apply elt in T; subst ys; intros; split; auto].
  - destruct ys; [intros; split; auto | discriminate].
  - destruct ys as [|y ys]; [discriminate|].
    rewrite andb_true_iff. intros [first rest].
    destruct (IH _ _ rest) as [len same_tail].
    split; [cbn; congruence |]. intros [|i] bit.
    + change (Z.testbit m 0 = true) in bit. rewrite Z.bit0_odd in bit.
      rewrite bit in first. cbn in first. now rewrite (eq _ _ first).
    + cbn [nth_error]. apply same_tail. unfold advance.
      rewrite Z.div2_bits by lia. now rewrite Nat2Z.inj_succ in bit.
Qed.

Lemma join {A : Type} m n (xs ys : list A) :
  agrees (Z.lor m n) xs ys -> agrees m xs ys /\ agrees n xs ys.
Proof.
  intros [L H]. split; split; try assumption; intros i bit;
    apply H; rewrite Z.lor_spec, bit; now destruct (Z.testbit m (Z.of_nat i)).
Qed.

Lemma full {A : Type} (xs ys : list A) : agrees (-1) xs ys -> xs = ys.
Proof.
  intros [_ H]. assert (E : forall i, nth_error xs i = nth_error ys i)
    by (intro i; apply H, Z.bits_m1; lia).
  clear H. induction xs in ys, E |- *; destruct ys; try reflexivity;
    specialize (E 0) as F; cbn in F; try discriminate.
  injection F as ->. f_equal. apply IHxs. intro i. exact (E (S i)).
Qed.
End SubstReads.
