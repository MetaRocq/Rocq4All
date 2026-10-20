(* Distributed under the terms of the MIT license. *)
(** * Export format: codecs

    A codec is a printer and a parser on token lists together with their
    round trip.  Printers prepend to an accumulator,
    [enc x : list token -> list token], parsers return the remaining
    tokens, and the round trip is stated against an arbitrary rest:
    [dec (enc b rest) = Some (a, rest)].

    The printed value [b] and the parsed value [a] are related by a
    relation [R b a] rather than equal, for two reasons:
    - term references are printed as node ids and parsed as the terms the
      parser's table holds for them;
    - sets implemented by AVL trees are parsed back only up to [Equal].
    Codecs whose round trip is exact use [eq] ([lcodec]).

    Printers only prepend ([enc_app]: [enc b (l ++ rest) = enc b l ++ rest]),
    so a line can be printed once on its own and then appended to the
    output.

    Every combinator below is tail recursive or recursive only in the
    nesting depth of the grammar, except [c_list], whose parser recurses
    logarithmically in the length of the list. *)
From Stdlib Require Import List PArith NArith Lia.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Export Require Export ExportTokens.
Import ListNotations.

Record codec {B A : Type} (R : B -> A -> Prop) := mk_codec {
  enc : B -> list token -> list token;
  dec : list token -> option (A * list token);
  enc_app : forall b l rest, enc b (l ++ rest) = enc b l ++ rest;
  enc_dec : forall b a rest, R b a -> dec (enc b rest) = Some (a, rest) }.

Arguments codec {B A} R.
Arguments mk_codec {B A R}.
Arguments enc {B A R} c b rest.
Arguments dec {B A R} c toks.
Arguments enc_app {B A R} c b l rest.
Arguments enc_dec {B A R} c b a rest.

Abbreviation lcodec A := (@codec A A (@eq A)).

(** The relation of a codec, read off its type. *)
Definition codec_rel {B A} {R : B -> A -> Prop} (c : codec R) : B -> A -> Prop := R.

(** Pushes [_ ++ rest] out of printers, to prove [enc_app] of composite printers. *)
Ltac enc_app_tac :=
  repeat (first [rewrite enc_app | rewrite app_comm_cons]); reflexivity.

Lemma enc_dec_eq {A} (c : lcodec A) a rest : dec c (enc c a rest) = Some (a, rest).
Proof. now apply enc_dec. Qed.

(** ** Relations used by the combinators *)

Definition prod_rel {B1 A1 B2 A2} (R1 : B1 -> A1 -> Prop) (R2 : B2 -> A2 -> Prop)
  (b : B1 * B2) (a : A1 * A2) : Prop :=
  R1 (fst b) (fst a) /\ R2 (snd b) (snd a).

Definition option_rel {B A} (R : B -> A -> Prop) (b : option B) (a : option A) : Prop :=
  match b, a with
  | None, None => True
  | Some b, Some a => R b a
  | _, _ => False
  end.

(** ** Weakening and views *)

Definition c_weaken {B A} {R R' : B -> A -> Prop} (c : codec R)
  (h : forall b a, R' b a -> R b a) : codec R' :=
  mk_codec (enc c) (dec c) (enc_app c) (fun b a rest hr => enc_dec c b a rest (h b a hr)).

(** Print through [fB], parse through a partial [gA]. *)
Definition dec_view {A0 A} (d : list token -> option (A0 * list token)) (gA : A0 -> option A)
  (toks : list token) : option (A * list token) :=
  match d toks with
  | Some (a0, toks) =>
    match gA a0 with
    | Some a => Some (a, toks)
    | None => None
    end
  | None => None
  end.

Lemma c_view_enc_dec {B0 A0 B A} {R0 : B0 -> A0 -> Prop} (c : codec R0)
  (fB : B -> B0) (gA : A0 -> option A) b a rest :
  (exists a0, R0 (fB b) a0 /\ gA a0 = Some a) ->
  dec_view (dec c) gA (enc c (fB b) rest) = Some (a, rest).
Proof.
  intros (a0 & hr & hg). unfold dec_view. rewrite (enc_dec c _ _ _ hr), hg. reflexivity.
Qed.

Definition c_view {B0 A0 B A} {R0 : B0 -> A0 -> Prop} (c : codec R0)
  (fB : B -> B0) (gA : A0 -> option A) :
  codec (fun b a => exists a0, R0 (fB b) a0 /\ gA a0 = Some a) :=
  mk_codec (fun b rest => enc c (fB b) rest) (dec_view (dec c) gA)
    (fun b l rest => enc_app c (fB b) l rest) (c_view_enc_dec c fB gA).

(** An isomorphism on both sides, e.g. records viewed as tuples. *)
Definition c_iso {B0 A0 B A} {R0 : B0 -> A0 -> Prop} (c : codec R0)
  (fB : B -> B0) (fA : A -> A0) (gA : A0 -> A) (h : forall a, gA (fA a) = a) :
  codec (fun b a => R0 (fB b) (fA a)) :=
  c_weaken (c_view c fB (fun a0 => Some (gA a0)))
    (fun b a hr => ex_intro _ (fA a) (conj hr (f_equal Some (h a)))).

(** Exact codecs through a section/retraction pair. *)
Lemma c_lview_rel {B0 B} (fB : B -> B0) (gA : B0 -> option B)
  (h : forall b, gA (fB b) = Some b) b a :
  b = a -> exists a0, fB b = a0 /\ gA a0 = Some a.
Proof. intros <-. exists (fB b). split; [reflexivity|apply h]. Qed.

Definition c_lview {B0 B} (c : lcodec B0) (fB : B -> B0) (gA : B0 -> option B)
  (h : forall b, gA (fB b) = Some b) : lcodec B :=
  c_weaken (c_view c fB gA) (c_lview_rel fB gA h).

(** Parse back to a canonical representative [gA (fB b)]. *)
Lemma c_canon_rel {B0 B} (fB : B -> B0) (gA : B0 -> B) b a :
  a = gA (fB b) -> exists a0, fB b = a0 /\ Some (gA a0) = Some a.
Proof. intros ->. exists (fB b). split; reflexivity. Qed.

Definition c_canon {B0 B} (c : lcodec B0) (fB : B -> B0) (gA : B0 -> B) :
  codec (fun b a => a = gA (fB b)) :=
  c_weaken (c_view c fB (fun a0 => Some (gA a0))) (c_canon_rel fB gA).

(** ** Atoms *)

Definition c_num : lcodec N :=
  mk_codec (fun n rest => TNum n :: rest)
    (fun toks => match toks with TNum n :: toks => Some (n, toks) | _ => None end)
    (fun b l rest => eq_refl)
    (fun b a rest (e : b = a) => f_equal (fun x => Some (x, rest)) e).

(** [N.to_nat] on a parsed number allocates a unary nat, also for a bogus
    number in a malformed file.  The format uses [nat] only for de Bruijn
    indices, constructor and parameter counts, recursive argument
    positions and module-functor indices of the Ast, all small in
    legitimate files; the Ast itself stores these as [nat]. *)
Definition c_nat : lcodec nat :=
  c_lview c_num N.of_nat (fun n => Some (N.to_nat n)) (fun n => f_equal Some (Nat2N.id n)).

Definition c_str : lcodec string :=
  mk_codec (fun s rest => TStr s :: rest)
    (fun toks => match toks with TStr s :: toks => Some (s, toks) | _ => None end)
    (fun b l rest => eq_refl)
    (fun b a rest (e : b = a) => f_equal (fun x => Some (x, rest)) e).

Definition c_kw : lcodec keyword :=
  mk_codec (fun k rest => TKw k :: rest)
    (fun toks => match toks with TKw k :: toks => Some (k, toks) | _ => None end)
    (fun b l rest => eq_refl)
    (fun b a rest (e : b = a) => f_equal (fun x => Some (x, rest)) e).

(** Enumerated types, one keyword per constructor. *)
Definition c_enum {A} (to : A -> keyword) (from : keyword -> option A)
  (h : forall a, from (to a) = Some a) : lcodec A :=
  c_lview c_kw to from h.

(** ** Pairs and options *)

Definition enc_pair {B1 B2} (e1 : B1 -> list token -> list token) (e2 : B2 -> list token -> list token)
  (b : B1 * B2) (rest : list token) : list token :=
  e1 (fst b) (e2 (snd b) rest).

Definition dec_pair {A1 A2} (d1 : list token -> option (A1 * list token))
  (d2 : list token -> option (A2 * list token)) (toks : list token) : option ((A1 * A2) * list token) :=
  match d1 toks with
  | Some (a1, toks) =>
    match d2 toks with
    | Some (a2, toks) => Some ((a1, a2), toks)
    | None => None
    end
  | None => None
  end.

Lemma c_pair_enc_dec {B1 A1 B2 A2} {R1 : B1 -> A1 -> Prop} {R2 : B2 -> A2 -> Prop}
  (c1 : codec R1) (c2 : codec R2) b a rest :
  prod_rel R1 R2 b a -> dec_pair (dec c1) (dec c2) (enc_pair (enc c1) (enc c2) b rest) = Some (a, rest).
Proof.
  intros [h1 h2]. unfold dec_pair, enc_pair. rewrite (enc_dec c1 _ _ _ h1), (enc_dec c2 _ _ _ h2).
  now destruct a.
Qed.

Lemma c_pair_enc_app {B1 A1 B2 A2} {R1 : B1 -> A1 -> Prop} {R2 : B2 -> A2 -> Prop}
  (c1 : codec R1) (c2 : codec R2) b l rest :
  enc_pair (enc c1) (enc c2) b (l ++ rest) = enc_pair (enc c1) (enc c2) b l ++ rest.
Proof. unfold enc_pair. now rewrite enc_app, enc_app. Qed.

Definition c_pair {B1 A1 B2 A2} {R1 : B1 -> A1 -> Prop} {R2 : B2 -> A2 -> Prop}
  (c1 : codec R1) (c2 : codec R2) : codec (prod_rel R1 R2) :=
  mk_codec (enc_pair (enc c1) (enc c2)) (dec_pair (dec c1) (dec c2))
    (c_pair_enc_app c1 c2) (c_pair_enc_dec c1 c2).

Definition enc_option {B} (e : B -> list token -> list token) (b : option B) (rest : list token) :=
  match b with
  | None => TKw KNone :: rest
  | Some b => TKw KSome :: e b rest
  end.

Definition dec_option {A} (d : list token -> option (A * list token)) (toks : list token) :
  option (option A * list token) :=
  match toks with
  | TKw KNone :: toks => Some (None, toks)
  | TKw KSome :: toks =>
    match d toks with
    | Some (a, toks) => Some (Some a, toks)
    | None => None
    end
  | _ => None
  end.

Lemma c_option_enc_dec {B A} {R : B -> A -> Prop} (c : codec R) b a rest :
  option_rel R b a -> dec_option (dec c) (enc_option (enc c) b rest) = Some (a, rest).
Proof.
  intros h. destruct b, a; cbn in h; try contradiction; try reflexivity.
  cbn. now rewrite (enc_dec c _ _ _ h).
Qed.

Lemma c_option_enc_app {B A} {R : B -> A -> Prop} (c : codec R) b l rest :
  enc_option (enc c) b (l ++ rest) = enc_option (enc c) b l ++ rest.
Proof. destruct b; cbn; [now rewrite enc_app|reflexivity]. Qed.

Definition c_option {B A} {R : B -> A -> Prop} (c : codec R) : codec (option_rel R) :=
  mk_codec (enc_option (enc c)) (dec_option (dec c)) (c_option_enc_app c) (c_option_enc_dec c).

(** ** Lists: the length, then the elements in order *)

(** [rep p f] iterates the partial function [f] [p] times, stopping at the
    first failure; the recursion depth is logarithmic in [p], and a bogus
    length costs nothing beyond the elements actually present. *)
Fixpoint rep {S} (p : positive) (f : S -> option S) (s : S) : option S :=
  match p with
  | xH => f s
  | xO p =>
    match rep p f s with
    | Some s => rep p f s
    | None => None
    end
  | xI p =>
    match f s with
    | Some s =>
      match rep p f s with
      | Some s => rep p f s
      | None => None
      end
    | None => None
    end
  end.

Fixpoint iter {S} (n : nat) (f : S -> option S) (s : S) : option S :=
  match n with
  | 0 => Some s
  | S n =>
    match f s with
    | Some s => iter n f s
    | None => None
    end
  end.

Lemma iter_add {S} m n (f : S -> option S) s :
  iter (m + n) f s = match iter m f s with Some s => iter n f s | None => None end.
Proof.
  induction m as [|m ih] in s |- *; cbn; [reflexivity|].
  destruct (f s); [apply ih|reflexivity].
Qed.

Lemma rep_iter {S} p (f : S -> option S) s : rep p f s = iter (Pos.to_nat p) f s.
Proof.
  induction p as [p ih|p ih|] in s |- *; cbn [rep].
  - rewrite Pos2Nat.inj_xI. cbn [iter]. destruct (f s) as [s'|]; [|reflexivity].
    replace (2 * Pos.to_nat p) with (Pos.to_nat p + Pos.to_nat p) by lia.
    rewrite iter_add, ih. destruct (iter _ f s'); [apply ih|reflexivity].
  - rewrite Pos2Nat.inj_xO.
    replace (2 * Pos.to_nat p) with (Pos.to_nat p + Pos.to_nat p) by lia.
    rewrite iter_add, ih. destruct (iter _ f s); [apply ih|reflexivity].
  - change (Pos.to_nat 1) with 1. cbn. destruct (f s); reflexivity.
Qed.

Definition length_N {A} (l : list A) : N := fold_left (fun n _ => N.succ n) l 0%N.

Lemma length_N_spec {A} (l : list A) : length_N l = N.of_nat (length l).
Proof.
  unfold length_N. enough (forall n, fold_left (fun n _ => N.succ n) l n = (n + N.of_nat (length l))%N)
    as h by (rewrite h; reflexivity).
  induction l as [|x l ih]; intros n; cbn; [lia|]. rewrite ih. lia.
Qed.

Definition enc_list {B} (e : B -> list token -> list token) (l : list B) (rest : list token) :=
  TNum (length_N l) :: fold_left (fun acc b => e b acc) (List.rev' l) rest.

Definition dec_list_step {A} (d : list token -> option (A * list token))
  (s : list A * list token) : option (list A * list token) :=
  match d (snd s) with
  | Some (a, toks) => Some (a :: fst s, toks)
  | None => None
  end.

Definition dec_list {A} (d : list token -> option (A * list token)) (toks : list token) :
  option (list A * list token) :=
  match toks with
  | TNum N0 :: toks => Some ([], toks)
  | TNum (Npos p) :: toks =>
    match rep p (dec_list_step d) ([], toks) with
    | Some (acc, toks) => Some (List.rev' acc, toks)
    | None => None
    end
  | _ => None
  end.

Lemma enc_list_spec {B} (e : B -> list token -> list token) l rest :
  enc_list e l rest = TNum (N.of_nat (length l)) :: fold_right e rest l.
Proof.
  unfold enc_list. rewrite length_N_spec. f_equal.
  unfold List.rev'. rewrite <- List.rev_alt, <- List.fold_left_rev_right, List.rev_involutive.
  reflexivity.
Qed.

Lemma dec_list_iter {B A} {R : B -> A -> Prop} (c : codec R) bs as_ acc rest :
  Forall2 R bs as_ ->
  iter (length bs) (dec_list_step (dec c)) (acc, fold_right (enc c) rest bs) =
  Some (List.rev as_ ++ acc, rest).
Proof.
  induction 1 as [|b a bs as_ hr hrs ih] in acc |- *; cbn; [reflexivity|].
  unfold dec_list_step at 1; cbn. rewrite (enc_dec c _ _ _ hr). rewrite ih.
  now rewrite <- List.app_assoc.
Qed.

Lemma c_list_enc_dec {B A} {R : B -> A -> Prop} (c : codec R) b a rest :
  Forall2 R b a -> dec_list (dec c) (enc_list (enc c) b rest) = Some (a, rest).
Proof.
  intros H. rewrite enc_list_spec. unfold dec_list.
  destruct (length b) as [|n] eqn:hl.
  - destruct b; [|discriminate]. inversion H; subst. reflexivity.
  - cbn [N.of_nat]. rewrite rep_iter, SuccNat2Pos.id_succ, <- hl.
    rewrite (dec_list_iter c _ _ _ _ H), List.app_nil_r.
    unfold List.rev'. now rewrite <- List.rev_alt, List.rev_involutive.
Qed.

Lemma c_list_enc_app {B A} {R : B -> A -> Prop} (c : codec R) b l rest :
  enc_list (enc c) b (l ++ rest) = enc_list (enc c) b l ++ rest.
Proof.
  rewrite !enc_list_spec. cbn. f_equal.
  induction b as [|x b ih]; cbn; [reflexivity|]. now rewrite ih, enc_app.
Qed.

Definition c_list {B A} {R : B -> A -> Prop} (c : codec R) : codec (Forall2 R) :=
  mk_codec (enc_list (enc c)) (dec_list (dec c)) (c_list_enc_app c) (c_list_enc_dec c).

(** ** Exact versions

    The relations of exact codecs are [eq]; for pairs, lists and options
    this needs a conversion. *)
Lemma Forall2_eq {A} (l l' : list A) : l = l' -> Forall2 eq l l'.
Proof. intros ->. induction l'; constructor; auto. Qed.

Lemma option_rel_eq {A} (o o' : option A) : o = o' -> option_rel eq o o'.
Proof. intros ->. destruct o'; cbn; auto. Qed.

Lemma prod_rel_eq {A1 A2} (p p' : A1 * A2) : p = p' -> prod_rel eq eq p p'.
Proof. intros ->. split; reflexivity. Qed.

Definition c_llist {A} (c : lcodec A) : lcodec (list A) := c_weaken (c_list c) Forall2_eq.
Definition c_loption {A} (c : lcodec A) : lcodec (option A) := c_weaken (c_option c) option_rel_eq.
Definition c_lpair {A1 A2} (c1 : lcodec A1) (c2 : lcodec A2) : lcodec (A1 * A2) :=
  c_weaken (c_pair c1 c2) prod_rel_eq.

(** ** Invariants of parsers

    [dec_inv P d]: everything that [d] parses satisfies [P].  This is the
    converse direction of the round trips: e.g. parsed terms are always
    exportable. *)
Definition dec_inv {A} (P : A -> Prop) (d : list token -> option (A * list token)) : Prop :=
  forall toks a toks', d toks = Some (a, toks') -> P a.

Lemma dec_inv_top {A} (d : list token -> option (A * list token)) : dec_inv (fun _ => True) d.
Proof. now intros. Qed.

Lemma dec_inv_impl {A} (P Q : A -> Prop) d : dec_inv P d -> (forall a, P a -> Q a) -> dec_inv Q d.
Proof. intros h hq toks a toks' e. eapply hq, h, e. Qed.

Lemma dec_inv_use {A} (P : A -> Prop) d toks a toks' (Q : Prop) :
  dec_inv P d -> d toks = Some (a, toks') -> (P a -> Q) -> Q.
Proof. intros h e hq. eapply hq, h, e. Qed.

Lemma dec_inv_view {A0 A} (P0 : A0 -> Prop) d (gA : A0 -> option A) :
  dec_inv P0 d -> dec_inv (fun a => exists a0, P0 a0 /\ gA a0 = Some a) (dec_view d gA).
Proof.
  intros h toks a toks' e. unfold dec_view in e.
  destruct (d toks) as [[a0 t]|] eqn:e0; [|discriminate].
  destruct (gA a0) eqn:eg; [|discriminate]. injection e as <- <-.
  exists a0. split; [eapply h; eassumption|exact eg].
Qed.

Lemma dec_inv_pair {A1 A2} (P1 : A1 -> Prop) (P2 : A2 -> Prop) d1 d2 :
  dec_inv P1 d1 -> dec_inv P2 d2 -> dec_inv (fun a => P1 (fst a) /\ P2 (snd a)) (dec_pair d1 d2).
Proof.
  intros h1 h2 toks a toks' e. unfold dec_pair in e.
  destruct (d1 toks) as [[a1 t1]|] eqn:e1; [|discriminate].
  destruct (d2 t1) as [[a2 t2]|] eqn:e2; [|discriminate]. injection e as <- <-.
  split; [eapply h1; eassumption|eapply h2; eassumption].
Qed.

Lemma dec_inv_option {A} (P : A -> Prop) d :
  dec_inv P d -> dec_inv (fun o => match o with None => True | Some a => P a end) (dec_option d).
Proof.
  intros h toks o toks' e. unfold dec_option in e.
  destruct toks as [|[| |[]|] toks]; try discriminate.
  - injection e as <- <-. exact I.
  - destruct (d toks) as [[a t]|] eqn:e1; [|discriminate]. injection e as <- <-. eapply h; eassumption.
Qed.

Lemma dec_inv_list {A} (P : A -> Prop) d : dec_inv P d -> dec_inv (Forall P) (dec_list d).
Proof.
  intros h toks l toks' e. unfold dec_list in e.
  assert (forall n s s', Forall P (fst s) -> iter n (dec_list_step d) s = Some s' -> Forall P (fst s'))
    as hiter.
  { induction n as [|n ih]; cbn; intros s s' hs e'; [now injection e' as <-|].
    unfold dec_list_step in e'. destruct (d (snd s)) as [[a t]|] eqn:ea; [|discriminate].
    eapply ih; [|exact e']. constructor; [eapply h; eassumption|exact hs]. }
  destruct toks as [|[[|p]| | |] toks]; try discriminate.
  - injection e as <- <-. constructor.
  - rewrite rep_iter in e. destruct (iter _ _ _) as [[acc t]|] eqn:ei; [|discriminate].
    injection e as <- <-. unfold List.rev'. rewrite <- List.rev_alt. apply Forall_rev.
    exact (hiter _ ([], toks) _ (Forall_nil _) ei).
Qed.

(** Proves [dec_inv ?P (dec c)] by the structure of [c], computing [?P];
    the parsers of children are handled by hypotheses. *)
Ltac dec_inv_auto :=
  repeat first [ eassumption | apply dec_inv_pair | apply dec_inv_list | apply dec_inv_option
               | apply dec_inv_view | apply dec_inv_top ].

(** Destructs an invariant computed by [dec_inv_auto]. *)
Ltac dec_inv_clean :=
  repeat (cbv beta in *; match goal with
  | h : _ /\ _ |- _ => destruct h
  | h : exists _, _ |- _ => let x := fresh "x" in destruct h as [x h]
  | h : Some _ = Some _ |- _ => injection h as <-
  end); cbn [fst snd] in *.
