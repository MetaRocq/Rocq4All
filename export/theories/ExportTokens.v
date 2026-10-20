(* Distributed under the terms of the MIT license. *)
(** * Export format: tokens

    The export format is a sequence of tokens over [bytestring]:

    - [TNum n]: a natural number in decimal, followed by a space;
    - [TStr s]: a netstring [len ":" s] followed by a space, so identifiers
      need no escaping;
    - [TKw k]: a keyword (see [ExportKeywords]) followed by a space;
      keyword strings are nonempty, do not start with a digit and contain
      neither spaces nor newlines;
    - [TNl]: a newline, which ends a record.

    The lexer is more lenient than the printer: a newline or the end of
    the input may replace the space after a number, netstring or keyword,
    so hand-written files need no trailing spaces.

    [lex (serialize ts) = Some ts] for every list of tokens.
    Everything above this file parses token lists, not bytes.

    Both directions are tail recursive in the number of tokens, so that the
    extracted code does not need a deep stack for large files; the lexer
    uses its input as fuel and never builds a unary [nat]. *)
From Stdlib Require Import List NArith Decimal DecimalN DecimalPos Bool Lia.
From MetaRocq.Utils Require Import bytestring ByteCompare.
From MetaRocq.Export Require Export ExportKeywords.
Import ListNotations.
Local Open Scope bs_scope.

Inductive token : Set :=
| TNum (n : N)
| TStr (s : string)
| TKw (k : keyword)
| TNl.

(** ** Bytes *)

Definition byte_space : Byte.byte := Byte.x20.
Definition byte_newline : Byte.byte := Byte.x0a.
Definition byte_colon : Byte.byte := Byte.x3a.

Lemma byte_eqb_refl b : ByteCompare.eqb b b = true.
Proof. unfold ByteCompare.eqb. apply N.eqb_refl. Qed.

Lemma byte_eqb_eq b b' : ByteCompare.eqb b b' = true -> b = b'.
Proof.
  unfold ByteCompare.eqb. intros e. apply N.eqb_eq in e.
  now apply bytestring.to_N_inj.
Qed.

Definition digit_of_byte (b : Byte.byte) : option (uint -> uint) :=
  match b with
  | Byte.x30 => Some D0 | Byte.x31 => Some D1
  | Byte.x32 => Some D2 | Byte.x33 => Some D3
  | Byte.x34 => Some D4 | Byte.x35 => Some D5
  | Byte.x36 => Some D6 | Byte.x37 => Some D7
  | Byte.x38 => Some D8 | Byte.x39 => Some D9
  | _ => None
  end.

Definition is_digit (b : Byte.byte) : bool :=
  match digit_of_byte b with Some _ => true | None => false end.

(** ** Serialization *)

Fixpoint print_uint (u : uint) (rest : string) : string :=
  match u with
  | Nil => rest
  | D0 u => String.String Byte.x30 (print_uint u rest)
  | D1 u => String.String Byte.x31 (print_uint u rest)
  | D2 u => String.String Byte.x32 (print_uint u rest)
  | D3 u => String.String Byte.x33 (print_uint u rest)
  | D4 u => String.String Byte.x34 (print_uint u rest)
  | D5 u => String.String Byte.x35 (print_uint u rest)
  | D6 u => String.String Byte.x36 (print_uint u rest)
  | D7 u => String.String Byte.x37 (print_uint u rest)
  | D8 u => String.String Byte.x38 (print_uint u rest)
  | D9 u => String.String Byte.x39 (print_uint u rest)
  end.

Definition print_digits (n : N) (rest : string) : string :=
  print_uint (N.to_uint n) rest.

(** [print_token t rest] is the bytes of [t] in front of [rest]. *)
Definition print_token (t : token) (rest : string) : string :=
  match t with
  | TNum n => print_digits n (String.String byte_space rest)
  | TStr s =>
    print_digits (N.of_nat (String.length s))
      (String.String byte_colon (s ++ String.String byte_space rest))
  | TKw k => keyword_string k ++ String.String byte_space rest
  | TNl => String.String byte_newline rest
  end.

(** The specification of serialization, and its tail-recursive implementation. *)
Definition serialize_spec (ts : list token) (rest : string) : string :=
  fold_right print_token rest ts.

Definition serialize (ts : list token) : string :=
  fold_left (fun acc t => print_token t acc) (List.rev' ts) String.EmptyString.

Lemma serialize_serialize_spec ts : serialize ts = serialize_spec ts String.EmptyString.
Proof.
  unfold serialize, serialize_spec, List.rev'. rewrite <- List.rev_alt.
  rewrite <- List.fold_left_rev_right, List.rev_involutive. reflexivity.
Qed.

(** ** Lexing

    A number, a netstring or a keyword ends at a space, which is consumed,
    or at a newline or the end of the input, which are not: the printer
    always emits the space, but hand-written files may omit it before a
    newline. *)

Fixpoint lex_uint (s : string) : uint * string :=
  match s with
  | String.String b s' =>
    match digit_of_byte b with
    | Some d => let '(u, rest) := lex_uint s' in (d u, rest)
    | None => (Nil, s)
    end
  | String.EmptyString => (Nil, s)
  end.

(** [rev_app acc s] is the bytes of [acc], reversed, in front of [s]. *)
Fixpoint rev_app (acc : list Byte.byte) (s : string) : string :=
  match acc with
  | [] => s
  | b :: acc => rev_app acc (String.String b s)
  end.

(** [take n s acc] splits off the first [n] bytes of [s].  The counter is
    binary and the recursion is structural (and tail recursive) on [s], so
    a bogus netstring length costs at most the bytes actually present. *)
Fixpoint take (n : N) (s : string) (acc : list Byte.byte) : option (string * string) :=
  match n with
  | N0 => Some (rev_app acc String.EmptyString, s)
  | Npos _ =>
    match s with
    | String.EmptyString => None
    | String.String b s => take (N.pred n) s (b :: acc)
    end
  end.

Definition expect_byte (b : Byte.byte) (s : string) : option string :=
  match s with
  | String.String b' s => if ByteCompare.eqb b b' then Some s else None
  | String.EmptyString => None
  end.

(** The end of a number, netstring or keyword. *)
Definition token_end (t : token) (s : string) : option (token * string) :=
  match s with
  | String.EmptyString => Some (t, s)
  | String.String b s' =>
    if ByteCompare.eqb b byte_space then Some (t, s')
    else if ByteCompare.eqb b byte_newline then Some (t, s)
    else None
  end.

(** A keyword extends to the next space, newline or the end of the input. *)
Fixpoint lex_keyword (s : string) (acc : list Byte.byte) : string * string :=
  match s with
  | String.EmptyString => (rev_app acc String.EmptyString, s)
  | String.String b s' =>
    if ByteCompare.eqb b byte_space then (rev_app acc String.EmptyString, s)
    else if ByteCompare.eqb b byte_newline then (rev_app acc String.EmptyString, s)
    else lex_keyword s' (b :: acc)
  end.

Definition lex_token (s : string) : option (token * string) :=
  match s with
  | String.EmptyString => None
  | String.String b s' =>
    if ByteCompare.eqb b byte_newline then Some (TNl, s')
    else if is_digit b then
      let '(u, rest) := lex_uint s in
      let n := N.of_uint u in
      match expect_byte byte_colon rest with
      | Some rest =>
        match take n rest [] with
        | Some (str, rest) => token_end (TStr str) rest
        | None => None
        end
      | None => token_end (TNum n) rest
      end
    else if ByteCompare.eqb b byte_space then None
    else
      let '(k, rest) := lex_keyword s [] in
      match keyword_of_string k with
      | Some k => token_end (TKw k) rest
      | None => None
      end
  end.

(** Every token consumes at least one byte, so the input itself is enough
    fuel: [lex_aux] peels one byte of [ticks] per token. *)
Fixpoint lex_aux (ticks : string) (s : string) (acc : list token) : option (list token) :=
  match s with
  | String.EmptyString => Some (List.rev' acc)
  | _ =>
    match ticks with
    | String.EmptyString => None
    | String.String _ ticks =>
      match lex_token s with
      | Some (t, s') => lex_aux ticks s' (t :: acc)
      | None => None
      end
    end
  end.

Definition lex (s : string) : option (list token) := lex_aux s s [].

Lemma is_digit_is_digit_byte b : is_digit b = is_digit_byte b.
Proof. destruct b; reflexivity. Qed.

(** ** Round trip *)

Lemma lex_uint_print_uint u c rest :
  is_digit c = false ->
  lex_uint (print_uint u (String.String c rest)) = (u, String.String c rest).
Proof.
  intros hc. induction u; cbn; try (rewrite IHu; reflexivity).
  unfold is_digit in hc. destruct (digit_of_byte c); [discriminate|reflexivity].
Qed.

Lemma to_uint_head n rest :
  exists b s, print_digits n rest = String.String b s /\ is_digit b = true.
Proof.
  unfold print_digits.
  assert (N.to_uint n <> Nil) as hne.
  { intros e. pose proof (DecimalN.Unsigned.of_to n) as h. rewrite e in h.
    cbn in h. destruct n as [|p]; [discriminate|].
    unfold N.to_uint in e. pose proof (DecimalPos.Unsigned.to_uint_nonnil p).
    congruence. }
  destruct (N.to_uint n); [contradiction|..]; cbn; eexists _, _; split; reflexivity.
Qed.


Lemma take_app s rest acc :
  take (N.of_nat (String.length s)) (s ++ rest) acc = Some (rev_app acc s, rest).
Proof.
  induction s as [|b s ih] in acc |- *; [now destruct rest|].
  cbn [String.length String.append].
  change (N.of_nat (S (String.length s))) with (Npos (Pos.of_succ_nat (String.length s))).
  cbn [take]. change (Npos (Pos.of_succ_nat (String.length s))) with (N.of_nat (S (String.length s))).
  rewrite Nat2N.inj_succ, N.pred_succ. apply ih.
Qed.

Lemma lex_keyword_app k rest acc :
  keyword_body_ok k = true ->
  lex_keyword (k ++ String.String byte_space rest) acc = (rev_app acc k, String.String byte_space rest).
Proof.
  induction k as [|b k ih] in acc |- *; cbn; unfold byte_space, byte_newline in *.
  - intros _. reflexivity.
  - intros h. apply andb_prop in h as [h hk]. apply andb_prop in h as [hs hn].
    apply Bool.negb_true_iff in hs; apply Bool.negb_true_iff in hn. rewrite hs, hn, (ih _ hk). reflexivity.
Qed.

Lemma lex_token_print_token t rest : lex_token (print_token t rest) = Some (t, rest).
Proof.
  destruct t as [n|s|k|]; cbn [print_token].
  - destruct (to_uint_head n (String.String byte_space rest)) as (b & s & e & hd).
    rewrite e. cbn [lex_token]. rewrite <- e.
    assert (ByteCompare.eqb b byte_newline = false) as hb.
    { destruct b; try discriminate; reflexivity. }
    rewrite hb, hd. unfold print_digits.
    rewrite lex_uint_print_uint; [|reflexivity].
    cbn. rewrite DecimalN.Unsigned.of_to. reflexivity.
  - set (n := N.of_nat (String.length s)).
    destruct (to_uint_head n (String.String byte_colon (s ++ String.String byte_space rest)))
      as (b & s' & e & hd).
    rewrite e. cbn [lex_token]. rewrite <- e.
    assert (ByteCompare.eqb b byte_newline = false) as hb.
    { destruct b; try discriminate; reflexivity. }
    rewrite hb, hd. unfold print_digits.
    rewrite lex_uint_print_uint; [|reflexivity].
    rewrite DecimalN.Unsigned.of_to. cbn - [take].
    subst n. rewrite take_app. reflexivity.
  - pose proof (keyword_string_ok k) as hok.
    pose proof (keyword_of_string_keyword_string k) as hks.
    destruct (keyword_string k) as [|b k'] eqn:ek; [discriminate|].
    cbn [keyword_ok] in hok. rewrite <- is_digit_is_digit_byte in hok.
    apply andb_prop in hok as [hd hbody].
    pose proof hbody as hbody'. cbn in hbody'.
    apply andb_prop in hbody' as [h _]. apply andb_prop in h as [hs hn].
    apply Bool.negb_true_iff in hd; apply Bool.negb_true_iff in hs; apply Bool.negb_true_iff in hn.
    pose proof (lex_keyword_app (String.String b k') rest [] hbody) as hk.
    cbn [String.append lex_token] in hk |- *. unfold byte_newline, byte_space.
    rewrite hn, hd, hs. unfold byte_space in hk. rewrite hk. cbn [rev_app]. rewrite hks. reflexivity.
  - reflexivity.
Qed.

Lemma print_token_length t rest : String.length rest < String.length (print_token t rest).
Proof.
  assert (forall u r, String.length r <= String.length (print_uint u r)) as hu.
  { induction u; cbn; intros; try specialize (IHu r); lia. }
  assert (forall s r, String.length (s ++ r) = String.length s + String.length r) as happ.
  { induction s; cbn; intros; [reflexivity|now rewrite IHs]. }
  destruct t; cbn [print_token]; unfold print_digits.
  - specialize (hu (N.to_uint n) (String.String byte_space rest)). cbn [String.length] in hu. lia.
  - specialize (hu (N.to_uint (N.of_nat (String.length s)))
      (String.String byte_colon (s ++ String.String byte_space rest))).
    cbn [String.length] in hu. rewrite happ in hu. cbn [String.length] in hu. lia.
  - rewrite happ. cbn. lia.
  - cbn. lia.
Qed.

Lemma serialize_spec_length ts rest :
  String.length rest <= String.length (serialize_spec ts rest).
Proof.
  induction ts as [|t ts ih]; cbn; [lia|].
  pose proof (print_token_length t (fold_right print_token rest ts)). unfold serialize_spec in ih. lia.
Qed.


Lemma lex_aux_serialize ts rest ticks acc :
  String.length (serialize_spec ts rest) <= String.length ticks + String.length rest ->
  exists ticks', lex_aux ticks (serialize_spec ts rest) acc = lex_aux ticks' rest (List.rev ts ++ acc).
Proof.
  induction ts as [|t ts ih] in ticks, acc |- *; cbn [serialize_spec fold_right].
  - intros _. exists ticks. reflexivity.
  - intros hlen.
    set (rest' := fold_right print_token rest ts) in *.
    pose proof (print_token_length t rest') as hl.
    pose proof (serialize_spec_length ts rest) as hr. unfold serialize_spec in hr. fold rest' in hr.
    destruct ticks as [|x ticks]; [cbn in hlen; lia|].
    destruct (print_token t rest') eqn:e.
    { cbn in hl. lia. }
    cbn [lex_aux]. rewrite <- e, lex_token_print_token.
    destruct (ih ticks (t :: acc)) as [ticks' h]; [unfold serialize_spec; fold rest'; cbn in hl, hlen; lia|].
    exists ticks'. unfold serialize_spec in h. fold rest' in h. rewrite h. cbn [List.rev]. now rewrite <- List.app_assoc.
Qed.

Theorem lex_serialize ts : lex (serialize ts) = Some ts.
Proof.
  unfold lex. rewrite serialize_serialize_spec.
  destruct (lex_aux_serialize ts String.EmptyString (serialize_spec ts String.EmptyString) [])
    as [ticks' ->]; [cbn; lia|].
  rewrite List.app_nil_r. destruct ticks'; cbn; unfold List.rev';
    rewrite <- List.rev_alt, List.rev_involutive; reflexivity.
Qed.
