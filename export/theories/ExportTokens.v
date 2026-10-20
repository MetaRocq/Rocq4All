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

    [lex (serialize ts) = Some ts] for every list of tokens.
    Everything above this file parses token lists, not bytes.

    Both directions are tail recursive in the number of tokens, so that the
    extracted code does not need a deep stack for large files. *)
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

(** ** Lexing *)

Fixpoint lex_uint (s : string) : uint * string :=
  match s with
  | String.String b s' =>
    match digit_of_byte b with
    | Some d => let '(u, rest) := lex_uint s' in (d u, rest)
    | None => (Nil, s)
    end
  | String.EmptyString => (Nil, s)
  end.

Fixpoint take (n : nat) (s : string) : option (string * string) :=
  match n, s with
  | 0, _ => Some (String.EmptyString, s)
  | S n, String.String b s =>
    match take n s with
    | Some (pre, rest) => Some (String.String b pre, rest)
    | None => None
    end
  | S _, String.EmptyString => None
  end.

Definition expect_byte (b : Byte.byte) (s : string) : option string :=
  match s with
  | String.String b' s => if ByteCompare.eqb b b' then Some s else None
  | String.EmptyString => None
  end.

(** A keyword extends to the next space; a newline or the end of the input
    before that space is an error. *)
Fixpoint lex_keyword (s : string) : option (string * string) :=
  match s with
  | String.EmptyString => None
  | String.String b s' =>
    if ByteCompare.eqb b byte_space then Some (String.EmptyString, s')
    else if ByteCompare.eqb b byte_newline then None
    else match lex_keyword s' with
         | Some (k, rest) => Some (String.String b k, rest)
         | None => None
         end
  end.

Definition lex_token (s : string) : option (token * string) :=
  match s with
  | String.EmptyString => None
  | String.String b s' =>
    if ByteCompare.eqb b byte_newline then Some (TNl, s')
    else if is_digit b then
      let '(u, rest) := lex_uint s in
      let n := N.of_uint u in
      match rest with
      | String.String c rest' =>
        if ByteCompare.eqb c byte_space then Some (TNum n, rest')
        else if ByteCompare.eqb c byte_colon then
          match take (N.to_nat n) rest' with
          | Some (str, rest'') =>
            match expect_byte byte_space rest'' with
            | Some rest''' => Some (TStr str, rest''')
            | None => None
            end
          | None => None
          end
        else None
      | String.EmptyString => None
      end
    else if ByteCompare.eqb b byte_space then None
    else match lex_keyword s with
         | Some (k, rest) =>
           match keyword_of_string k with
           | Some k => Some (TKw k, rest)
           | None => None
           end
         | None => None
         end
  end.

Fixpoint length_acc (s : string) (n : nat) : nat :=
  match s with
  | String.EmptyString => n
  | String.String _ s => length_acc s (S n)
  end.

(** Every token consumes at least one byte, so the length of the input
    bounds the number of tokens. *)
Fixpoint lex_aux (fuel : nat) (s : string) (acc : list token) : option (list token) :=
  match s with
  | String.EmptyString => Some (List.rev' acc)
  | _ =>
    match fuel with
    | 0 => None
    | S fuel =>
      match lex_token s with
      | Some (t, s') => lex_aux fuel s' (t :: acc)
      | None => None
      end
    end
  end.

Definition lex (s : string) : option (list token) :=
  lex_aux (length_acc s 0) s [].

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

Lemma take_app s rest : take (String.length s) (s ++ rest) = Some (s, rest).
Proof. induction s; cbn; [reflexivity|rewrite IHs; reflexivity]. Qed.

Lemma lex_keyword_app k rest :
  keyword_body_ok k = true ->
  lex_keyword (k ++ String.String byte_space rest) = Some (k, rest).
Proof.
  induction k as [|b k ih]; cbn; unfold byte_space, byte_newline in *.
  - intros _. reflexivity.
  - intros h. apply andb_prop in h as [h hk]. apply andb_prop in h as [hs hn].
    apply Bool.negb_true_iff in hs; apply Bool.negb_true_iff in hn. rewrite hs, hn, (ih hk). reflexivity.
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
    subst n. rewrite Nat2N.id, take_app. reflexivity.
  - pose proof (keyword_string_ok k) as hok.
    pose proof (keyword_of_string_keyword_string k) as hks.
    destruct (keyword_string k) as [|b k'] eqn:ek; [discriminate|].
    cbn [keyword_ok] in hok. rewrite <- is_digit_is_digit_byte in hok.
    apply andb_prop in hok as [hd hbody].
    pose proof hbody as hbody'. cbn in hbody'.
    apply andb_prop in hbody' as [h _]. apply andb_prop in h as [hs hn].
    apply Bool.negb_true_iff in hd; apply Bool.negb_true_iff in hs; apply Bool.negb_true_iff in hn.
    pose proof (lex_keyword_app (String.String b k') rest hbody) as hk.
    cbn [String.append lex_token] in hk |- *. unfold byte_newline, byte_space.
    rewrite hn, hd, hs. unfold byte_space in hk. rewrite hk, hks. reflexivity.
  - reflexivity.
Qed.

Lemma length_acc_spec s n : length_acc s n = String.length s + n.
Proof. revert n; induction s; cbn; intros n; [reflexivity|rewrite IHs; lia]. Qed.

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

Lemma lex_aux_serialize ts rest fuel acc :
  String.length (serialize_spec ts rest) <= fuel + String.length rest ->
  lex_aux fuel (serialize_spec ts rest) acc = lex_aux (fuel - List.length ts) rest (List.rev ts ++ acc).
Proof.
  induction ts as [|t ts ih] in fuel, acc |- *; cbn [serialize_spec fold_right].
  - intros _. cbn. f_equal. lia.
  - intros hlen.
    set (rest' := fold_right print_token rest ts) in *.
    pose proof (print_token_length t rest') as hl.
    pose proof (serialize_spec_length ts rest) as hr. unfold serialize_spec in hr. fold rest' in hr.
    destruct fuel as [|fuel]; [lia|].
    destruct (print_token t rest') eqn:e.
    { cbn in hl. lia. }
    cbn [lex_aux]. rewrite <- e, lex_token_print_token.
    rewrite ih by (unfold serialize_spec; fold rest'; lia).
    cbn [List.length List.rev]. rewrite <- List.app_assoc. f_equal; try lia.
Qed.

Theorem lex_serialize ts : lex (serialize ts) = Some ts.
Proof.
  unfold lex. rewrite serialize_serialize_spec, length_acc_spec.
  rewrite lex_aux_serialize by (cbn; lia).
  rewrite List.app_nil_r. generalize (String.length (serialize_spec ts String.EmptyString) + 0 - List.length ts). intros [|f]; cbn; unfold List.rev'; rewrite <- List.rev_alt, List.rev_involutive; reflexivity.
Qed.
