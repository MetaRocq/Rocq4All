(* Distributed under the terms of the MIT license. *)
(** * Export format: keywords

    The fixed keywords of the export format.  A keyword is printed as its
    string followed by a space; the lexer reads the string up to the next
    space, newline or end of input and maps it back with
    [keyword_of_string].  A keyword may be used
    in several grammatical positions (the parser always knows which
    production it is in), but distinct keywords have distinct strings.

    Every keyword string is nonempty, does not start with a digit and
    contains neither spaces nor newlines ([keyword_ok]), so keywords,
    numbers and netstrings cannot be confused by the lexer. *)
From Stdlib Require Import List Bool.
From MetaRocq.Utils Require Import bytestring ByteCompare.
Import ListNotations.
Local Open Scope bs_scope.

Inductive keyword : Set :=
(* file structure *)
| KHeader     (* "R4A": first token of the file *)
| KUnivs      (* "U": the global universe context *)
| KRetro      (* "K": the retroknowledge *)
| KTerm       (* "t": a term node *)
| KConstant   (* "c": a constant declaration *)
| KInductive  (* "i": a mutual inductive declaration *)
(* options, names, relevance *)
| KNone       (* "-" *)
| KSome       (* "+" *)
| KAnon       (* "_" *)
| KRelevant   (* "R" *)
| KIrrelevant (* "I" *)
(* module paths *)
| KMPfile     (* "MF" *)
| KMPbound    (* "MB" *)
(* universes *)
| KLzero      (* "L0" *)
| KLlevel     (* "LS" *)
| KLvar       (* "LV" *)
| KSProp      (* "SSP" *)
| KProp       (* "SP" *)
| KType       (* "ST" *)
| KLe         (* "<=" *)
| KEq         (* "=" *)
| KMonomorphic (* "M" *)
| KPolymorphic (* "P" *)
| KVIrrelevant (* "VI" *)
| KVCovariant  (* "VC" *)
| KVInvariant  (* "VV" *)
(* inductive metadata *)
| KIntoSProp  (* "KS" *)
| KIntoProp   (* "KP" *)
| KIntoAny    (* "KA" *)
| KFinite     (* "F" *)
| KCoFinite   (* "CF" *)
| KBiFinite   (* "BF" *)
(* cast kinds *)
| KVmCast     (* "VM" *)
| KNativeCast (* "NAT" *)
| KCast       (* "DEF" *)
(* term nodes *)
| KtRel       (* "rel" *)
| KtSort      (* "sort" *)
| KtCast      (* "cast" *)
| KtProd      (* "prod" *)
| KtLambda    (* "lam" *)
| KtLetIn     (* "let" *)
| KtApp       (* "app" *)
| KtConst     (* "const" *)
| KtInd       (* "ind" *)
| KtConstruct (* "cstr" *)
| KtCase      (* "case" *)
| KtProj      (* "proj" *)
| KtFix       (* "fix" *)
| KtCoFix     (* "cofix" *)
| KtUnsupported (* "?": printed by the total printer for terms outside the
                   format; no production of the parser accepts it *).

Definition keyword_string (k : keyword) : string :=
  match k with
  | KHeader => "R4A" | KUnivs => "U" | KRetro => "K"
  | KTerm => "t" | KConstant => "c" | KInductive => "i"
  | KNone => "-" | KSome => "+" | KAnon => "_"
  | KRelevant => "R" | KIrrelevant => "I"
  | KMPfile => "MF" | KMPbound => "MB"
  | KLzero => "L0" | KLlevel => "LS" | KLvar => "LV"
  | KSProp => "SSP" | KProp => "SP" | KType => "ST"
  | KLe => "<=" | KEq => "="
  | KMonomorphic => "M" | KPolymorphic => "P"
  | KVIrrelevant => "VI" | KVCovariant => "VC" | KVInvariant => "VV"
  | KIntoSProp => "KS" | KIntoProp => "KP" | KIntoAny => "KA"
  | KFinite => "F" | KCoFinite => "CF" | KBiFinite => "BF"
  | KVmCast => "VM" | KNativeCast => "NAT" | KCast => "DEF"
  | KtRel => "rel" | KtSort => "sort" | KtCast => "cast"
  | KtProd => "prod" | KtLambda => "lam" | KtLetIn => "let"
  | KtApp => "app" | KtConst => "const" | KtInd => "ind"
  | KtConstruct => "cstr" | KtCase => "case" | KtProj => "proj"
  | KtFix => "fix" | KtCoFix => "cofix" | KtUnsupported => "?"
  end.

(** The lexer maps a keyword string back by a direct match, which
    extracts to a decision tree on the bytes. *)
Definition keyword_of_string (s : string) : option keyword :=
  match s with
  | "R4A" => Some KHeader
  | "U" => Some KUnivs
  | "K" => Some KRetro
  | "t" => Some KTerm
  | "c" => Some KConstant
  | "i" => Some KInductive
  | "-" => Some KNone
  | "+" => Some KSome
  | "_" => Some KAnon
  | "R" => Some KRelevant
  | "I" => Some KIrrelevant
  | "MF" => Some KMPfile
  | "MB" => Some KMPbound
  | "L0" => Some KLzero
  | "LS" => Some KLlevel
  | "LV" => Some KLvar
  | "SSP" => Some KSProp
  | "SP" => Some KProp
  | "ST" => Some KType
  | "<=" => Some KLe
  | "=" => Some KEq
  | "M" => Some KMonomorphic
  | "P" => Some KPolymorphic
  | "VI" => Some KVIrrelevant
  | "VC" => Some KVCovariant
  | "VV" => Some KVInvariant
  | "KS" => Some KIntoSProp
  | "KP" => Some KIntoProp
  | "KA" => Some KIntoAny
  | "F" => Some KFinite
  | "CF" => Some KCoFinite
  | "BF" => Some KBiFinite
  | "VM" => Some KVmCast
  | "NAT" => Some KNativeCast
  | "DEF" => Some KCast
  | "rel" => Some KtRel
  | "sort" => Some KtSort
  | "cast" => Some KtCast
  | "prod" => Some KtProd
  | "lam" => Some KtLambda
  | "let" => Some KtLetIn
  | "app" => Some KtApp
  | "const" => Some KtConst
  | "ind" => Some KtInd
  | "cstr" => Some KtConstruct
  | "case" => Some KtCase
  | "proj" => Some KtProj
  | "fix" => Some KtFix
  | "cofix" => Some KtCoFix
  | "?" => Some KtUnsupported
  | _ => None
  end.

Definition keyword_eqb (k k' : keyword) : bool :=
  match k, k' with
  | KHeader, KHeader | KUnivs, KUnivs | KRetro, KRetro | KTerm, KTerm | KConstant, KConstant
  | KInductive, KInductive | KNone, KNone | KSome, KSome | KAnon, KAnon | KRelevant, KRelevant
  | KIrrelevant, KIrrelevant | KMPfile, KMPfile | KMPbound, KMPbound | KLzero, KLzero
  | KLlevel, KLlevel | KLvar, KLvar | KSProp, KSProp | KProp, KProp | KType, KType | KLe, KLe
  | KEq, KEq | KMonomorphic, KMonomorphic | KPolymorphic, KPolymorphic
  | KVIrrelevant, KVIrrelevant | KVCovariant, KVCovariant | KVInvariant, KVInvariant
  | KIntoSProp, KIntoSProp | KIntoProp, KIntoProp | KIntoAny, KIntoAny | KFinite, KFinite
  | KCoFinite, KCoFinite | KBiFinite, KBiFinite | KVmCast, KVmCast | KNativeCast, KNativeCast
  | KCast, KCast | KtRel, KtRel | KtSort, KtSort | KtCast, KtCast | KtProd, KtProd
  | KtLambda, KtLambda | KtLetIn, KtLetIn | KtApp, KtApp | KtConst, KtConst | KtInd, KtInd
  | KtConstruct, KtConstruct | KtCase, KtCase | KtProj, KtProj | KtFix, KtFix
  | KtCoFix, KtCoFix | KtUnsupported, KtUnsupported => true
  | _, _ => false
  end.

(** ** Well-formedness of keyword strings *)

Definition is_digit_byte (b : Byte.byte) : bool :=
  match b with
  | Byte.x30 | Byte.x31 | Byte.x32 | Byte.x33 | Byte.x34
  | Byte.x35 | Byte.x36 | Byte.x37 | Byte.x38 | Byte.x39 => true
  | _ => false
  end.

Fixpoint keyword_body_ok (k : string) : bool :=
  match k with
  | String.EmptyString => true
  | String.String b k =>
    negb (ByteCompare.eqb b Byte.x20) && negb (ByteCompare.eqb b Byte.x0a)
    && keyword_body_ok k
  end.

Definition keyword_ok (k : string) : bool :=
  match k with
  | String.EmptyString => false
  | String.String b _ => negb (is_digit_byte b) && keyword_body_ok k
  end.

(** ** Properties, by case analysis on the finite enumeration *)

Lemma keyword_of_string_keyword_string k : keyword_of_string (keyword_string k) = Some k.
Proof. destruct k; reflexivity. Qed.

Lemma keyword_string_ok k : keyword_ok (keyword_string k) = true.
Proof. destruct k; vm_compute; reflexivity. Qed.

Lemma keyword_string_inj k k' : keyword_string k = keyword_string k' -> k = k'.
Proof.
  intros e. pose proof (keyword_of_string_keyword_string k) as h.
  rewrite e, keyword_of_string_keyword_string in h. congruence.
Qed.

Lemma keyword_eqb_spec k k' : reflect (k = k') (keyword_eqb k k').
Proof.
  destruct (keyword_eqb k k') eqn:e; constructor.
  - destruct k, k'; try discriminate e; reflexivity.
  - intros <-. destruct k; discriminate e.
Qed.
