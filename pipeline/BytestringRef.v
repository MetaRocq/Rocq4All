(* Distributed under the terms of the MIT license. *)
(** * Plain extraction of [bytestring.String], the reference of the rope test

    This file does not require [Driver], so none of its bytestring directives
    applies: [bytestring.String.t] extracts as the inductive of
    [EmptyString]/[String] and [compare], [eqb], [append] and [substring] as
    written in Rocq (bytes are OCaml chars, by Stdlib's [ExtrOcamlChar]).
    [bytestring_tests.ml] compares the trusted realization
    [byte_string.ml] with these on random ropes. *)
From MetaRocq.Utils Require bytestring.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlChar.

Set Extraction Output Directory "extracted_ref_bs".
Extraction "bytestring_ref.ml"
  bytestring.String.compare bytestring.String.eqb bytestring.String.append
  bytestring.String.substring.
