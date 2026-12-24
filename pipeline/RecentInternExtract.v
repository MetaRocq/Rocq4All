(* Distributed under the terms of the MIT license. *)
From MetaRocq.Pipeline Require Import RecentIntern.
From Stdlib Require Import ZArith Extraction ExtrOcamlNatInt ExtrOcamlZInt.

(** Hashes are native signed words. XOR and arithmetic right shift preserve
    signed-word representability. Masking leaves exactly the low 14 bits.
    The bounded table wraps the start and each successor to 21 bits.
    Only positions in [0, 2^21) are incremented. The natural recursion
    counter starts at 24 for bounded search and at most 2^21 - 1 for local search. All literals fit even in a 31-bit OCaml int. These mappings are local to
    this standalone extraction. *)
Extract Inlined Constant Z.lxor => "(lxor)".
Extract Inlined Constant Z.shiftr => "(asr)".
Extract Inlined Constant Z.land => "(land)".
Extract Inlined Constant Z.ltb => "( < )".
Extract Inlined Constant Z.eqb => "( = )".
Extract Inlined Constant Z.add => "( + )".
Extraction Inline wrap.
Extraction Inline probe.
Extraction Inline Fix Fix_F local_search_step.
Set Extraction Output Directory "extracted_recent".
Extraction "recent_intern.ml" capacity slot intern slots_count bounded_recent local_search Canonical.resolve Numbered.locate DirectSubst.hit.
