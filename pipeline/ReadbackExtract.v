(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Export Require LeanStringPrimitive ImportUnified.
From MetaRocq.SetModel Require Import ReadbackPipeline.
From MetaRocq.Pipeline Require NatLitExtract.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOCamlInt63
  ExtrOCamlFloats ExtrOCamlPString ExtrOCamlPArray.

(** Share the pipeline's native strings and literals. Leave the checker,
    prefix operations and declaration lookups in their extracted form. *)
Extract Constant PrimArray.array "'a" => "Parray.t".
Extraction Inline PrimArray.array.
Extract Inductive bytestring.String.t => "Byte_string.t"
  [ "Byte_string.empty" "Byte_string.cons" ] "Byte_string.case".
Extract Constant bytestring.String.append => "Byte_string.append".
Extract Constant bytestring.String.eqb => "Byte_string.eqb".
Extract Constant bytestring.String.compare =>
  "(fun a b -> match Byte_string.compare a b with 0 -> Eq | n -> if n < 0 then Lt else Gt)".
Extract Constant LeanStringPrimitive.primitive_payload => "Lean_string_runtime.primitive_payload".
Extract Constant LeanStringPrimitive.literal_payload => "Lean_string_runtime.literal_payload".
Set Warnings "-extraction-opaque-accessed,-extraction-logical-axiom,-extraction-reserved-identifier".
Extraction Language OCaml.
Set Extraction Output Directory "_build_readback".
Separate Extraction ReadbackPipeline.check ImportUnified.detect_dialect.
