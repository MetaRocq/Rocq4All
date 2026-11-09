(* Distributed under the terms of the MIT license. *)
(** Separate extraction: does not alter the normal stream importer or its
    round-trip statements. See tools/lean-template-import/README.md. *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Export Require Import LeanTranslate.
From MetaRocq.Export Require Import LeanMutualTranslate LeanMutualBack LeanBack LeanStream LeanFormat LeanNorm.
From MetaRocq.SafeChecker Require Import TemplateNestedKernel TemplateDirectUnguardedGuard TemplateMutualImport.
From MetaRocq.Export Require Import ExportJsonEnv.
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
Extract Inductive bytestring.String.t => "Byte_string.t"
  [ "Byte_string.empty" "Byte_string.cons" ] "Byte_string.case".
Extract Constant bytestring.String.append => "Byte_string.append".
Extract Constant bytestring.String.eqb => "Byte_string.eqb".
Extract Constant bytestring.String.compare =>
  "(fun a b -> match Byte_string.compare a b with 0 -> Eq | n -> if n < 0 then Lt else Gt)".

Set Extraction Output Directory "mutual_extracted".
Separate Extraction run_mutual_import direct_unguarded_template_guard ExportJsonEnv.print_env import_env_stream benv_of mutual_back_environment
  mutual_back_block mutual_back_rec LeanFormat.parse_lean LeanMutualTranslate.mutual_resolve_lines
  LeanNorm.heads_of LeanNorm.canon_name LeanNorm.canon_rec_at LeanNorm.xrec_eqb.
