(* Distributed under the terms of the MIT license. *)
From MetaRocq.Pipeline Require Import LNReplayPolicy.
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt.
Extract Inlined Constant PeanoNat.Nat.max => "Stdlib.max".
Extract Inlined Constant BinInt.Z.ltb => "( < )".
Extract Inlined Constant BinInt.Z.eqb => "( = )".
Extract Inlined Constant Datatypes.length => "Stdlib.List.length".
Extract Inlined Constant List.nth_error => "Stdlib.List.nth_opt".
Extract Inlined Constant SubstReads.advance => "(fun m -> m asr 1)".
Extract Inlined Constant BinInt.Z.odd => "(fun m -> (m land 1) = 1)".
Extraction Inline inst_arg inst_index.
Extraction Inline Fix Fix_F AppSpine.probe_step.
Set Extraction Output Directory "extracted_recent".
Extraction "ln_replay_policy.ml" replay_at replay retain at_capacity last_lookup matches registration_matches word_cutoff cover chain outer_lookup small_index slice_prefix inst_index inst_at inst_select DelayedSpine.apply_pending DelayedSpine.apply_eager AppSpine.probe AppSpine.matches_from SubstReads.compatible.
