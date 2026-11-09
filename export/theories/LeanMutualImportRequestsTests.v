(* Distributed under the terms of the MIT license. *)
(** Synthetic cache controls, not reachable-state or typing claims. *)
From Stdlib Require Import List.
From Partial Require Import PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanMutualTranslate
 LeanMutualTranslateRunTests LeanMutualRecursorMetadataTests LeanMutualRecursorFrameTests
 LeanMutualImportRequests LeanMutualStateGrowth.
Import ListNotations.

Definition mq_first := mutual_with_recs ms_first [mr_source].
Definition mq_symbols := symbol_table [XDInd mq_first;XDInd ms_second].
Definition mq_groups := [[mq_first;ms_second]].

Example source_requests_include_every_recursor :
 mutual_source_requests [XDInd mq_first;XDInd ms_second] =
 [xi_name ms_first;xrec_name mr_source;xi_name ms_second].
Proof. reflexivity. Qed.

Example recorded_cached_request_need_not_be_emitted :
 mutual_request_recorded mq_symbols mq_groups mf_cached_state (xrec_name mr_source) /\
 st_decls mf_cached_state = [].
Proof.
 split; [|reflexivity]. exists mf_cached_state,mf_cached_state.
 split; [constructor|apply mutual_growth_seed].
Qed.
