(* Distributed under the terms of the MIT license. *)
(** Synthetic cache controls, not reachable-state or typing claims. *)
From Stdlib Require Import List.
From Partial Require Import PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanMutualTranslate
 LeanMutualTranslateRunTests LeanMutualRecursorMetadataTests LeanMutualRecursorFrameTests
 LeanMutualImportRequests LeanMutualStateGrowth LeanMutualBusy.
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

(** A successful done-cache return may be idle without having emitted a
    declaration. This control is deliberately not a reachable-state claim. *)
Example idle_cached_request_need_not_be_emitted :
 mutual_idle_request_recorded mq_symbols mq_groups mf_cached_state (xrec_name mr_source) /\
 st_decls mf_cached_state = [].
Proof.
 split;[|reflexivity]. exists mf_cached_state,mf_cached_state.
 split;[intro key;reflexivity|]. split;[intro key;reflexivity|].
 split;[constructor|apply mutual_growth_seed].
Qed.

Example partial_busy_state_is_not_idle : ~ mutual_idle mf_partial_state.
Proof.
 intro idle. specialize (idle (kn (xrec_name mr_source) 0)). discriminate idle.
Qed.

Example group_busy_cleanup_preserves_outer_key :
 let outer := kn [NStr "Outer";NStr "rec"] 0 in
 let inner := kn [NStr "Inner";NStr "rec"] 0 in
 let during := set_busy st_init (KernameSet.add inner (KernameSet.add outer KernameSet.empty)) in
 mutual_busy (KernameSet.add outer KernameSet.empty)
   (set_busy during (KernameSet.remove inner (st_busy during))) /\
 KernameSet.mem outer (KernameSet.remove inner (st_busy during)) = true.
Proof.
 cbv zeta. split;[|reflexivity].
 exact (mutual_busy_cleared (KernameSet.add (kn [NStr "Outer";NStr "rec"] 0) KernameSet.empty)
  (set_busy st_init (KernameSet.add (kn [NStr "Inner";NStr "rec"] 0)
   (KernameSet.add (kn [NStr "Outer";NStr "rec"] 0) KernameSet.empty)))
  [kn [NStr "Inner";NStr "rec"] 0] (fun key found => found)).
Qed.
