(* Distributed under the terms of the MIT license. *)
(** Metadata/cache controls. The empty fake cache is not a reachable state;
    the operational-prefix proof below rules out reaching it from st_init. *)
From Stdlib Require Import List NArith.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanTranslateRun
 LeanNorm LeanNormProps LeanMutualTranslate LeanMutualTranslateRunTests
 LeanMutualRecursorMetadataTests LeanMutualRecursorFrameTests LeanMutualImportRequestsTests
 LeanMutualDone.
Import ListNotations.
Definition md_source := [XDInd mq_first;XDInd ms_second].
Lemma md_names_unique : NoDup (map name_key (LeanNorm.all_names md_source)).
Proof. apply LeanNormProps.names_unique_spec. reflexivity. Qed.
Lemma md_observed : rec_in md_source mq_first mr_source.
Proof. split;now left. Qed.
Example initial_done_cache_valid :
 mutual_done (xrec_name mr_source) 0 (List.length (xrec_univs mr_source)) st_init.
Proof. apply mutual_done_seed. Qed.
Example empty_done_cache_invalid :
 ~ mutual_done (xrec_name mr_source) 0 (List.length (xrec_univs mr_source)) mf_cached_state.
Proof.
 intro valid. destruct (valid eq_refl) as [record [present metadata]]. contradiction.
Qed.
Lemma md_symbol_authorities :
 mutual_done_symbols (xrec_name mr_source) 0 (List.length (xrec_univs mr_source)) mq_symbols.
Proof. exact (done_source_symbols md_source md_names_unique mq_first mr_source 0 md_observed). Qed.
Lemma md_group_authorities :
 mutual_done_groups (xrec_name mr_source) 0 (List.length (xrec_univs mr_source)) mq_groups.
Proof.
 intros name members selected. unfold mutual_group_for,mq_groups in selected.
 cbn [find] in selected.
 match type of selected with context[if ?test then _ else _] => destruct test end;[|discriminate].
 injection selected as <-. constructor.
 - apply (done_source_inductive md_source md_names_unique mq_first mr_source 0 md_observed mq_first). now left.
 - constructor;[|constructor].
   apply (done_source_inductive md_source md_names_unique mq_first mr_source 0 md_observed ms_second). now right;left.
Qed.
Example empty_cached_request_unreachable :
 ~ mutual_call_prefix md_source mq_groups (CEnsure mf_cached_state (xrec_name mr_source) 0) _
    (mutual_step mq_symbols mq_groups (CImport st_init md_source)).
Proof.
 intro reached. apply empty_done_cache_invalid.
 eapply (mutual_done_prefix_valid md_source mq_groups
   (xrec_name mr_source) 0 (List.length (xrec_univs mr_source))
   md_symbol_authorities md_group_authorities _ _ _ reached).
 eapply owp_mono;[intros;exact I|].
 eapply mutual_done_step_wp;[exact md_symbol_authorities|exact md_group_authorities|apply mutual_done_seed].
Qed.
Example masked_source_arity_restores_removed_universe : done_source_arity 2 1 = 2.
Proof. reflexivity. Qed.
Example out_of_range_mask_needs_the_source_bound : done_source_arity 1 2 = 2.
Proof. reflexivity. Qed.
