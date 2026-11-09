(* Distributed under the terms of the MIT license. *)
(** Global-map metadata controls, not typing assertions. *)
From Stdlib Require Import List NArith Bool Sorting.Permutation.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanTranslateRun
 LeanBack LeanBackInj LeanMutualMetadata LeanMutualRecursorMetadata
 LeanMutualRecursorMetadataTests LeanMutualRecursorFrame LeanMutualRecursorReferences
 LeanMutualRecursorEnsure LeanMutualRecursorCompletion LeanMutualTranslate LeanMutualTranslateRunTests LeanMutualStateGrowth.
Import ListNotations.
Local Open Scope bs_scope.

Definition mf_key := kn_rec (xrec_name mr_source) 0.
Definition mf_stale := Env.ConstantDecl (mr_constant []).
Definition mf_before := KernameMap.add mf_key mf_stale (KernameMap.empty _).
Definition mf_other := (kn_rec [NStr "Other";NStr "rec"] 0,mf_stale).
Definition mf_records := [mr_record;mf_other].
Definition mf_after : benv :=
 {| bv_decls := mutual_record_globals mf_before mf_records; bv_certs := KernameMap.empty _ |}.

Example recursor_emission_overwrites_old_signature :
 lookup mf_after mf_key = Some (snd mr_record).
Proof.
 apply mutual_record_globals_lookup.
 - repeat constructor; cbn; intuition discriminate.
 - now left.
Qed.
Example recursor_emitted_arity_survives_later_record :
 univ_arity mf_after false mf_key 0 = Some 2.
Proof.
 eapply mutual_recursor_reference_arity; [apply recursor_keeps_extra_motive_universe|].
 exact recursor_emission_overwrites_old_signature.
Qed.
Example recursor_duplicate_emitted_keys_are_not_distinct :
 ~ NoDup (map fst [mr_record;(mf_key,mf_stale)]).
Proof. intro unique. inversion unique; subst. apply H1. now left. Qed.
Example recursor_duplicate_overwrite_changes_arity :
 univ_arity
 {| bv_decls := mutual_record_globals mf_before [mr_record;(mf_key,mf_stale)];
    bv_certs := KernameMap.empty _ |} false mf_key 0 = Some 0.
Proof. reflexivity. Qed.
Example recursor_partition_preserves_inventory :
 Permutation [mr_source;mr_source]
  (List.app (filter (fun _ => true) [mr_source;mr_source])
            (filter (fun _ => false) [mr_source;mr_source])).
Proof. apply Permutation_sym,mutual_partition_permutation. Qed.

Definition mf_cached_state : istate :=
 {| st_globals := mf_before; st_busy := KernameSet.empty;
    st_done := KernameSet.add (kn (xrec_name mr_source) 0) KernameSet.empty;
    st_decls := [] |}.
Example recursor_done_bit_alone_does_not_validate_header :
 KernameSet.mem (kn (xrec_name mr_source) 0) (st_done mf_cached_state) = true /\
 univ_arity {| bv_decls := st_globals mf_cached_state; bv_certs := KernameMap.empty _ |}
  false mf_key 0 = Some 0.
Proof. split; reflexivity. Qed.

(** Partially installed metadata state; no reachability or typing assertion. *)
Definition mf_missing_source : xrec :=
 {| xrec_name := [NStr "Missing";NStr "rec"]; xrec_univs := [];
    xrec_type := XSort LvZero; xrec_rules := []; xrec_nparams := 0;
    xrec_nindices := 0; xrec_nmotives := 2; xrec_nminors := 0 |}.
Definition mf_partial_group := mutual_with_recs ms_first [mr_source;mf_missing_source].
Definition mf_partial_state : istate :=
 {| st_globals := KernameMap.add mf_key (snd mr_record) (KernameMap.empty _);
    st_busy := KernameSet.add (kn (xrec_name mr_source) 0)
      (KernameSet.add (kn (xrec_name mf_missing_source) 0) KernameSet.empty);
    st_done := KernameSet.empty; st_decls := [] |}.
Example recursor_partial_group_has_valid_present_headers :
 mutual_recursors_present_headers 0 mf_partial_group mf_partial_state.
Proof.
 intros r [<-|[<-|[]]] installed G environment.
 - unfold univ_arity,lookup. rewrite environment. reflexivity.
 - discriminate installed.
Qed.
Example recursor_partial_group_has_no_false_done_claims :
 mutual_recursors_done_available 0 mf_partial_group mf_partial_state.
Proof. intros r member done. discriminate done. Qed.
Example recursor_partial_group_is_not_fully_installed :
 ~ mutual_recursor_global_references 0 mf_partial_group mf_partial_state.
Proof.
 intro complete. specialize (complete
   {| bv_decls := st_globals mf_partial_state; bv_certs := KernameMap.empty _ |}
   eq_refl mf_missing_source (or_intror (or_introl eq_refl))).
 discriminate complete.
Qed.
Example recursor_requested_header_already_usable :
 mutual_requested_recursor 0 mr_source mf_partial_state.
Proof.
 intros G environment. eapply recursor_partial_group_has_valid_present_headers;
 [now left|reflexivity|exact environment].
Qed.

Definition mf_replaced := push mf_cached_state mf_key (snd mr_record).
Example translator_growth_allows_compatible_or_incompatible_overwrite :
 mutual_growth_from mf_cached_state (st_globals mf_replaced) (st_decls mf_replaced).
Proof. apply mutual_growth_push,mutual_growth_seed. Qed.
Example translator_growth_does_not_assert_header_identity :
 univ_arity {| bv_decls := st_globals mf_cached_state; bv_certs := KernameMap.empty _ |}
  false mf_key 0 = Some 0 /\
 univ_arity {| bv_decls := st_globals mf_replaced; bv_certs := KernameMap.empty _ |}
  false mf_key 0 = Some 2.
Proof. split; reflexivity. Qed.

Example done_fold_retains_prior_and_marks_new_key :
 let prior := kn [NStr "Prior";NStr "rec"] 0 in
 let updated := fold_left (fun bits key => KernameSet.add key bits)
   [kn (xrec_name mr_source) 0] (KernameSet.add prior KernameSet.empty) in
 KernameSet.mem prior updated = true /\
 KernameSet.mem (kn (xrec_name mr_source) 0) updated = true.
Proof.
 cbv beta zeta. split; apply mutual_done_fold.
 - right. reflexivity.
 - left. now left.
Qed.

Example done_fold_does_not_mark_foreign_recursor :
 KernameSet.mem (kn [NStr "Foreign";NStr "rec"] 0)
  (fold_left (fun bits key => KernameSet.add key bits)
   [kn (xrec_name mr_source) 0] KernameSet.empty) = false.
Proof. reflexivity. Qed.

Example cached_done_without_record_is_not_completion :
 ~ mutual_completed_recursor_records 0 (mutual_with_recs ms_first [mr_source]) mf_cached_state.
Proof.
 intro completed. destruct (completed mr_source (or_introl eq_refl))
  as [marked [record [present metadata]]]. contradiction present.
Qed.
