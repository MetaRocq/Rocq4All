(* Distributed under the terms of the MIT license. *)
(** Global-map metadata controls, not typing assertions. *)
From Stdlib Require Import List NArith Bool Sorting.Permutation.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanTranslateRun
 LeanBack LeanBackInj LeanMutualMetadata LeanMutualRecursorMetadata
 LeanMutualRecursorMetadataTests LeanMutualRecursorFrame LeanMutualRecursorReferences.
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
