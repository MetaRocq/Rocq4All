(* Distributed under the terms of the MIT license. *)
(** Derive recursor-key uniqueness from the source-only name check and actual
    resolver ownership, then establish reference arities after native emission.
    This does not prove preservation by all subsequent translator calls. *)
From Stdlib Require Import List NArith Bool Sorting.Permutation.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanNorm LeanNormProps LeanMutualTranslate LeanMutualResolve
 LeanMutualRecursorFrame LeanMutualRecursorMetadata.
Import ListNotations.

Lemma mutual_subsequence_app {A} (xs ys xs' ys' : list A) :
 mutual_subsequence xs ys -> mutual_subsequence xs' ys' ->
 mutual_subsequence (List.app xs xs') (List.app ys ys').
Proof.
 intros first second. induction first; cbn.
 - apply mutual_subsequence_prefix. exact second.
 - now constructor.
 - now constructor.
Qed.

Lemma mutual_subsequence_flat_map {A B} (f : A -> list B) xs ys :
 mutual_subsequence xs ys -> mutual_subsequence (flat_map f xs) (flat_map f ys).
Proof.
 induction 1; cbn.
 - constructor.
 - now apply mutual_subsequence_common.
 - now apply mutual_subsequence_prefix.
Qed.

Lemma mutual_flat_map_composition {A B C} (f : B -> list C) (g : A -> list B) xs :
 flat_map f (flat_map g xs) = flat_map (fun x => flat_map f (g x)) xs.
Proof. induction xs; cbn; [reflexivity|]. now rewrite flat_map_app,IHxs. Qed.

Lemma mutual_group_recursor_names members :
 mutual_subsequence (map xrec_name (flat_map xi_recs members))
   (flat_map LeanNormProps.names_of (map XDInd members)).
Proof.
 induction members as [|i members IH]; cbn [flat_map map LeanNormProps.names_of]; [constructor|].
 rewrite map_app. apply mutual_subsequence_app; [|exact IH].
 change (mutual_subsequence (map xrec_name (xi_recs i))
  (List.app (xi_name i :: map xk_name (xi_ctors i)) (map xrec_name (xi_recs i)))).
 apply mutual_subsequence_prefix. induction (map xrec_name (xi_recs i)); constructor; assumption.
Qed.

Lemma mutual_registered_names_distinct lines resolved groups members :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 In members groups ->
 NoDup (map name_key (flat_map LeanNormProps.names_of (map XDInd members))).
Proof.
 intros resolution unique registered.
 rewrite LeanNormProps.all_names_flat in unique.
 assert (source : NoDup (map name_key (flat_map LeanNormProps.names_of (rs_decls resolved)))).
 { eapply Permutation_NoDup; [|exact unique].
   apply Permutation_map,Permutation_flat_map,Permutation_sym,Permutation_rev. }
 assert (registry : NoDup (map name_key
   (flat_map LeanNormProps.names_of (mutual_registry_occurrences (List.rev groups))))).
 { eapply mutual_subsequence_nodup; [|exact source].
   apply mutual_subsequence_map,mutual_subsequence_flat_map.
   exact (mutual_resolve_occurrences lines rs_init [] resolved groups (mutual_subsequence_nil []) resolution). }
 unfold mutual_registry_occurrences in registry. rewrite mutual_flat_map_composition in registry.
 assert (chunk : NoDup (map name_key
    (flat_map LeanNormProps.names_of (List.rev (map XDInd members))))).
 { eapply (LeanNormProps.NoDup_flat_map_in name_key
    (fun members => flat_map LeanNormProps.names_of (List.rev (map XDInd members)))
    (List.rev groups) members); [exact registry|]. apply -> in_rev. exact registered. }
 eapply Permutation_NoDup; [|exact chunk].
 apply Permutation_map,Permutation_flat_map,Permutation_sym,Permutation_rev.
Qed.

Lemma mutual_recursor_keys_distinct mask rs :
 NoDup (map name_key (map xrec_name rs)) ->
 NoDup (map (fun r => kn_rec (xrec_name r) mask) rs).
Proof.
 induction rs as [|r rs IH]; cbn; intro unique; [constructor|].
 inversion unique as [|head tail absent rest]; subst. constructor; [|now apply IH].
 intros present. apply in_map_iff in present as [other [same member]].
 apply kn_rec_inj in same as [same masks]. apply absent.
 apply in_map_iff. exists (xrec_name other). split; [now rewrite same|]. now apply in_map.
Qed.

Theorem mutual_resolved_recursor_keys lines resolved groups members mask :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 In members groups ->
 NoDup (map (fun r => kn_rec (xrec_name r) mask) (flat_map xi_recs members)).
Proof.
 intros resolution unique registered. apply mutual_recursor_keys_distinct.
 eapply mutual_subsequence_nodup.
 - apply mutual_subsequence_map,mutual_group_recursor_names.
 - eapply mutual_registered_names_distinct; eassumption.
Qed.

Theorem mutual_registered_recursors_reference_ready f resolved groups members first st env uctx mask ns :
 mutual_source_names_unique f = true ->
 mutual_resolve_lines rs_init [] (lf_lines f) = IOk (resolved,groups) ->
 In members groups ->
 universe_context ns mask = IOk (env,uctx) ->
 N.shiftr mask (N.of_nat (List.length ns)) = 0%N ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)) _
 (build_mutual_recursors st env uctx mask (mutual_with_recs first (flat_map xi_recs members)))
 (okQ (mutual_recursor_global_references mask (mutual_with_recs first (flat_map xi_recs members)))).
Proof.
 intros checked resolution registered context bounded.
 eapply mutual_build_recursors_global_references; [exact context|exact bounded|].
 cbn [mutual_with_recs xi_recs]. eapply mutual_resolved_recursor_keys; [exact resolution| |exact registered].
 eapply mutual_source_names_unique_sound; eassumption.
Qed.
