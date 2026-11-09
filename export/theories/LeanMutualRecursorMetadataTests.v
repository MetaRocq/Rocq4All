(* Distributed under the terms of the MIT license. *)
(** Metadata controls; these syntax fixtures make no typing assertion. *)
From Stdlib Require Import List NArith Bool.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanTranslateRun
 LeanBack LeanBackInj LeanMutualRecursorMetadata.
Import ListNotations.
Local Open Scope bs_scope.

Definition mr_source : xrec :=
 {| xrec_name := [NStr "Family";NStr "rec"];
    xrec_univs := [[NStr "motive"];[NStr "family"]];
    xrec_type := XSort LvZero; xrec_rules := []; xrec_nparams := 0;
    xrec_nindices := 0; xrec_nmotives := 2; xrec_nminors := 0 |}.
Definition mr_constant names : Env.constant_body :=
 {| Env.cst_type := tSort Sort.sSProp; Env.cst_body := Some (tSort Sort.sSProp);
    Env.cst_universes := Polymorphic_ctx (names,UnivConstraintSet.empty);
    Env.cst_relevance := Irrelevant; Env.cst_quot := None |}.
Definition mr_record :=
 (kn_rec (xrec_name mr_source) 0,
  Env.ConstantDecl (mr_constant [nNamed "motive";nNamed "family"])).
Definition mr_environment : Env.global_env :=
 {| Env.universes := ContextSet.empty; Env.declarations := [mr_record];
    Env.retroknowledge := Retroknowledge.empty |}.

Example recursor_keeps_extra_motive_universe :
 mutual_recursor_record_metadata 0 mr_source mr_record.
Proof. split; [reflexivity|]. eexists. eexists. repeat split; reflexivity. Qed.
Example recursor_reference_counts_its_own_universes :
 univ_arity (benv_of mr_environment) false (kn_rec (xrec_name mr_source) 0) 0 = Some 2.
Proof. eapply mutual_recursor_reference_arity; [apply recursor_keeps_extra_motive_universe|reflexivity]. Qed.
Example recursor_arity_is_not_family_arity :
 univ_arity (benv_of mr_environment) false (kn_rec (xrec_name mr_source) 0) 0 <> Some 1.
Proof. rewrite recursor_reference_counts_its_own_universes. discriminate. Qed.
Example recursor_mask_restores_removed_universe :
 mutual_recursor_record_metadata 1 mr_source
 (kn_rec (xrec_name mr_source) 1,Env.ConstantDecl (mr_constant [nNamed "family"])).
Proof. split; [reflexivity|]. eexists. eexists. repeat split; reflexivity. Qed.
Example recursor_mismatched_signature_declines :
 nested_rec_signature [] (Polymorphic_ctx ([],UnivConstraintSet.empty)) 0 st_init mr_source =
 mdecline "nested recursors with different universe telescopes".
Proof. reflexivity. Qed.
