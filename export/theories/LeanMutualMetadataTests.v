(* Distributed under the terms of the MIT license. *)
(** Metadata-only fixtures, not typing assertions. *)
From Stdlib Require Import List NArith Bool.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanNorm LeanTranslate LeanTranslateRun
 LeanBack LeanBackInj LeanMutualTranslate LeanMutualBack LeanMutualBackTests
 LeanMutualTranslateRunTests LeanMutualMetadata.
Import ListNotations.

Definition mm_stage : Env.mutual_inductive_body :=
 {| Env.ind_finite := Finite; Env.ind_npars := 0; Env.ind_npars_rec := 0;
 Env.ind_params := []; Env.ind_bodies := [mb_body ms_first_name []; mb_body ms_second_name []];
 Env.ind_universes := Polymorphic_ctx ([],UnivConstraintSet.empty); Env.ind_variance := None |}.
Definition mm_G : benv :=
 {| bv_decls := KernameMap.add mb_owner (Env.InductiveDecl mm_stage) (KernameMap.empty _);
 bv_certs := KernameMap.empty _ |}.
Definition mm_completed : benv :=
 {| bv_decls := KernameMap.add mb_owner (Env.InductiveDecl mb_block) (bv_decls mm_G);
 bv_certs := bv_certs mm_G |}.

Example metadata_temporary_arities_complete :
 mutual_decl_metadata (Env.InductiveDecl mm_stage) (Env.InductiveDecl mb_block).
Proof.
 split; [reflexivity|]. repeat constructor; cbn; try reflexivity;
 intros j c impossible; apply nth_error_In in impossible; contradiction.
Qed.
Example metadata_completion_is_frame : mutual_back_metadata mm_G mm_completed.
Proof.
 apply mutual_global_metadata_add. intros old found.
 assert (selected : KernameMap.find mb_owner (bv_decls mm_G) = Some (Env.InductiveDecl mm_stage)) by reflexivity.
 rewrite selected in found. inversion found; subst. apply metadata_temporary_arities_complete.
Qed.
Example metadata_family_reference_survives_completion :
 mutual_lean_of_term mm_completed mb_be
 (tLambda (mkBindAnn nAnon Relevant) (tSort Sort.sSProp) (tInd (mkInd mb_owner 1) [])) =
 Some (XLam [] (XSort LvZero) (XConst ms_second_name [])).
Proof. eapply mutual_metadata_read; [apply metadata_completion_is_frame|reflexivity]. Qed.
Example metadata_new_constructor_readable :
 mutual_lean_of_term mm_completed mb_be (tConstruct (mkInd mb_owner 1) 0 []) =
 Some (XConst ms_ctor_name []).
Proof. reflexivity. Qed.
Example metadata_renaming_family_is_not_frame :
 ~ mutual_body_metadata (mb_body ms_first_name []) (mb_body ms_second_name []).
Proof. intros [names _]. discriminate names. Qed.
Example metadata_dropping_constructor_is_not_frame :
 ~ mutual_body_metadata (mb_body ms_second_name [mb_constructor]) (mb_body ms_second_name []).
Proof.
 intros [_ constructors]. destruct (constructors 0 mb_constructor eq_refl) as [c [found _]]. discriminate found.
Qed.
Example metadata_changed_universe_is_not_frame :
 ~ mutual_decl_metadata (Env.InductiveDecl mm_stage)
 (Env.InductiveDecl {| Env.ind_finite := Finite; Env.ind_npars := 0; Env.ind_npars_rec := 0;
 Env.ind_params := []; Env.ind_bodies := Env.ind_bodies mm_stage;
 Env.ind_universes := Monomorphic_ctx; Env.ind_variance := None |}).
Proof. intros [universes _]. discriminate universes. Qed.

Definition mm_later_key := kn [NStr "later"] 0.
Definition mm_later : Env.constant_body :=
 {| Env.cst_type := tSort Sort.sSProp; Env.cst_body := Some (tSort Sort.sSProp);
 Env.cst_universes := Monomorphic_ctx; Env.cst_relevance := Relevant; Env.cst_quot := None |}.
Definition mm_extended : benv :=
 {| bv_decls := KernameMap.add mm_later_key (Env.ConstantDecl mm_later) (bv_decls mm_completed);
 bv_certs := bv_certs mm_completed |}.
Example metadata_later_decl_preserves_constructor :
 mutual_lean_of_term mm_extended mb_be (tConstruct (mkInd mb_owner 1) 0 []) =
 Some (XConst ms_ctor_name []).
Proof. eapply mutual_metadata_read; [apply mutual_global_metadata_add_fresh; reflexivity|reflexivity]. Qed.
