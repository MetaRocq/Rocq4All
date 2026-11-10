(* Distributed under the terms of the MIT license. *)
(** Metadata controls; synthetic states are not environment typing claims. *)
From Stdlib Require Import List NArith Bool.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun LeanNorm
 LeanMutualQuotientMetadata LeanMutualQuotientDone LeanMutualSourceQuotients.
Import ListNotations.
Local Open Scope bs_scope.
Definition qd_source : xquot :=
 {| xq_kind := QType; xq_name := quot_name; xq_univs := [[NStr "u"]]; xq_type := XSort LvZero |}.
Definition qd_context := Polymorphic_ctx ([],UnivConstraintSet.empty).
Definition qd_primitive := quot_prim_decl QType qd_context.
Definition qd_definition : Env.constant_body :=
 match quot_sprop_def QType 1 with
 | Some (T,B) => {| Env.cst_type := T; Env.cst_body := Some B; Env.cst_universes := qd_context;
     Env.cst_relevance := Irrelevant; Env.cst_quot := None |}
 | None => qd_primitive
 end.
Definition qd_without_body (c:Env.constant_body) :=
 {| Env.cst_type := Env.cst_type c; Env.cst_body := None; Env.cst_universes := Env.cst_universes c;
    Env.cst_relevance := Env.cst_relevance c; Env.cst_quot := Env.cst_quot c |}.

Example quotient_zero_mask_has_fixed_primitive_shape : quotient_primitive_shape QType 0 qd_primitive.
Proof. repeat split;reflexivity. Qed.
Example quotient_nonzero_mask_has_fixed_definition : quotient_primitive_shape QType 1 qd_definition.
Proof. do 3 eexists. repeat split;reflexivity. Qed.
Example quotient_nonzero_mask_requires_a_body :
 ~ quotient_primitive_shape QType 1 (qd_without_body qd_definition).
Proof. intros (T & B0 & B & _ & _ & _ & impossible & _). discriminate impossible. Qed.
Example quotient_unknown_mask_has_no_fixed_definition : ~ quotient_primitive_shape QType 3 qd_definition.
Proof. intros (T & B0 & B & impossible & _). discriminate impossible. Qed.
Example quotient_cache_valid_initially : QuotientCache.mutual_done [XDQuot qd_source] [] qd_source 1 st_init.
Proof. apply QuotientCache.mutual_done_seed. Qed.
Definition qd_uncertified : istate :=
 {| st_globals := KernameMap.empty _; st_busy := KernameSet.empty;
    st_done := KernameSet.add (kn quot_name 0) KernameSet.empty;
    st_decls := [(kn quot_name 0,Env.ConstantDecl qd_primitive)] |}.
Example quotient_done_without_signature_certificate_is_invalid :
 ~ QuotientCache.mutual_done [XDQuot qd_source] [] qd_source 0 qd_uncertified.
Proof.
 intros valid. specialize (valid eq_refl).
 destruct valid as [primitive [certificate [present [cert_present metadata]]]].
 destruct cert_present as [<-|[]]. destruct metadata as [_ [key _]]. discriminate key.
Qed.
Example quotient_source_authority_is_derived :
 QuotientCache.mutual_done_symbols qd_source 1 (symbol_table [XDQuot qd_source]).
Proof.
 apply quotient_source_symbols;[|now left]. cbn. repeat constructor;cbn;intuition discriminate.
Qed.
