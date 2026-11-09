(* Distributed under the terms of the MIT license. *)
(** Syntax/metadata controls, not environment typing claims. *)
From Stdlib Require Import List NArith Bool.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanNorm LeanMutualConstantDone LeanMutualSourceConstants.
Import ListNotations.
Local Open Scope bs_scope.
Definition cd_source : xconst :=
 {| xc_name := [NStr "ConstantProbe"]; xc_univs := [[NStr "u"]];
    xc_type := XSort LvZero; xc_body := Some (XSort LvZero); xc_theorem := false |}.
Definition cd_constant (defined : bool) names : Env.constant_body :=
 {| Env.cst_type := tSort Sort.sSProp;
    Env.cst_body := if defined then Some (tSort Sort.sSProp) else None;
    Env.cst_universes := Polymorphic_ctx (names,UnivConstraintSet.empty);
    Env.cst_relevance := Irrelevant; Env.cst_quot := None |}.
Definition cd_record defined names :=
 (kn (xc_name cd_source) 0, Env.ConstantDecl (cd_constant defined names)).
Definition cd_state defined names : istate :=
 {| st_globals := KernameMap.empty _; st_busy := KernameSet.empty;
    st_done := KernameSet.add (kn (xc_name cd_source) 0) KernameSet.empty;
    st_decls := [cd_record defined names] |}.
Example constant_definition_record_keeps_body :
 ConstantCache.done_record (xc_name cd_source) 0 1 true (cd_record true [nNamed "u"]).
Proof. split;[reflexivity|]. eexists. repeat split;reflexivity. Qed.
Example constant_axiom_record_keeps_absence :
 ConstantCache.done_record (xc_name cd_source) 0 1 false (cd_record false [nNamed "u"]).
Proof. split;[reflexivity|]. eexists. repeat split;reflexivity. Qed.
Example constant_definition_cannot_be_cached_as_axiom :
 ~ ConstantCache.mutual_done (xc_name cd_source) 0 1 true (cd_state false [nNamed "u"]).
Proof.
 intro valid. specialize (valid eq_refl).
 destruct valid as [record [[same|impossible] [_ [c [decl [shape header]]]]]];
 [subst record|contradiction]. inversion decl;subst c. discriminate shape.
Qed.
Example constant_axiom_cannot_acquire_a_cached_body :
 ~ ConstantCache.mutual_done (xc_name cd_source) 0 1 false (cd_state true [nNamed "u"]).
Proof.
 intro valid. specialize (valid eq_refl).
 destruct valid as [record [[same|impossible] [_ [c [decl [shape header]]]]]];
 [subst record|contradiction]. inversion decl;subst c. discriminate shape.
Qed.
Example constant_stale_universe_header_invalidates_cache :
 ~ ConstantCache.mutual_done (xc_name cd_source) 0 1 true (cd_state true []).
Proof.
 intro valid. specialize (valid eq_refl).
 destruct valid as [record [[same|impossible] [_ [c [decl [shape header]]]]]];
 [subst record|contradiction]. inversion decl;subst c. discriminate header.
Qed.
Example constant_cache_valid_initially :
 ConstantCache.mutual_done (xc_name cd_source) 0 1 true st_init.
Proof. apply ConstantCache.mutual_done_seed. Qed.
Example constant_source_authority_is_derived :
 ConstantCache.mutual_done_symbols (xc_name cd_source) 0 1 true (symbol_table [XDConst cd_source]).
Proof.
 apply constant_source_symbols;[constructor;[cbn;tauto|constructor]|now left].
Qed.
