(* Distributed under the terms of the MIT license. *)
(** Reference-view controls only; these fixtures do not assert environment typing. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanBack LeanMutualBack
 LeanMutualTranslateRunTests LeanMutualBackTests.
From MetaRocq.SafeChecker Require Import TemplateKernelView TemplateMutualMetadata.
Import ListNotations.

Definition mv_raw : Env.global_env :=
 {| Env.universes := ContextSet.empty;
 Env.declarations := [(mb_owner,Env.InductiveDecl mb_block)];
 Env.retroknowledge := Retroknowledge.empty |}.

Example mutual_view_keeps_indexed_family_reference :
 mutual_lean_of_term (benv_of (kernel_env_view mv_raw)) mb_be (tInd (mkInd mb_owner 1) []) =
 Some (XConst ms_second_name []).
Proof. apply mutual_kernel_view_preserves_read. reflexivity. Qed.

Example mutual_view_keeps_indexed_constructor_under_binder :
 mutual_lean_of_term (benv_of (kernel_env_view mv_raw)) mb_be
 (tLambda (mkBindAnn nAnon Relevant) (tSort Sort.sSProp) (tConstruct (mkInd mb_owner 1) 0 [])) =
 Some (XLam [] (XSort LvZero) (XConst ms_ctor_name [])).
Proof. apply mutual_kernel_view_preserves_read. reflexivity. Qed.
