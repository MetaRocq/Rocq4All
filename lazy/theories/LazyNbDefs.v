(* Distributed under the terms of the MIT license. *)
(** * LazyNbDefs.v — the body-stripped Ast environment (WP-V2 §15, R1); lemmas in [LazyNb]. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

(** ** Definitions *)

Definition nb_cb (cb : E.constant_body) : E.constant_body :=
  {| E.cst_type := cb.(E.cst_type); E.cst_body := None;
     E.cst_universes := cb.(E.cst_universes); E.cst_relevance := cb.(E.cst_relevance);
     E.cst_quot := cb.(E.cst_quot) |}.

Definition nb_gd (d : E.global_decl) : E.global_decl :=
  match d with
  | E.ConstantDecl cb => E.ConstantDecl (nb_cb cb)
  | E.InductiveDecl md => E.InductiveDecl md
  end.

Definition nb_t (Σ : E.global_declarations) : E.global_declarations :=
  map (fun kd => (fst kd, nb_gd (snd kd))) Σ.

Definition nbc_t (Γ : E.context) : E.context :=
  map (fun d => {| B.decl_name := d.(B.decl_name); B.decl_body := None; B.decl_type := d.(B.decl_type) |}) Γ.
