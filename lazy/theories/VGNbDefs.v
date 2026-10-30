(* Distributed under the terms of the MIT license. *)
(** * VGNbDefs.v — the body-stripped PCUIC environment (WP-V2 §15, R1); lemmas in [VGNb]. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
Import ListNotations.

(** ** Definitions *)

Definition nb_cb (cb : constant_body) : constant_body :=
  {| cst_type := cb.(cst_type); cst_body := None;
     cst_universes := cb.(cst_universes); cst_relevance := cb.(cst_relevance);
     cst_quot := cb.(cst_quot) |}.

Definition nb_gd (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl cb => ConstantDecl (nb_cb cb)
  | InductiveDecl md => InductiveDecl md
  end.

Definition nb_env (Σ : global_env) : global_env :=
  {| universes := Σ.(universes);
     declarations := map (fun kd => (fst kd, nb_gd (snd kd))) Σ.(declarations);
     retroknowledge := Σ.(retroknowledge) |}.

Definition nb (Σ : global_env_ext) : global_env_ext := (nb_env Σ.1, Σ.2).

Definition nbc (Γ : context) : context :=
  map (fun d => {| decl_name := d.(decl_name); decl_body := None; decl_type := d.(decl_type); decl_sort := d.(decl_sort) |}) Γ.
