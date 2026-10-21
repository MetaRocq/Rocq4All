(* Distributed under the terms of the MIT license. *)
(** * VGNb.v — the body-stripped environment, PCUIC side (WP-V2 §15, R1)

    [nb Σ]: every constant's body removed; [nbc Γ]: every context body
    removed.  An annotated step in [(nb Σ, nbc Γ)] is a δ-free step of
    [(Σ, Γ)] ([red1a_nb_incl]).  [renv P]: the environment the witness
    chain of a held value is read in (δ on: the program's; δ off: the
    stripped one). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import EngineSpec ValueRep LazyNbDefs.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Definitions *)

Definition nb_cb (cb : constant_body) : constant_body :=
  {| cst_type := cb.(cst_type); cst_body := None;
     cst_universes := cb.(cst_universes); cst_relevance := cb.(cst_relevance) |}.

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
