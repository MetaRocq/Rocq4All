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
From MetaRocq.Lazy Require Import EngineSpec ValueRep LazyNbDefs VGNbDefs VGDeclInj.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Lemmas *)
