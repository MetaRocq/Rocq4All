(* Distributed under the terms of the MIT license. *)
(** * LazyNb.v — the body-stripped environment, Ast side (WP-V2 §15, R1)

    δ-free reduction is reduction in the environment whose constants and
    context variables have no bodies ([nb_t], [nbc_t]).  Kernel:
    [conversion.ml] at [RedFlags] without δ never consults a body.  The
    reflection ([LazyReflect.ired_trans]) is generic in the environment;
    it is instantiated here at the stripped one with the machine's
    δ-off flags ([ired_trans_nb]). *)

From Stdlib Require Import List Arith Lia Bool Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From IL2 Require Import IL ILRed.
From MetaRocq.Lazy Require Import LazyIndex LazyFront TemplateRed LazyAstLemmas LazyReflect LazyNbDefs.
Import ListNotations.

Set Default Goal Selector "!".

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

(** ** Lemmas *)
