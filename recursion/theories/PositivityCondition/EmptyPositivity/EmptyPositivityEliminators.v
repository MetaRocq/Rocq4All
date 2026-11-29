(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Environment BasicAst Universes.
From MetaRocq.PElim Require Import PElimEliminators.
From MetaRocq.PCUIC Require PCUICAst.

(** EmptyPositivity admits no constructors, so every constructor argument is unsupported. *)
Definition empty_positivity_induction_hypotheses : induction_hypothesis_scheme :=
  fun _ _ _ _ => None.

Module PCUICEmptySignature := EmptyEliminatorSignature PCUICAst.PCUICTerm PCUICAst.PCUICEnvironment.
