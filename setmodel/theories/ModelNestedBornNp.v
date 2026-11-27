(* Distributed under the terms of the MIT license. *)
(** * Run 141 (L6c): the A′ link on the born block
    Top of the linear model chain (born on np on BornPass/Env), see
    [design/R141-L6c.md].  Nothing here is used by a gate.  No axiom, no
    admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.

Set Default Goal Selector "!".

Module ModelNestedBornNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornBlock.ModelNestedBornBlock Z C.

End ModelNestedBornNp.
