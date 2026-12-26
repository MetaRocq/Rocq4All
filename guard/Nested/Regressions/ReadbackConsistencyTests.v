(* Distributed under the terms of the MIT license. *)
(** Run 339: the computable premises of [ReadbackConsistency] hold on a
    concrete environment ([nat] alone, from [ReplayClosedNat]), well formed
    under the [RecursorView] guard at the production criterion. Only
    [em_hyp] remains. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory ModelAxioms SupportedDec RecursorView ReplayClosedNat ReadbackConsistency.
Set Default Goal Selector "!".

Module ReadbackConsistencyTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module RC := ReadbackConsistency.ReadbackConsistency Z C.
Import NatEnv.

Example nat_checks :
  axiom_freeb env0 = true /\ RC.S.D.direct_okb env0 = true /\ constructor_fieldsb env0 = true.
Proof. vm_compute. repeat split. Qed.

Theorem nat_recursor_consistent (em : RC.S.D.em_hyp) na s t :
  Sort.is_propositional s = true ->
  @typing sprop_checker_flags RecursorView.checker (empty_ext env0) []
    t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  destruct nat_checks as [ha [hok hf]].
  exact (@RC.recursor_wf_consistency sprop_checker_flags em env0 na s t
    (@env0_wf RecursorView.checker) eq_refl ha hok hf).
Qed.
End ReadbackConsistencyTests.
