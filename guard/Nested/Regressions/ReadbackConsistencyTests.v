(* Distributed under the terms of the MIT license. *)
(** Run 339: the computable premises of [ReadbackConsistency] hold on a
    concrete environment ([nat] alone, from [ReplayClosedNat]), well formed
    under the [RecursorView] guard at the production criterion. Only
    [em_hyp] remains. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard PCUICPositivityDefault.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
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

(** Run 340: the side conditions of [RC.readback_consistency_checked] that live
    on the accepted Template environment, evaluated on the translation of [env0]. *)
Example nat_template_checks :
  match trans_global_env env0 with
  | Some checked =>
      template_axiom_freeb checked && template_params_freshb checked
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** Run 340: why [constructor_fieldsb] cannot move to [checked]. Lifting the
    field of [S] by [tUp] leaves the translation unchanged but makes
    [prod_ind_shape] fail. (Well-formedness of [env1] is not claimed.) *)
Definition ctorS_up : constructor_body :=
  {| cstr_name := "S"; cstr_args := [vass g_name g_sort (tUp g_sort g_sort natT)]; cstr_indices := [];
     cstr_type := tProd g_name g_sort g_sort natT natT; cstr_arity := 1 |}.
Definition env1 :=
  add_global_decl empty_global_env
    (nat_kn, InductiveDecl {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
      ind_bodies := [{| ind_name := "nat"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
        ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny; ind_ctors := [ctorO; ctorS_up];
        ind_projs := []; ind_relevance := Relevant |}];
      ind_universes := Monomorphic_ctx; ind_variance := None |}).

Example fields_not_erasure_invariant :
  trans_global_env env1 = trans_global_env env0 /\
  constructor_fieldsb env0 = true /\ constructor_fieldsb env1 = false.
Proof. vm_compute. repeat split. Qed.
(** Run 341: all four side conditions of [RC.readback_consistency_output] on
    the translation of [env0]. [template_constructor_fieldsb] replays the
    readback on [checked]; it can only hold if the cache reconstructed [nat]. *)
Example nat_output_checks :
  match trans_global_env env0 with
  | Some checked =>
      checked.(Ast.Env.retroknowledge) = Retroknowledge.empty /\
      (template_axiom_freeb checked && template_params_freshb checked &&
       @template_constructor_fieldsb sprop_checker_flags checked) = true
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.
End ReadbackConsistencyTests.
