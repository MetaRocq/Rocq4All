(* Distributed under the terms of the MIT license. *)
(** Run 45 (topic D2): tests of the conversion-aware late check, the
    fifteenth switch [mvp_dx] of [mvp_hkcusxwnoplcitbd_on].

    A late field (a field after the first container occurrence that has
    no occurrence itself) is typed in the source environment.  Up to run
    44 this was done by [mvp_check_app], which compares types literally;
    behind [mvp_dx] a field refused that way is typed by [mvp_infer_cv]
    at the oracle [mvp_late_cv] ([mvp_late_fieldb_d]), the inferred type
    being literally the sort of the field.

    The block [r45_blk s A] is
    [node (n : A) (u : list U) (t : T (S n)) : T (S n)]: the late field
    [t] applies the constructor [S] to [n : A] where [nat] is expected.

    - A1 [A := cva_natalias], a constant with body [nat]: accepted by the
      live gate, refused by the frozen run 44 gate [mvp_env_okb_n_r45a];
    - A0 [A := nat]: accepted by both (the old comparison succeeds);
    - refused neighbours: N1 [A := cva_listalias] (a constant with body
      [list nat]), N2 [A := cva_natax] (a constant without body), N3
      [A := cva_natalias1 : Type1] (the field sort differs).

    The environment has a lifted type ([ubox] of run 30), which the late
    alternatives of the gate ask for ([mvp_s2_preb]).  One statement,
    checked once by a VM cast (about 3 s). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetTheory NestedMutualSyntax NestedMutualSyntaxTests
  NestedMutualDeclarations NestedMutualDeclarationsTests NestedMutualBoxTests ModelNestedUniverseGuardTests
  NestedSupportedTarget NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedRepeatedSpecializationTests
  NestedMvpCompileTests NestedMvpInfer NestedMvpConv NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn NestedMvpStripPass
  ModelNestedGenv ModelNestedEnv ModelNestedEnvTests ModelNestedUxTests NestedMvpZeta SupportedNestedSpec.

Module ModelNestedCvTests (Import Z : IZFU) (Import C : ChoiceOp Z).
  Module Import U := ModelNestedUxTests.ModelNestedUxTests Z C.
  Import U.T.
  Local Open Scope bs_scope.

  (** the nine constants of [cvi_env] on top of the run 30 environment *)
  Definition r45_env := List.app (firstn 9 cvi_env) r30_env.
  Definition r45_E md := (nm_source, InductiveDecl md) :: r45_env.
  Definition r45_blk (s : Sort.t) (A : term) := idx_node_block
    (ncv_argument nm_name s Sort.type0 (nfv_constant A) (idx_arg idx_list_u
      (idx_arg (nfv_recursive 0 [idx_succ (tRel 1)]) (ncv_result [idx_succ (tRel 2)])))).
  Definition r45_A1 := r45_blk Sort.type0 cva_natalias.
  Definition r45_A0 := r45_blk Sort.type0 nmc_nat.
  Definition r45_N1 := r45_blk Sort.type0 (tConst cva_listalias_name []).
  Definition r45_N2 := r45_blk Sort.type0 (tConst cva_natax_name []).
  Definition r45_N3 := r45_blk Sort.type1 (tConst cva_natalias1_name []).
  (** live gate, frozen run 44 gate *)
  Definition r45_V md := (E.mvp_env_okb_n (orc := up_orc) [] (r45_E md), E.mvp_env_okb_n_r45a (orc := up_orc) [] (r45_E md)).
  Example r45_late_cv :
    map r45_V [r45_A1; r45_A0; r45_N1; r45_N2; r45_N3] =
    [(true, false); (true, true); (false, false); (false, false); (false, false)].
  Proof. vm_cast_no_check (@eq_refl _ [(true, false); (true, true); (false, false); (false, false); (false, false)]). Qed.
End ModelNestedCvTests.
