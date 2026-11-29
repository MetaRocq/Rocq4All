(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require NatLit.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.Recursion.Translation Require Import PCUICToPElim.

Definition test_environment : PElimAst.PElimEnvironment.global_env_ext :=
  PElimAst.PElimEnvironment.empty_ext PElimAst.PElimEnvironment.empty_global_env.

Local Abbreviation run_translation :=
  (translate_term
    (fun _ _ _ _ branches =>
      match branches with
      | [([_], body)] => Some body
      | _ => None
      end)
    (fun _ defs focus => Some (PElimAst.tRel (List.length defs + focus)))
    (fun _ defs focus => Some (PElimAst.tRel (S (List.length defs + focus))))).

Example translate_fix_handler :
  run_translation test_environment (PCUICAst.tFix [] 2) = Some (PElimAst.tRel 2).
Proof. reflexivity. Qed.

Example translate_cofix_handler :
  run_translation test_environment (PCUICAst.tCoFix [] 2) = Some (PElimAst.tRel 3).
Proof. reflexivity. Qed.

Definition branch_name : aname := mkBindAnn (nNamed "arg") Relevant.
Definition case_ind : inductive := mkInd (MPfile ["ReverseTranslationTests"], "I") 0.

Example translate_case_branch :
  run_translation test_environment
    (PCUICAst.tCase (mk_case_info case_ind 0 Relevant)
      (PCUICAst.mk_predicate [] [] Sort.type0 [] [] (PCUICAst.tSort Sort.type0))
      (PCUICAst.tRel 0)
      [PCUICAst.mk_branch
        [PCUICAst.PCUICEnvironment.vass branch_name (Sort.super Sort.type0)
          (PCUICAst.tSort Sort.type0)]
        (PCUICAst.tProd branch_name (Sort.super Sort.type0) (Sort.super Sort.type0)
          (PCUICAst.tSort Sort.type0) (PCUICAst.tSort Sort.type0))]) =
  Some (PElimAst.tProd branch_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (PElimAst.tSort Sort.type0) (PElimAst.tSort Sort.type0)).
Proof. reflexivity. Qed.

Example translate_lifts_and_literal :
  forall ind,
  run_translation test_environment
    (PCUICAst.tUpA (PCUICAst.tUp Sort.type0 Sort.type1 (PCUICAst.tRel 0))
      Sort.type1 (PCUICAst.tNat ind (NatLit.NatLit 5%N))) =
  Some (PElimAst.tUpA (PElimAst.tUp Sort.type0 Sort.type1 (PElimAst.tRel 0))
    Sort.type1 (PElimAst.tNat ind (NatLit.NatLit 5%N))).
Proof. reflexivity. Qed.
