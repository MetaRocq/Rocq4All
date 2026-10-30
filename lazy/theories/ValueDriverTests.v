(* Distributed under the terms of the MIT license. *)
(** * The value-level driver run by [vm_compute] (WP-V1)

    PROTOTYPE tests: [ValueDriver.value_compare] in both modes (lazy δ,
    the kernel's; eager δ) against the current driver
    ([TemplateConversion.template_compare]) on [LazyEngineTests]'
    environment: β, δ (a chain, two flexible heads, an axiom), the
    cofixpoint under a projection and the singleton elimination (driver
    heads), a singleton under a relevant case, η at a product, record η,
    an open term (stuck fixpoint on a hypothesis), and the three answers
    [Some true] / [Some false] / [None]. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.Lazy Require Import LazyEngineTests ValueDriver.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.LazyLegacy Require Import TemplateConversionFuel.
Import ListNotations.

Definition U := template_exact_universes.
Definition vl Γ A t u := value_compare false env U 200 Γ A Sort.type0 t u.
Definition ve Γ A t u := value_compare true env U 200 Γ A Sort.type0 t u.
Definition old Γ A t u := template_compare env U 200 Γ A Sort.type0 t u.
(** All three answers, lazy / eager / old. *)
Definition all3 Γ A t u := (vl Γ A t u, ve Γ A t u, old Γ A t u).

Example vd_beta : all3 [] B (R.mkApps id_ [tru]) tru = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example vd_beta_false : all3 [] B (R.mkApps id_ [tru]) fls = (Some false, Some false, Some false).
Proof. vm_compute. reflexivity. Qed.
Example vd_delta_chain : all3 [] B (R.tConst double_kn []) tru = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example vd_flex_flex : all3 [] B (R.tConst alias_kn []) (R.tConst double_kn []) = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example vd_axiom : all3 [] B (R.tConst axiom_kn []) tru = (Some false, Some false, Some false).
Proof. vm_compute. reflexivity. Qed.
(* C0 (W-PLAN §14): the value engines decline cofixpoints; the old algorithm decides. *)
Example vd_cofix_proj :
  all3 [] B (R.tProj head (R.tCoFix (stream_block tru) 0)) tru = (None, None, Some true).
Proof. vm_compute. reflexivity. Qed.
Example vd_singleton :
  all3 [] B (proof_case (R.tConstruct proof_ind 0 [])) tru = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example vd_singleton_hyp :
  all3 [RE.vass na P_] B (proof_case (R.tRel 0)) tru = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example vd_singleton_under_case :
  all3 [] B (case_ (proof_case (R.tConstruct proof_ind 0 [])) fls) fls = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example vd_eta :
  all3 [] (arrow B B) id_ (R.tLambda na B (R.mkApps id_ [R.tRel 0])) = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example vd_eta_false :
  all3 [] (arrow B B) id_ (R.tLambda na B tru) = (Some false, Some false, Some false).
Proof. vm_compute. reflexivity. Qed.
Example vd_record_eta :
  all3 [RE.vass na (R.tInd record_ind [])] (R.tInd record_ind []) (box (R.tProj field (R.tRel 0))) (R.tRel 0)
  = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example vd_open_fix :
  all3 [RE.vass na B] B (R.mkApps (R.tFix (fix_ (R.tRel 0)) 0) [R.tRel 0])
                        (R.mkApps (R.tFix (fix_ (R.tRel 0)) 0) [R.tRel 0]) = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example vd_open_fix_beta :
  all3 [RE.vass na B] B (R.mkApps (R.tFix (fix_ (R.tRel 0)) 0) [R.mkApps id_ [R.tRel 0]])
                        (R.mkApps (R.tFix (fix_ (R.tRel 0)) 0) [R.tRel 0]) = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example vd_hyp_false :
  all3 [RE.vass na B] B (R.tRel 0) tru = (Some false, Some false, Some false).
Proof. vm_compute. reflexivity. Qed.
Example vd_undecided :
  all3 [] B (R.tVar "x") (R.tVar "y") = (None, None, None).
Proof. vm_compute. reflexivity. Qed.
