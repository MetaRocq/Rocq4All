(* WP-V6a: the verified engines' driver run by [vm_compute] on the
   environment of [ValueDriverTests] (LazyEngineTests): LazyValueM (lazy δ,
   unfold1 = the δ-on full weak head) and EagerValueM against the current
   driver.  Run from lazy/ as v6a_pa.v. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.Lazy Require Import LazyEngineTests ValueDriverLazy ValueDriverEager.
From MetaRocq.SafeChecker Require Import TemplateConversion.
Import ListNotations.

Definition U := template_exact_universes.
Definition orc (k1 k2 : kername + nat) : bool := match k1, k2 with inr _, inl _ => true | _, _ => false end.
Definition vl Γ A t u := VDL.D.value_compare env U orc 200 Γ A Sort.type0 t u.
Definition ve Γ A t u := VDE.D.value_compare env U orc 200 Γ A Sort.type0 t u.
Definition old Γ A t u := template_compare env U 200 Γ A Sort.type0 t u.
Definition all3 Γ A t u := (vl Γ A t u, ve Γ A t u, old Γ A t u).

Example r_beta : all3 [] B (R.mkApps id_ [tru]) tru = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example r_beta_false : all3 [] B (R.mkApps id_ [tru]) fls = (Some false, Some false, Some false).
Proof. vm_compute. reflexivity. Qed.
Example r_delta_chain : all3 [] B (R.tConst double_kn []) tru = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example r_flex_flex : all3 [] B (R.tConst alias_kn []) (R.tConst double_kn []) = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example r_axiom : all3 [] B (R.tConst axiom_kn []) tru = (Some false, Some false, Some false).
Proof. vm_compute. reflexivity. Qed.
Example r_cofix_proj :
  all3 [] B (R.tProj head (R.tCoFix (stream_block tru) 0)) tru = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example r_singleton_under_case :
  all3 [] B (case_ (proof_case (R.tConstruct proof_ind 0 [])) fls) fls = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example r_open_fix_beta :
  all3 [RE.vass na B] B (R.mkApps (R.tFix (fix_ (R.tRel 0)) 0) [R.mkApps id_ [R.tRel 0]])
                        (R.mkApps (R.tFix (fix_ (R.tRel 0)) 0) [R.tRel 0]) = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.
Example r_hyp_false :
  all3 [RE.vass na B] B (R.tRel 0) tru = (Some false, Some false, Some false).
Proof. vm_compute. reflexivity. Qed.
