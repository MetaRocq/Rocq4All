(* Distributed under the terms of the MIT license. *)
(** Connect the model's valuation-invariant block fixed point with the
    ordinary predicate fixed points used by observed mutual signatures.
    Taking the invariant core of a candidate is logical quantification;
    it does not require a quotient, chosen representative or new choice axiom. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelRecursive NestedFixedPoint.
Module ModelNestedInvariantFixedPoint (Import Z : IZFU).
Include ModelRecursive.ModelRecursive Z.
Import L.
Set Default Goal Selector "!".
Definition invariant_core (R : vfam) : vfam :=
 fun w j args x => forall w', vagree w w' -> R w' j args x.
Lemma invariant_core_invariant R : vfam_inv (invariant_core R).
Proof.
 intros w w' [mono poly] j args x h w'' [mono' poly']. apply h.
 split; intro l; [now rw mono mono'|now rw poly poly'].
Qed.
Lemma invariant_core_counit R : vfam_le (invariant_core R) R.
Proof. intros w j args x h. apply (h w). split; reflexivity. Qed.
Lemma invariant_core_unit R : vfam_inv R -> vfam_le R (invariant_core R).
Proof. intros inv w j args x h w' same. exact (inv w w' same j args x h). Qed.
Lemma invariant_core_mono R S : vfam_le R S -> vfam_le (invariant_core R) (invariant_core S).
Proof. intros incl w j args x h w' same. exact (incl _ _ _ _ (h w' same)). Qed.
Definition nested_block_index : Set := valuation * (nat * (list ZFSet * ZFSet)).
Definition flatten_family (R : vfam) (ix : nested_block_index) : SProp :=
 R (fst ix) (fst (snd ix)) (fst (snd (snd ix))) (snd (snd (snd ix))).
Definition expand_family (P : nested_pred nested_block_index) : vfam :=
 fun w j args x => P (w,(j,(args,x))).
Section Block.
Context (g : genv) (kn : kername) (md : mutual_inductive_body) (good : genv_ok g).
Context (monotone : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S ->
 vfam_le (blockΨ g kn md R) (blockΨ g kn md S)).
Definition invariant_block_operator (P : nested_pred nested_block_index) : nested_pred nested_block_index :=
 flatten_family (blockΨ g kn md (invariant_core (expand_family P))).
Lemma invariant_block_operator_mono : nested_mono invariant_block_operator.
Proof.
 intros P Q incl [w [j [args x]]] h.
 refine (monotone _ _ (invariant_core_invariant _) (invariant_core_invariant _) _ w j args x h).
 apply invariant_core_mono. intros w' j' args' x' hx. exact (incl _ hx).
Qed.
Theorem invariant_block_lfp w j args x :
 block_lfp g kn md w j args x ↔
 nested_lfp invariant_block_operator (w,(j,(args,x))).
Proof.
 split.
 - intros member P closed.
   assert (prefixed : vfam_le (blockΨ g kn md (invariant_core (expand_family P)))
     (invariant_core (expand_family P))).
   { intros v k parameters value h v' same. apply (closed (v',(k,(parameters,value)))).
     exact (blockΨ_inv g kn md good _ (invariant_core_invariant _) v v' same k parameters value h). }
   exact (invariant_core_counit _ w j args x
     (member _ (invariant_core_invariant _) prefixed)).
 - intros member R invariant closed. apply (member (flatten_family R)).
   intros [v [k [parameters value]]] h. apply closed.
   exact (monotone _ _ (invariant_core_invariant _) invariant (invariant_core_counit _)
     v k parameters value h).
Qed.
End Block.
End ModelNestedInvariantFixedPoint.
