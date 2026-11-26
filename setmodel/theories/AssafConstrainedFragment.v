(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Relations Relation_Operators Wf_nat.
From MetaRocq.Common Require Import Universes PropTypeCumulativity.
From MetaRocq.PCUIC.Conversion Require Import PCUICProductLiftForms.
From MetaRocq.SetModel Require Import AssafLiftFragment.

(** The termination/confluence algebra also supports actual symbolic universe
    expressions under constraints. Rewrite indices here retain syntactic
    equality. Logical sort reindexing is checked separately by ProductLiftForms;
    this does not claim confluence of the combined dependent beta/eta calculus. *)
Module AssafConstrainedFragment.
Module A := AssafLiftFragment.
Module N := ProductLiftForms.
Module C := PropTypeCumulativity.PropTypeCumulativity.

Definition syntax_equal (s t : sort) : bool := if Sort.OT.eq_dec s t then true else false.
Lemma syntax_equal_spec s t : syntax_equal s t = true <-> s = t.
Proof. unfold syntax_equal. destruct (Sort.OT.eq_dec s t); intuition discriminate. Qed.

Definition constrained_algebra (phi : UnivConstraintSet.t) : A.algebra :=
  A.Algebra sort syntax_equal syntax_equal_spec Sort.sort_of_product
    (C.leq (leq_universe phi)) (N.below_refl phi) (N.below_trans phi)
    (N.product_domain_monotone phi) (N.product_codomain_monotone phi).

Corollary constrained_fragment_confluent phi (c a b : @A.code (constrained_algebra phi)) :
  A.sorted c -> clos_refl_trans _ A.step c a -> clos_refl_trans _ A.step c b ->
  exists join, clos_refl_trans _ A.step a join /\ clos_refl_trans _ A.step b join.
Proof. apply A.fragment_confluent. Qed.

Corollary constrained_fragment_terminates phi
  (c : @A.code (constrained_algebra phi)) :
  A.sorted c -> exists n, clos_refl_trans _ A.step c n /\ A.normal n.
Proof. apply A.normal_form_exists. Qed.
Corollary constrained_fragment_strongly_normalizing phi :
  well_founded (fun after before : @A.code (constrained_algebra phi) => A.step before after).
Proof.
  apply (well_founded_lt_compat _ (@A.weight (constrained_algebra phi))).
  intros after before reduction. exact (A.step_decreases before after reduction).
Qed.
End AssafConstrainedFragment.
