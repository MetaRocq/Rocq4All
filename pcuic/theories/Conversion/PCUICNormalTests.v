(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst
  PCUICTyping PCUICNormal.

(** Regression examples for the new presentation. The match examples are
    parameterized by typed singleton-case data and deep derivations: they
    test the local decision without postulating a normalization instance or
    assuming the deferred soundness/completeness theorem. *)

Definition example_left := nfProd Relevant (nfRel 0) (nfRel 1).
Definition example_right := nfProd Relevant (nfRel 0) (nfRel 2).

Example comparison_looks_under_products phi :
  normal_form_eqb phi example_left example_right = false.
Proof. reflexivity. Qed.

Example comparison_retains_relevance phi :
  normal_form_eqb phi (nfProd Relevant (nfRel 0) (nfRel 1))
    (nfProd Irrelevant (nfRel 0) (nfRel 1)) = false.
Proof. reflexivity. Qed.

Example proof_markers_retain_propositions phi :
  normal_form_eqb phi (nfProof example_left) (nfProof example_right) = false.
Proof. reflexivity. Qed.

Example universe_equality_uses_constraints phi u v :
  eq_universe phi u v ->
  normal_form_eqb phi (nfUniverse u) (nfUniverse v) = true.
Proof. intro h. now apply normal_universe_eqb_spec. Qed.

Example prop_and_type_are_distinct phi u :
  normal_form_eqb phi (nfSort sProp) (nfSort (sType u)) = false.
Proof. reflexivity. Qed.

Section MatchExamples.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}
  {ci : case_info} {p : predicate term} {brs : list (branch term)}.

(** A proof variable is no longer sufficient to block an irrelevant case. *)
Example case_on_proof_variable_computes
    (d : irrelevant_case_data Σ Γ ci p (tRel 0) brs) n
    (hl : deep_normal Σ (ic_context d) (ic_left d) (tSort d.(ic_sort)) n)
    (hr : deep_normal Σ (ic_context d) (ic_right d) (tSort d.(ic_sort)) n) :
  whred1 Σ Γ (tCase ci p (tRel 0) brs) (ic_reduct d).
Proof. exact (irrelevant_case_equal d hl hr). Qed.

Definition outcome_reduces {c} {d : irrelevant_case_data Σ Γ ci p c brs}
    {nl nr} (o : irrelevant_case_outcome d nl nr) : bool :=
  match o with
  | case_reduces _ _ => true
  | case_stuck _ _ => false
  end.

Example equal_forms_select_reduction c (d : irrelevant_case_data Σ Γ ci p c brs)
    (hl : deep_normal Σ (ic_context d) (ic_left d) (tSort d.(ic_sort)) example_left)
    (hr : deep_normal Σ (ic_context d) (ic_right d) (tSort d.(ic_sort)) example_left) :
  outcome_reduces (decide_irrelevant_case d hl hr) = true.
Proof. reflexivity. Qed.

(** The heads agree, but the codomains differ. No premise asks whether the
    proof scrutinee is itself neutral or reducible. *)
Example different_forms_select_stuck c (d : irrelevant_case_data Σ Γ ci p c brs)
    (hl : deep_normal Σ (ic_context d) (ic_left d) (tSort d.(ic_sort)) example_left)
    (hr : deep_normal Σ (ic_context d) (ic_right d) (tSort d.(ic_sort)) example_right) :
  outcome_reduces (decide_irrelevant_case d hl hr) = false.
Proof. reflexivity. Qed.

Example different_forms_make_case_whnf c (d : irrelevant_case_data Σ Γ ci p c brs)
    (hl : deep_normal Σ (ic_context d) (ic_left d) (tSort d.(ic_sort)) example_left)
    (hr : deep_normal Σ (ic_context d) (ic_right d) (tSort d.(ic_sort)) example_right) :
  whnf Σ Γ (tCase ci p c brs).
Proof. exact (irrelevant_case_different d hl hr eq_refl). Qed.

(** Ordinary neutral matches keep their rule with an explicit relevance
    premise, so this rule cannot be used just from a neutral proof. *)
Example relevant_neutral_case c T :
  typing Σ Γ c T -> is_relevant typing Σ Γ T -> whne Σ Γ c ->
  whnf Σ Γ (tCase ci p c brs).
Proof.
  intros hc hT hn. apply dn_whnf_ne.
  exact (dn_whne_case Σ Γ ci p c brs T hc hT hn).
Qed.
End MatchExamples.

Section ProofErasure.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}.

(** Even a syntactic beta-redex proof is erased without reducing its body.
    Only its proposition must have a deep normal form. *)
Example beta_redex_proof_is_erased na A b a P nP :
  typing Σ Γ (tApp (tLambda na A b) a) P ->
  deep_normal Σ Γ P (tSort sProp) nP ->
  deep_normal Σ Γ (tApp (tLambda na A b) a) P (nfProof nP).
Proof. intros ht hP. exact (dn_normal_irrel Σ Γ _ P nP ht hP). Qed.

Example two_proofs_have_the_same_form t u P nP :
  typing Σ Γ t P -> typing Σ Γ u P ->
  deep_normal Σ Γ P (tSort sProp) nP ->
  (deep_normal Σ Γ t P (nfProof nP) * deep_normal Σ Γ u P (nfProof nP))%type.
Proof.
  intros ht hu hP. split; now apply dn_normal_irrel.
Qed.
End ProofErasure.
