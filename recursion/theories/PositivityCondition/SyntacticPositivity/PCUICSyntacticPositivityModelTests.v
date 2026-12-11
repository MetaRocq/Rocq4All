(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.Recursion.Specification Require Import RecursionHelpers.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivity PCUICSyntacticPositivityModelLemmas
  PCUICSyntacticPositivitySemantics.
From MetaRocq.SetModel Require Import SetTheory SupportedDec.

(** Small syntax regressions, not certificates of declaration typing.
    The semantic contracts are checked separately by the model instance. *)
Module RecursiveFields.
Definition kn : kername := (MPfile ["SyntacticModelTests"], "tree").
Definition na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition own i args := tInd (mkInd kn i) [] args.
Definition domain := tSort Sort.type0.
Definition function_field := tProd na Sort.type1 Sort.type0 domain (own 0 [tRel 0]).
Definition let_field := tLetIn na Sort.type1 domain domain (own 0 []) domain.

Check eq_refl : positive_argument kn 1 (own 0 []) = true.
Check eq_refl : positive_argument kn 1 (own 0 [tRel 0]) = true.
Check eq_refl : positive_argument kn 2 (own 1 []) = true.
Check eq_refl : positive_argument kn 1 function_field = true.
Check eq_refl : positive_argument kn 1 let_field = true.
Check eq_refl : positive_argument kn 1 (tProd na Sort.type0 Sort.type0 (own 0 []) (own 0 [])) = false.

(** Acceptance does not check universe instances. The model additionally
    requires recursive heads to use the declaration's abstract instance. *)
Definition other_instance : Instance.t := [Universe.make (LevelExpr.make (Level.lvar 0))].
Definition other_head := tInd (mkInd kn 0) other_instance [].
Check eq_refl : positive_argument kn 1 other_head = true.

Lemma other_head_not_abstract : ~ recursive_head_instance kn [] other_head.
Proof.
  cbn [recursive_head_instance other_head]. intros same.
  specialize (same ltac:(apply eqb_refl)). discriminate.
Qed.
Check eq_refl : recursive_head_instanceb kn [] (own 0 []) = true.
Check eq_refl : recursive_head_instanceb kn [] function_field = true.
Check eq_refl : recursive_head_instanceb kn [] let_field = true.
Check eq_refl : recursive_head_instanceb kn [] other_head = false.
End RecursiveFields.

(** These examples exercise the bridge from Boolean acceptance to the semantic
    field witnesses. They make no claim that the dummy declarations are typed. *)
Module FieldCertificates.
Import RecursiveFields SyntacticModelCertificates.
Definition component : one_inductive_body :=
  {| ind_name := "tree"; ind_indices := []; ind_sort := Sort.type0;
     ind_type := domain; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.
Definition block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [component]; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition recursive_function := tProd na Sort.type1 Sort.type0 domain (own 0 []).

Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Example recursive_field_certificate : positive_field_certificate kn block [] (own 0 []).
Proof.
  eapply (@syntactic_positive_argument_certificate cf gc Σ kn block [] (own 0 [])).
  - reflexivity.
  - intros ind count found same. cbn in found. injection found as <- <-.
    exists component. split; reflexivity.
  - cbn. intros _. reflexivity.
  - reflexivity.
Qed.

Example function_field_certificate : positive_field_certificate kn block [] recursive_function.
Proof.
  eapply (@syntactic_positive_argument_certificate cf gc Σ kn block [] recursive_function).
  - reflexivity.
  - intros ind count found same. cbn in found. injection found as <- <-.
    exists component. split; reflexivity.
  - cbn. intros _. reflexivity.
  - reflexivity.
Qed.

Example let_field_certificate : positive_field_certificate kn block [] let_field.
Proof.
  eapply (@syntactic_positive_argument_certificate cf gc Σ kn block [] let_field).
  - reflexivity.
  - intros ind count found same. cbn in found. injection found as <- <-.
    exists component. split; reflexivity.
  - cbn. intros _. reflexivity.
  - reflexivity.
Qed.
End Certificates.
End FieldCertificates.

(** Test the semantic hypothesis supplied for a recursive field under a let.
    The indexed example also checks that the let value enters the environment. *)
Module LetSpineHypotheses (Import Z : IZFU).
Module M := ModelRecursionDefinitions Z.
Import M M.L RecursiveFields.

Definition spine_ctor (field : term) : constructor_body :=
  {| cstr_name := "branch";
     cstr_args := [vass na Sort.type0 field];
     cstr_indices := [];
     cstr_type := tProd na Sort.type0 Sort.type0 field (own 0 []);
     cstr_arity := 1 |}.

Definition indexed_let_field :=
  tLetIn na Sort.type1 domain domain (own 0 [tRel 0]) domain.

Example product_only_lifting_skips_the_let g u v w P E :
  rec_ih g kn u v w P (spine_ctor indexed_let_field) E.
Proof.
  intros [|q] field prefix ind instance args sort selected assumption shape same e tuple membership.
  2: now destruct q.
  inversion selected; subst field. discriminate shape.
Qed.

Example let_lifting_supplies_the_hypothesis g u v w P E :
  let indices := [interp g w (fun i => E (S i)) domain] in
  rec_ih_spine g kn u v w P (spine_ctor indexed_let_field) E ->
  E 0 ∈ g.(g_ind) (mkInd kn 0) u v indices ->
  P 0 indices (E 0).
Proof.
  cbn zeta. intros lifted member.
  exact (lifted 0 _ (mkInd kn 0) [] [tRel 0] eq_refl eq_refl eq_refl eq_refl
    ∅ empty_in_oneS member).
Qed.

Definition product_let_field :=
  tProd na Sort.type1 Sort.type0 domain indexed_let_field.

Example product_then_let_lifting_supplies_the_hypothesis g u v w P E e :
  let indices := [interp g w (scons (pfst e) (fun i => E (S i))) domain] in
  rec_ih_spine g kn u v w P (spine_ctor product_let_field) E ->
  e ∈ dsetp_spine g w product_let_field (fun i => E (S i)) ->
  app (E 0) (pfst e) ∈ g.(g_ind) (mkInd kn 0) u v indices ->
  P 0 indices (app (E 0) (pfst e)).
Proof.
  cbn zeta. intros lifted tuple member.
  exact (lifted 0 _ (mkInd kn 0) [] [tRel 0] eq_refl eq_refl eq_refl eq_refl
    e tuple member).
Qed.
End LetSpineHypotheses.
