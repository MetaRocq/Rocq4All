(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia.
From MetaRocq.Common Require Import Universes PropTypeCumulativity.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelTraceInterp.

(** The function/universe part of the trace model, on actual PCUIC terms.
    The extended order is explicit here; the production sort relation is
    unchanged. This is NOT yet the global typing/model soundness theorem. *)
Module ModelTraceProductSound (Import Z : IZFU).
Include ModelTraceInterp.ModelTraceInterp Z.
Import L.
Module C := PropTypeCumulativity.PropTypeCumulativity.

Lemma sort_inclusion phi v (s s' : sort) X :
  satisfies v phi -> C.leq (leq_universe phi) s s' ->
  X ∈ interp_sort v s -> X ∈ interp_sort v s'.
Proof.
  intros valuation_ok below member.
  destruct s as [| |univ], s' as [| |univ'];
    cbn [C.leq] in below; try contradiction; try exact member.
  - apply sub_oneS_in_univ. apply ZFinpower. exact member.
  - cbn [interp_sort] in member |- *.
    exact (univ_le_incl (below v valuation_ok) X member).
Qed.

Lemma product_domain_universe v (sA sB : sort) X :
  Sort.is_propositional sB = false -> X ∈ interp_sort v sA ->
  X ∈ 𝕍 (lvl v (Sort.sort_of_product sA sB)).
Proof.
  intros nonprop member. destruct sB; try discriminate.
  unfold lvl. rewrite to_csort_sort_of_product.
  destruct sA; cbn in *.
  - apply sub_oneS_in_univ. apply ZFinpower. exact member.
  - apply sub_oneS_in_univ. apply ZFinpower. exact member.
  - refine (univ_le_incl _ X member). lia.
Qed.

(** This holds EVEN for an impredicative codomain and a large domain. *)
Lemma product_fiber_universe v (sA sB : sort) X :
  X ∈ interp_sort v sB -> X ∈ 𝕍 (lvl v (Sort.sort_of_product sA sB)).
Proof.
  intro member. destruct sB.
  - apply sub_oneS_in_univ. apply ZFinpower. exact member.
  - apply sub_oneS_in_univ. apply ZFinpower. exact member.
  - unfold lvl. rewrite to_csort_sort_of_product.
    destruct sA; cbn in *; try exact member.
    refine (univ_le_incl _ X member). lia.
Qed.

Lemma product_sorted v (sA sB : sort) A B :
  A ∈ interp_sort v sA -> (∀ a ∈ A, B a ∈ interp_sort v sB) ->
  trace_pi (lvl v (Sort.sort_of_product sA sB)) A B
    ∈ interp_sort v (Sort.sort_of_product sA sB).
Proof.
  intros domain fibers. destruct (Sort.is_propositional sB) eqn:prop.
  - assert (same : trace_pi (lvl v (Sort.sort_of_product sA sB)) A B ≡ propPi A B).
    { apply trace_pi_propositional. intros a ha.
      specialize (fibers a ha). destruct sB; try discriminate;
        apply ZFinpower; exact fibers. }
    refine (transpS (fun P => P ∈ interp_sort v (Sort.sort_of_product sA sB))
      (sym same) _).
    destruct sB; try discriminate; destruct sA; apply propPi_in_prop.
  - assert (universe : interp_sort v (Sort.sort_of_product sA sB) =
        𝕍 (lvl v (Sort.sort_of_product sA sB))).
    { destruct sB; try discriminate. unfold interp_sort, lvl.
      rewrite to_csort_sort_of_product. destruct sA; reflexivity. }
    rewrite universe. apply trace_pi_in_universe.
    + apply product_domain_universe; assumption.
    + intros a ha. apply product_fiber_universe. exact (fibers a ha).
Qed.

Lemma product_codomain_level phi v (sA sB sB' : sort) :
  satisfies v phi -> C.leq (leq_universe phi) sB sB' ->
  lvl v (Sort.sort_of_product sA sB) <= lvl v (Sort.sort_of_product sA sB').
Proof.
  intros valuation_ok below. unfold lvl. rewrite !to_csort_sort_of_product.
  destruct sA, sB, sB'; cbn in below |- *; try contradiction; try lia.
  all: pose proof (below v valuation_ok); lia.
Qed.

Lemma product_domain_level phi v (sA sA' sB : sort) :
  satisfies v phi -> C.leq (leq_universe phi) sA sA' ->
  lvl v (Sort.sort_of_product sA sB) <= lvl v (Sort.sort_of_product sA' sB).
Proof.
  intros valuation_ok below. unfold lvl. rewrite !to_csort_sort_of_product.
  destruct sA, sA', sB; cbn in below |- *; try contradiction; try lia.
  all: pose proof (below v valuation_ok); lia.
Qed.

Lemma codomain_reflection phi g v γ na sA sB sB' A B :
  satisfies v phi -> C.leq (leq_universe phi) sB sB' ->
  (∀ a ∈ interp g v γ A, interp g v (scons a γ) B ∈ interp_sort v sB) ->
  interp g v γ (tProd na sA sB' A (tUp sB sB' B)) ≡
  interp g v γ (tUp (Sort.sort_of_product sA sB) (Sort.sort_of_product sA sB')
    (tProd na sA sB A B)).
Proof.
  intros valuation_ok below fibers. cbn [interp]. symmetry.
  apply trace_pi_level.
  - exact (product_codomain_level phi v sA sB sB' valuation_ok below).
  - intros a ha x hx. exact (ZFuniv_trans _ _ _ hx
      (product_fiber_universe v sA sB _ (fibers a ha))).
Qed.

Lemma domain_reflection phi g v γ na sA sA' sB A B :
  satisfies v phi -> C.leq (leq_universe phi) sA sA' ->
  (∀ a ∈ interp g v γ A, interp g v (scons a γ) B ∈ interp_sort v sB) ->
  interp g v γ (tProd na sA' sB (tUp sA sA' A) B) ≡
  interp g v γ (tUp (Sort.sort_of_product sA sB) (Sort.sort_of_product sA' sB)
    (tProd na sA sB A B)).
Proof.
  intros valuation_ok below fibers. cbn [interp]. symmetry.
  apply trace_pi_level.
  - exact (product_domain_level phi v sA sA' sB valuation_ok below).
  - intros a ha x hx. exact (ZFuniv_trans _ _ _ hx
      (product_fiber_universe v sA sB _ (fibers a ha))).
Qed.

Lemma lambda_sorted g v γ na sA sB A B body :
  (∀ a ∈ interp g v γ A, interp g v (scons a γ) B ∈ interp_sort v sB) ->
  (∀ a ∈ interp g v γ A,
    interp g v (scons a γ) body ∈ interp g v (scons a γ) B) ->
  interp g v γ (tLambda na sA sB A B body) ∈ interp g v γ (tProd na sA sB A B).
Proof.
  intros fibers values. cbn [interp]. apply trace_lam_in_pi; [|exact values].
  intros a ha. apply product_fiber_universe; exact (fibers a ha).
Qed.

Lemma application_sorted g v γ na sA sB A B fn arg :
  interp g v γ fn ∈ interp g v γ (tProd na sA sB A B) ->
  interp g v γ arg ∈ interp g v γ A ->
  interp g v γ (tApp na sA sB A B fn arg) ∈ interp g v γ (B {0 := arg}).
Proof.
  intros function value. cbn [interp] in function |- *.
  refine (transpS (fun T => trace_app (interp g v γ fn) (interp g v γ arg) ∈ T)
    (sym (interp_subst0 g v arg B γ)) _).
  exact (trace_pi_app _ _ _ _ _ function value).
Qed.

(** Regression for the original obstruction: the domain may be larger
    than the target universe. The WHOLE proof-valued product still embeds;
    no inward distribution at that artificially small root is asserted. *)
Lemma lifted_proof_product_sorted phi g v γ na sA A B univ :
  satisfies v phi ->
  interp g v γ A ∈ interp_sort v sA ->
  (∀ a ∈ interp g v γ A, interp g v (scons a γ) B ∈ interp_sort v Sort.sProp) ->
  interp g v γ (tUp (Sort.sort_of_product sA Sort.sProp) (Sort.sType univ)
    (tProd na sA Sort.sProp A B)) ∈ interp_sort v (Sort.sType univ).
Proof.
  intros valuation_ok domain fibers. cbn [interp].
  eapply (sort_inclusion phi v (Sort.sort_of_product sA Sort.sProp) (Sort.sType univ)).
  - exact valuation_ok.
  - destruct sA; exact I.
  - exact (product_sorted v sA Sort.sProp _ _ domain fibers).
Qed.

Lemma lambda_under_prop_lift g v γ na sA A B body univ :
  (∀ a ∈ interp g v γ A, interp g v (scons a γ) B ∈ interp_sort v Sort.sProp) ->
  (∀ a ∈ interp g v γ A,
    interp g v (scons a γ) body ∈ interp g v (scons a γ) B) ->
  interp g v γ (tLambda na sA Sort.sProp A B body) ∈
  interp g v γ (tUp (Sort.sort_of_product sA Sort.sProp) (Sort.sType univ)
    (tProd na sA Sort.sProp A B)).
Proof. intros fibers values. exact (lambda_sorted _ _ _ _ _ _ _ _ _ fibers values). Qed.

Lemma eta_after_codomain_reflection phi g v γ na sA sB sB' A B fn :
  satisfies v phi -> C.leq (leq_universe phi) sB sB' ->
  (∀ a ∈ interp g v γ A, interp g v (scons a γ) B ∈ interp_sort v sB) ->
  interp g v γ fn ∈ interp g v γ
    (tUp (Sort.sort_of_product sA sB) (Sort.sort_of_product sA sB')
      (tProd na sA sB A B)) ->
  interp g v γ (eta_expand na sA sB' A (tUp sB sB' B) fn) ≡ interp g v γ fn.
Proof.
  intros valuation_ok below fibers member.
  pose proof (codomain_reflection phi g v γ na sA sB sB' A B
    valuation_ok below fibers) as codes_equal.
  pose proof (transpS (fun P => interp g v γ fn ∈ P) (sym codes_equal) member)
    as reflected_member.
  exact (interp_eta g v γ na sA sB' A (tUp sB sB' B) fn
    (lvl v (Sort.sort_of_product sA sB')) reflected_member).
Qed.

(** The guarded primitive is sorted at its stated target even for the
    candidate mixed-family order. Unlike the legacy product-law argument,
    the target equation is a premise, not inferred from impredicativity. *)
Lemma product_codomain_below_target phi (sA sB target : sort) :
  C.leq (leq_universe phi) (Sort.sort_of_product sA sB) target ->
  C.leq (leq_universe phi) sB target.
Proof.
  intros below.
  eapply (C.transitive (leq_universe phi)).
  - intros first middle last left right valuation constraints.
    specialize (left valuation constraints). specialize (right valuation constraints). lia.
  - exact (C.extends _ _ _ (leq_sort_product phi sA sB)).
  - exact below.
Qed.

Lemma guarded_inward_product_sound phi g v γ na sA sB target A B :
  satisfies v phi ->
  interp g v γ A ∈ interp_sort v sA ->
  (∀ a ∈ interp g v γ A, interp g v (scons a γ) B ∈ interp_sort v sB) ->
  C.leq (leq_universe phi) (Sort.sort_of_product sA sB) target ->
  eq_sort phi (Sort.sort_of_product sA target) target ->
  (interp g v γ (tUp (Sort.sort_of_product sA sB) target
      (tProd na sA sB A B)) ∈ interp_sort v target ∧
   interp g v γ (tProd na sA target A (tUp sB target B)) ∈ interp_sort v target) ∧
  interp g v γ (tUp (Sort.sort_of_product sA sB) target
      (tProd na sA sB A B)) ≡
    interp g v γ (tProd na sA target A (tUp sB target B)).
Proof.
  intros valuation_ok domain fibers below absorbs.
  pose proof (product_codomain_below_target phi sA sB target below) as codomain_below.
  split.
  - split.
    + exact (sort_inclusion phi v _ target _ valuation_ok below
        (product_sorted v sA sB _ _ domain fibers)).
    + assert (target_below : C.leq (leq_universe phi)
          (Sort.sort_of_product sA target) target).
      { apply C.extends. apply eq_leq_sort. exact absorbs. }
      apply (sort_inclusion phi v (Sort.sort_of_product sA target) target _
        valuation_ok target_below).
      apply product_sorted; [exact domain | ].
      intros a member. exact (sort_inclusion phi v sB target _ valuation_ok
        codomain_below (fibers a member)).
  - exact (sym (codomain_reflection phi g v γ na sA sB target A B
      valuation_ok codomain_below fibers)).
Qed.

End ModelTraceProductSound.
