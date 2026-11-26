(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICSigmaCalculus.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelTraceProductSound ModelTraceAbsSem ModelAbsSyntax.

(** Annotation coherence for the trace soundness port. In particular,
    the legacy graph-domain recovery lemma has NO trace counterpart.
    The results below do not assume or prove full typing soundness. *)
Module ModelTraceAnnotations (Import Z : IZFU).
Include ModelTraceAbsSem.ModelTraceAbsSem Z.
Import L.
Set Default Goal Selector "!".

Lemma empty_trace_domain f : trace_lam ∅ f ≡ ∅.
Proof.
  apply trace_lam_zero. intros a ha. destruct (ZFinempty _ ha).
Qed.

Lemma empty_trace_in_proof_product n :
  trace_lam ∅ (fun _ => ∅) ∈ trace_pi n oneS (fun _ => oneS).
Proof.
  assert (inhab : trace_lam oneS (fun _ => ∅) ∈ trace_pi n oneS (fun _ => oneS)).
  { apply trace_lam_in_pi; intros a ha; [apply oneS_in_univ | exact empty_in_oneS]. }
  refine (transpS (fun F => F ∈ trace_pi n oneS (fun _ => oneS)) _ inhab).
  exact (trans (trace_lam_zero oneS (fun _ => ∅) (fun _ _ => eqS_refl ∅))
    (sym (empty_trace_domain (fun _ => ∅)))).
Qed.

(** The counterexample still has a Type-valued codomain: oneS belongs
    to every universe. The problem is not a missing sort-tag split. *)
Lemma trace_domain_recovery_impossible n :
  (forall A B D f x, trace_lam D f ∈ trace_pi n A B -> x ∈ A -> x ∈ D) -> FalseS.
Proof.
  intro recover. exact (ZFinempty _
    (recover oneS (fun _ => oneS) ∅ (fun _ => ∅) ∅
      (empty_trace_in_proof_product n) empty_in_oneS)).
Qed.

(** Mere semantic membership of the function, argument and substituted
    body does not suffice to replay annotated beta. This refutes a weak
    induction invariant, NOT the typed calculus. All fibers below are
    small Type-valued sets, so propositional tag tests do not repair it. *)
Lemma membership_only_beta_insufficient n :
  trace_lam ∅ (fun _ => oneS) ∈ trace_pi n oneS (fun _ => 𝒫 oneS) ∧
  ∅ ∈ oneS ∧ oneS ∈ 𝒫 oneS ∧
  (trace_app (trace_lam ∅ (fun _ => oneS)) ∅ ≡ oneS -> FalseS).
Proof.
  split.
  - assert (zero : trace_lam oneS (fun _ => ∅) ∈ trace_pi n oneS (fun _ => 𝒫 oneS)).
    { apply trace_lam_in_pi; intros a ha.
      - apply prop_in_univ.
      - apply ZFinpower. apply empty_sub. }
    refine (transpS (fun F => F ∈ trace_pi n oneS (fun _ => 𝒫 oneS)) _ zero).
    exact (trans (trace_lam_zero oneS (fun _ => ∅) (fun _ _ => eqS_refl ∅))
      (sym (empty_trace_domain (fun _ => oneS)))).
  - split; [exact empty_in_oneS | ]. split.
    + apply ZFinpower. intros x hx. exact hx.
    + intro equal.
      assert (empty : trace_app (trace_lam ∅ (fun _ => oneS)) ∅ ≡ ∅).
      { refine (trans (fequal (fun F => trace_app F ∅)
          (empty_trace_domain (fun _ => oneS))) _). apply trace_app_empty. }
      exact (ZFinempty _ (transpS (fun X => ∅ ∈ X)
        (trans (sym equal) empty) empty_in_oneS)).
Qed.

Lemma interp_beta_own_domain g v γ na sA sB A B na' sA' sB' A' B' body arg :
  interp g v γ arg ∈ interp g v γ A' ->
  interp g v γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) arg)
    ≡ interp g v γ (body {0 := arg}).
Proof.
  intro member. cbn [interp].
  refine (trans (trace_beta _ _ _ member) _).
  symmetry. apply interp_subst0.
Qed.

Lemma interp_beta_coherent_domains g v γ na sA sB A B na' sA' sB' A' B' body arg :
  interp g v γ A ≡ interp g v γ A' ->
  interp g v γ arg ∈ interp g v γ A ->
  interp g v γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) arg)
    ≡ interp g v γ (body {0 := arg}).
Proof.
  intros same member. apply interp_beta_own_domain.
  exact (transpS (fun X => interp g v γ arg ∈ X) same member).
Qed.

(** Proof-valued beta does not need domain recovery. Both the trace
    application and the substituted body are the unique member of the
    proof fiber. This also applies to a proof fiber lifted into Type. *)
Lemma interp_beta_proof_fiber g v γ na sA sB A B na' sA' sB' A' B' body arg :
  interp g v γ (tLambda na' sA' sB' A' B' body) ∈
    interp g v γ (tProd na sA sB A B) ->
  interp g v γ arg ∈ interp g v γ A ->
  interp g v (scons (interp g v γ arg) γ) body ∈
    interp g v (scons (interp g v γ arg) γ) B ->
  interp g v (scons (interp g v γ arg) γ) B ⊂ oneS ->
  interp g v γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) arg)
    ≡ interp g v γ (body {0 := arg}).
Proof.
  intros function argument value fiber.
  pose proof (application_sorted g v γ na sA sB A B
    (tLambda na' sA' sB' A' B' body) arg function argument) as result.
  refine (trans _ (sym (interp_subst0 g v arg body γ))).
  apply (oneS_unique _ _ _ fiber).
  - exact (transpS (fun X => _ ∈ X) (interp_subst0 g v arg B γ) result).
  - exact value.
Qed.

(** Erasure here retains lifts and product sort families; this is the
    actual existing annotation erasure, not an unproved broader erasure. *)
Lemma erased_domain_coherence g v γ A A' :
  erase A = erase A' -> interp g v γ A ≡ interp g v γ A'.
Proof.
  intro same. refine (trans (sym (interp_erase g v γ A)) _).
  rewrite same. apply interp_erase.
Qed.

Lemma interp_beta_erased_domains g v γ na sA sB A B na' sA' sB' A' B' body arg :
  erase A = erase A' -> interp g v γ arg ∈ interp g v γ A ->
  interp g v γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) arg)
    ≡ interp g v γ (body {0 := arg}).
Proof.
  intros same member. apply interp_beta_coherent_domains; [ | exact member].
  apply erased_domain_coherence. exact same.
Qed.

End ModelTraceAnnotations.
