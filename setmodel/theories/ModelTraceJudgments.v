(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes PropTypeCumulativity.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSigmaCalculus PCUICCtxInst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelTraceAnnotations ModelTraceProductSound.

(** Semantic rule layer on actual PCUIC syntax, with the candidate order.
    These lemmas are NOT the fundamental theorem for PCUIC typing. The
    own-domain beta entry point uses explicit domain coherence. The later
    ModelTracePrincipal invariant proves general annotated beta without
    that premise; membership of a single trace value remains insufficient. *)
Module ModelTraceJudgments (Import Z : IZFU).
Include ModelTraceAnnotations.ModelTraceAnnotations Z.
Import L.
Set Default Goal Selector "!".

Fixpoint sat_ctx (g : genv) (v : valuation) (γ : nat -> ZFSet) (Γ : context) : SProp :=
  match Γ with
  | [] => TrueS
  | d :: Γ => sat_ctx g v (fun n => γ (S n)) Γ ∧
      γ 0 ∈ interp g v (fun n => γ (S n)) d.(decl_type) ∧
      match d.(decl_body) with
      | Some b => γ 0 ≡ interp g v (fun n => γ (S n)) b
      | None => TrueS
      end
  end.

Lemma sat_ctx_nth g v Γ : forall γ n d,
  sat_ctx g v γ Γ -> nth_error Γ n = Some d ->
  γ n ∈ interp g v (fun k => γ (S n + k)) d.(decl_type) ∧
  match d.(decl_body) with
  | Some b => γ n ≡ interp g v (fun k => γ (S n + k)) b
  | None => TrueS
  end.
Proof.
  induction Γ as [|d' Γ IH]; intros γ n d hγ hn; [now destruct n|].
  destruct n as [|n]; cbn in hn.
  - injection hn as ->. destruct hγ as [_ [h1 h2]]. split; assumption.
  - destruct hγ as [hγ _]. exact (IH _ n d hγ hn).
Qed.

Section RulesInEnvironment.
Context (Σ : global_env_ext) (g : genv).
Definition holds Γ t T : SProp := forall v γ,
  satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  interp g v γ t ∈ interp g v γ T.
Definition equal Γ t u : SProp := forall v γ,
  satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  interp g v γ t ≡ interp g v γ u.

Lemma equal_symmetric Γ t u : equal Γ t u -> equal Γ u t.
Proof. intros same v γ hv hγ. symmetry. exact (same v γ hv hγ). Qed.

Lemma equal_product_codomain Γ na sA sB sB' A B :
  C.leq (leq_universe (global_ext_constraints Σ)) sB sB' ->
  holds (Γ ,, vass na sA A) B (tSort sB) ->
  equal Γ (tProd na sA sB' A (tUp sB sB' B))
    (tUp (Sort.sort_of_product sA sB) (Sort.sort_of_product sA sB')
      (tProd na sA sB A B)).
Proof.
  intros below fibers v γ hv hγ.
  apply (codomain_reflection (global_ext_constraints Σ) g v γ na sA sB sB' A B hv below).
  intros a ha. apply (fibers v (scons a γ) hv). cbn.
  split; [exact hγ | ]. split; [exact ha | exact ttS].
Qed.

Lemma equal_product_domain Γ na sA sA' sB A B :
  C.leq (leq_universe (global_ext_constraints Σ)) sA sA' ->
  holds (Γ ,, vass na sA A) B (tSort sB) ->
  equal Γ (tProd na sA' sB (tUp sA sA' A) B)
    (tUp (Sort.sort_of_product sA sB) (Sort.sort_of_product sA' sB)
      (tProd na sA sB A B)).
Proof.
  intros below fibers v γ hv hγ.
  apply (domain_reflection (global_ext_constraints Σ) g v γ na sA sA' sB A B hv below).
  intros a ha. apply (fibers v (scons a γ) hv). cbn.
  split; [exact hγ | ]. split; [exact ha | exact ttS].
Qed.

Lemma holds_rel Γ n d : nth_error Γ n = Some d ->
  holds Γ (tRel n) (lift0 (S n) d.(decl_type)).
Proof.
  intros lookup v γ hv hγ. destruct (sat_ctx_nth g v Γ γ n d hγ lookup) as [member _].
  cbn. exact (transpS (fun X => γ n ∈ X) (sym (interp_lift0 _ _ _ _ _)) member).
Qed.

Lemma holds_sort Γ s : holds Γ (tSort s) (tSort (Sort.super s)).
Proof.
  intros v γ hv hγ. cbn [interp]. unfold interp_sort. rewrite to_csort_super.
  destruct (Sort.to_csort v s); [apply prop_in_univ | apply prop_in_univ | ].
  apply ZFuniv_hierarchy.
Qed.

Lemma holds_product Γ na sA sB A B :
  holds Γ A (tSort sA) -> holds (Γ ,, vass na sA A) B (tSort sB) ->
  holds Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)).
Proof.
  intros domain fibers v γ hv hγ. cbn [interp]. apply product_sorted.
  - exact (domain v γ hv hγ).
  - intros a ha. apply (fibers v (scons a γ) hv). cbn.
    split; [exact hγ | ]. split; [exact ha | exact ttS].
Qed.

Lemma holds_lambda Γ na sA sB A B body :
  holds (Γ ,, vass na sA A) B (tSort sB) ->
  holds (Γ ,, vass na sA A) body B ->
  holds Γ (tLambda na sA sB A B body) (tProd na sA sB A B).
Proof.
  intros fibers values v γ hv hγ. apply lambda_sorted.
  - intros a ha. apply (fibers v (scons a γ) hv). cbn.
    split; [exact hγ | ]. split; [exact ha | exact ttS].
  - intros a ha. apply (values v (scons a γ) hv). cbn.
    split; [exact hγ | ]. split; [exact ha | exact ttS].
Qed.

Lemma holds_application Γ na sA sB A B fn arg :
  holds Γ fn (tProd na sA sB A B) -> holds Γ arg A ->
  holds Γ (tApp na sA sB A B fn arg) (B {0 := arg}).
Proof.
  intros function argument v γ hv hγ. apply application_sorted.
  - exact (function v γ hv hγ).
  - exact (argument v γ hv hγ).
Qed.

Lemma holds_let Γ na sB b B body T :
  holds Γ b B -> holds (Γ ,, vdef na sB b B) body T ->
  holds Γ (tLetIn na sB b B body T) (T {0 := b}).
Proof.
  intros value body_ok v γ hv hγ. cbn [interp].
  refine (transpS (fun X => _ ∈ X) (sym (interp_subst0 _ _ _ _ _)) _).
  apply (body_ok v (scons (interp g v γ b) γ) hv). cbn.
  split; [exact hγ | ]. split; [exact (value v γ hv hγ) | reflexivity].
Qed.

Lemma holds_lift Γ A s s' :
  C.leq (leq_universe (global_ext_constraints Σ)) s s' ->
  holds Γ A (tSort s) -> holds Γ (tUp s s' A) (tSort s').
Proof.
  intros below sorted v γ hv hγ. cbn [interp].
  exact (sort_inclusion _ v s s' _ hv below (sorted v γ hv hγ)).
Qed.

Lemma holds_raise Γ t A s s' : holds Γ t A -> holds Γ t (tUp s s' A).
Proof. exact (fun h => h). Qed.
Lemma holds_lower Γ t A s s' : holds Γ t (tUp s s' A) -> holds Γ t A.
Proof. exact (fun h => h). Qed.

Lemma holds_conversion Γ t A B : holds Γ t A -> equal Γ A B -> holds Γ t B.
Proof.
  intros value codes v γ hv hγ.
  exact (transpS (fun X => interp g v γ t ∈ X) (codes v γ hv hγ) (value v γ hv hγ)).
Qed.

Lemma equal_beta Γ na sA sB A B na' sA' sB' A' B' body arg :
  holds Γ arg A -> equal Γ A A' ->
  equal Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) arg)
    (body {0 := arg}).
Proof.
  intros argument domains v γ hv hγ. apply interp_beta_coherent_domains.
  - exact (domains v γ hv hγ).
  - exact (argument v γ hv hγ).
Qed.

Lemma equal_beta_lifted_domain Γ na sA sB A B na' sA' sB' B' body arg lo hi :
  holds Γ arg A ->
  equal Γ (tApp na sA sB A B (tLambda na' sA' sB' (tUp lo hi A) B' body) arg)
    (body {0 := arg}).
Proof.
  intro argument. apply equal_beta; [exact argument | ].
  intros v γ hv hγ. reflexivity.
Qed.

(** Beta after Assaf reflection changes the syntax of the function's
    own domain. Its coherence is proved from computed roots and sorted
    fibers, including the candidate Prop-to-Type case. *)
Lemma equal_beta_reflected_domain Γ na sA sB B na' sA' sB' B' body arg
    name sD sP sP' D P :
  C.leq (leq_universe (global_ext_constraints Σ)) sP sP' ->
  holds (Γ ,, vass name sD D) P (tSort sP) ->
  holds Γ arg (tUp (Sort.sort_of_product sD sP) (Sort.sort_of_product sD sP')
    (tProd name sD sP D P)) ->
  equal Γ
    (tApp na sA sB
      (tUp (Sort.sort_of_product sD sP) (Sort.sort_of_product sD sP')
        (tProd name sD sP D P)) B
      (tLambda na' sA' sB' (tProd name sD sP' D (tUp sP sP' P)) B' body) arg)
    (body {0 := arg}).
Proof.
  intros below fibers argument. apply equal_beta; [exact argument | ].
  apply equal_symmetric. exact (equal_product_codomain Γ name sD sP sP' D P below fibers).
Qed.

(** All semantic premises come from the actual annotated beta rule.
    In the propositional case no additional domain-coherence hypothesis
    is necessary, even though lambda and application annotations differ. *)
Lemma equal_beta_propositional Γ na sA A B na' sA' sB' A' B' body arg :
  holds Γ (tLambda na' sA' sB' A' B' body) (tProd na sA Sort.sProp A B) ->
  holds Γ arg A ->
  holds (Γ ,, vass na sA A) B (tSort Sort.sProp) ->
  holds (Γ ,, vass na sA A) body B ->
  equal Γ (tApp na sA Sort.sProp A B (tLambda na' sA' sB' A' B' body) arg)
    (body {0 := arg}).
Proof.
  intros function argument sorted value v γ hv hγ.
  assert (extended : sat_ctx g v (scons (interp g v γ arg) γ) (Γ ,, vass na sA A)).
  { cbn. split; [exact hγ | ]. split; [exact (argument v γ hv hγ) | exact ttS]. }
  apply interp_beta_proof_fiber.
  - exact (function v γ hv hγ).
  - exact (argument v γ hv hγ).
  - exact (value v _ hv extended).
  - apply ZFinpower. exact (sorted v _ hv extended).
Qed.

Lemma equal_eta Γ na sA sB A B fn :
  holds Γ fn (tProd na sA sB A B) -> equal Γ (eta_expand na sA sB A B fn) fn.
Proof.
  intros function v γ hv hγ.
  exact (interp_eta g v γ na sA sB A B fn (lvl v (Sort.sort_of_product sA sB))
    (function v γ hv hγ)).
Qed.

Lemma equal_zeta Γ na sB b B body T :
  equal Γ (tLetIn na sB b B body T) (body {0 := b}).
Proof. intros v γ hv hγ. cbn [interp]. symmetry. apply interp_subst0. Qed.

Lemma ctx_inst_sem Γ args T :
  ctx_inst (fun Δ t A => Box (holds Δ t A)) Γ args T ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    tsat g v T γ (map (interp g v γ) args).
Proof.
  intros arguments v γ hv hγ.
  apply (ctx_inst_tsat g v (fun E => sat_ctx g v E Γ) Γ args T); [ | exact hγ].
  eapply ctx_inst_impl; [exact arguments | ].
  intros t A [value]. constructor. intros E hE. exact (value v E hv hE).
Qed.

End RulesInEnvironment.
End ModelTraceJudgments.
