(* Distributed under the terms of the MIT license. *)
(** Related closures.

   The completeness of the deep comparator is proved without a logical
   relation: the finite normalization derivations that [DeepNormalizationIn]
   provides are the well-founded structure. This file defines the syntactic
   relation the closure lemma of [COMPLETENESS_PLAN.md] (section 3) is about.

   Two terms are RELATED CLOSURES when they are instances [g.[σ]] and
   [g'.[σ']] of two open terms whose deep normal forms are equal for the
   comparator, under two substitutions that are pointwise related closures.
   The relation is finite data. It contains equality of normal forms (take
   the identity substitutions), it is symmetric, and it is closed under
   further instantiation by construction; none of this inverts a declarative
   conversion. The two sides live in their own contexts, since going under a
   binder produces [Δ ,, vass na A.[σ]] on one side and
   [Δ' ,, vass na' A'.[σ']] on the other. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalFormEquality.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Closures.
Context {cf : checker_flags} (Σ : global_env_ext).

(** Two open terms, each in its own context, with deep normal forms that the
    comparator identifies: as terms at types whose normal forms it also
    identifies, or as types. *)
Variant nf_related (Ξ Ξ' : context) (g g' : term) : Type :=
| nfr_term A A' n n' nA nA' s s' :
    deep_normal Σ Ξ g n A nA s -> deep_normal Σ Ξ' g' n' A' nA' s' ->
    normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nA nA' = true ->
    nf_related Ξ Ξ' g g'
| nfr_type n n' s s' :
    deep_type Σ Ξ g n s -> deep_type Σ Ξ' g' n' s' ->
    normal_form_eqb Σ n n' = true ->
    nf_related Ξ Ξ' g g'.

(** Related closures, between terms of [Δ] and terms of [Δ']. *)
Inductive clos_rel (Δ Δ' : context) : term -> term -> Type :=
| cr_rel i : clos_rel Δ Δ' (tRel i) (tRel i)
| cr_clos Ξ Ξ' g g' σ σ' :
    #|Ξ| = #|Ξ'| ->
    nf_related Ξ Ξ' g g' ->
    Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' ->
    (forall x, x < #|Ξ| -> clos_rel Δ Δ' (σ x) (σ' x)) ->
    clos_rel Δ Δ' g.[σ] g'.[σ'].

(** Pointwise related substitutions out of contexts of a common length. *)
Definition clos_sub (Δ Δ' : context) (k : nat) (σ σ' : nat -> term) : Type :=
  forall x, x < k -> clos_rel Δ Δ' (σ x) (σ' x).

Lemma nf_related_sym {Ξ Ξ' g g'} : nf_related Ξ Ξ' g g' -> nf_related Ξ' Ξ g' g.
Proof using Type.
  intros [A A' n n' nA nA' s s' h h' e eA|n n' s s' h h' e].
  - eapply nfr_term; [exact h'|exact h| |]; now rw normal_form_eqb_sym.
  - eapply nfr_type; [exact h'|exact h|]; now rw normal_form_eqb_sym.
Qed.

Lemma clos_rel_sym {Δ Δ' t t'} : clos_rel Δ Δ' t t' -> clos_rel Δ' Δ t' t.
Proof using Type.
  induction 1 as [i|Ξ Ξ' g g' σ σ' el hn hσ hσ' hs IH].
  - apply cr_rel.
  - apply (cr_clos Δ' Δ Ξ' Ξ g' g σ' σ (eq_sym el) (nf_related_sym hn) hσ' hσ).
    intros x hx. apply IH. now rw el.
Qed.

(** The identity substitutions are related. *)
Lemma clos_sub_ids Δ Δ' k : clos_sub Δ Δ' k ids ids.
Proof using Type. intros x _. apply cr_rel. Qed.

End Closures.
