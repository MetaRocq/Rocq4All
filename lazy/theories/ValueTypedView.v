(* Distributed under the terms of the MIT license. *)
(** * ValueTypedView.v — rb-pinned inversions of [vty] (W3c-4, HOLDS-PLAN §5)

    [ValueViewHolds] inverts the held value's derivation [h] (rb-pin: the held term is [rb h]).
    The views here strip the [vty_cumul] casts keeping [rb] ([vty_nc]) and state the code
    facts the view needs at the readback's components. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Import GIdx IL ILDecode ILMachine ILLazyMachine ILLazyDecode ILLazyInv.
From MetaRocq.Lazy Require Import LazyGuard ValueTypedSubst ValueTyped ValueTypedReadback.
From MetaRocq.Lazy Require LazyFront LazyReflect OriginSyntactic.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section V.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.
Context {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables} {Ld : nat -> LazyFront.leaf -> Prop}.

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation vatom := (vatom Σ decls tbd Ld).
Local Abbreviation vspine := (vspine Σ decls tbd Ld).
Local Abbreviation vargs := (vargs Σ decls tbd Ld).
Local Abbreviation tsd := (tsd decls tbd).
Local Abbreviation code_at := (code_at decls tbd Ld).

(** A derivation not ending in a cast. *)
Definition ncum {Γ v t A} (h : vty Γ v t A) : Prop :=
  match h with vty_cumul _ _ _ _ _ _ _ _ => False | _ => True end.

(** The casts stripped, the readback kept. *)
Fixpoint vty_nc {Γ v t A} (h : vty Γ v t A) {struct h} :
  ∑ t' A' (h' : vty Γ v t' A'), (rb h' = rb h) × (rbapp h' = rbapp h) × (rbfun h' = rbfun h) × ncum h' :=
  match h as h1 in ValueTyped.vty _ _ _ _ _ v0 _ _
    return ∑ t' A' (h' : vty Γ v0 t' A'), (rb h' = rb h1) × (rbapp h' = rbapp h1) × (rbfun h' = rbfun h1) × ncum h' with
  | vty_cumul _ _ _ _ _ h0 _ _ => vty_nc h0
  | h0 => (_; _; h0; (eq_refl, (eq_refl, (eq_refl, I))))
  end.

(** [code_inst] under [k] binders. *)
Lemma code_inst_at {Γ d k c t0 s} : code_at Γ (k + d) c t0 -> #|s| = d ->
  dsubst (map (tsd Γ 0) s) k c = tsd Γ k (subst s k t0).
Proof. intros [e _] <-. unfold dsubst. rewrite e, tsd_subst. reflexivity. Qed.

End V.
