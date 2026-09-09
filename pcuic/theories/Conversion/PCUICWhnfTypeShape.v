(* Distributed under the terms of the MIT license. *)
(** * The four shapes of a weak head normal TYPE

    [WhnfTypeShapeStatement] of Conversion/PCUICAlgoConvComplete.v: a weak head
    normal form that is typed at a sort is a sort, a product, an applied
    inductive, or a neutral.  It is one of the two inputs to
    [neutral_at_any_type], through which six cases of (O8) pass, and it says
    nothing about conversion: it is inversion of typing at a sort.

    [whnf] has eight rules.  Four of them give the four shapes the conclusion
    offers, so the whole content is that the other four are not types:

    - [whnf_tLambda], a lambda,
    - [whnf_tConstruct], a constructor spine,
    - [whnf_tCoFix], a cofixpoint spine,
    - [whnf_tPrim], a primitive.

    The constructor spine is already done: [no_ctor_spine_type_at_sort] of
    Conversion/PCUICTypeShape.v is exactly it, and that file reduces it to two
    statements about inductive arities.  The PRIMITIVE is proved outright
    below, and for a reason particular to this branch: [type_Prim] is
    commented out in PCUICTyping.v, so a primitive has no typing rule at all
    and therefore no type at all.  The remaining two are parked here, each
    stated at the term whose typing is to be refuted, so that the subject is
    quantified in the PREMISE and not in the conclusion alone; that is the
    shape of hypothesis this development has been burned by four times, and it
    is why these are written this way.

    All three are true for the same reason and none of them is about
    conversion.  A lambda's type is a product up to a conversion chain, a
    cofixpoint's is the declared [dtype] up to one, a primitive's is the
    primitive's own type up to one; in each case reaching a sort means a chain
    from a non-sort to a sort, which is the vocabulary of sections 7 and 8 of
    Conversion/PCUICSortRelevance.v and of the [ind_arity_upto] argument of
    Conversion/PCUICTypeShape.v.  Reconstructing them is the same work as
    [no_ctor_spine_type_at_sort_from], once per head. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICSN PCUICNormal
     PCUICAlgoConv PCUICTypeShape.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Shape.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A lambda is not a type. *)
Definition no_lambda_at_sort : Type :=
  forall Γ na A t S, Σ ;;; Γ |- tLambda na A t : tSort S -> False.

(** A cofixpoint spine is not a type. *)
Definition no_cofix_spine_at_sort : Type :=
  forall Γ mfix idx args S,
    Σ ;;; Γ |- mkApps (tCoFix mfix idx) args : tSort S -> False.

(** A primitive is not a type. *)
Definition no_prim_at_sort : Type :=
  forall Γ p S, Σ ;;; Γ |- tPrim p : tSort S -> False.

(** The statement, restated here so that this file does not depend on
    Conversion/PCUICAlgoConvComplete.v.  It is the same one, word for word. *)
Definition WhnfTypeShapeStatement : Type :=
  forall Γ A s,
    whnf Σ Γ A -> Σ ;;; Γ |- A : tSort s ->
    ((∑ s0, A = tSort s0) + (∑ na A0 B0, A = tProd na A0 B0))
    + ((∑ i univ args, A = mkApps (tInd i univ) args) + whne Σ Γ A).

(** [no_prim_at_sort] is PROVED, and for a reason worth stating: [type_Prim]
    is commented out on this branch (see PCUICTyping.v, where the comment
    explains that [cumulSpec0] has no congruence for primitives, so
    [type_Prim] would be the one typing rule with no matching conversion
    rule).  So a primitive has NO typing rule at all, and the only derivation
    that could give it a type is [type_Cumul], which needs one already.  The
    induction therefore closes on every rule.  This is stronger than the
    statement above: a primitive has no type whatsoever. *)
Lemma no_prim_typed {Γ p T} : Σ ;;; Γ |- tPrim p : T -> False.
Proof using wfΣ.
  intro h. remember (tPrim p) as t0 eqn:eprim. revert p eprim.
  induction h; intros p0 eprim; try discriminate eprim.
  exact (IHh1 wfΣ p0 eprim).
Qed.

Lemma no_prim_at_sort_proved : no_prim_at_sort.
Proof using wfΣ. intros Γ p S h. exact (no_prim_typed h). Qed.

Theorem whnf_type_shape
  (hCtor : @no_ctor_spine_type_at_sort cf Σ)
  (hLam : no_lambda_at_sort)
  (hCoFix : no_cofix_spine_at_sort) :
  WhnfTypeShapeStatement.
Proof using wfΣ.
  intros Γ A s w hA.
  destruct w as [t wne|s0|na A0 B0|na A0 t|i univ args|i k u args|mfix idx args|p].
  - right. right. exact wne.
  - left. left. exists s0. reflexivity.
  - left. right. exists na, A0, B0. reflexivity.
  - exfalso. exact (hLam _ _ _ _ _ hA).
  - right. left. exists i, univ, args. reflexivity.
  - exfalso. exact (no_constructor_at_sort_from hCtor _ i k u args _ hA).
  - exfalso. exact (hCoFix _ _ _ _ _ hA).
  - exfalso. exact (no_prim_at_sort_proved _ _ _ hA).
Qed.

End Shape.
