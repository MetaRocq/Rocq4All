(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedListGuard
  TemplateDirectListGuardSoundness TemplateThunkSoundness.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ScopedFold ModelGuardedCalls.

Module ScopedFoldTrace (Import Z : IZFU) (D : ScopedFold.FoldBase Z).
Module F := ScopedFold.ScopedFold Z D.
Module M := ModelGuardedCalls.ModelGuardedCalls Z.
Import D D.L F F.Ls NestedListGuard.
Set Default Goal Selector "!".
(** The recursive answer table can be partial during induction.
    Evaluate the finite list directly there. Relate it to the ordinary
    five-argument graph, or to a captured helper, only on total tables. *)
Section Traces.
Context {I J : Set} (render : J -> Ast.term) (nodes : I -> SProp) (B : I -> ZFSet)
  (rep : I -> J -> SProp) (defs : TemplateBasicAst.mfixpoint Ast.term) (major : J).
Local Notation trace := (M.trace render nodes B rep defs major).
Local Notation total := (M.typed_table nodes B).
Local Notation table := (I -> ZFSet).

Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
    i md (u : Instance.t) v (X : ZFSet)
    (checked : list_shapedb Σ.1 i = true)
    (lookup : lookup_env Σ.1 i.(inductive_mind) = Some (InductiveDecl md))
    (finite : check_recursivity_kind (lookup_env Σ.1) i.(inductive_mind) Finite)
    (size : #|u| = #|abstract_instance md.(ind_universes)|)
    (sat : satisfies v (global_ext_constraints Σ)).
Let L := g.(g_ind) i u v [X].
Context (γ : table -> nat -> ZFSet) (d : def sort term)
  (prefix : table -> list ZFSet) (b : ZFSet) (c f : table -> ZFSet)
  (syntax : forall r, fold_body i d (γ r) (prefix r) b (c r))
  (typed : forall r, total r -> valid_call g i u v X (γ r) d (prefix r) (f r)).
Definition invoke r x := apps (f r) (prefix r ++ [x]).

Context (Q : ZFSet -> ZFSet) (nil_ok : b ∈ Q nil_value)
  (minor : ZFSet -> ZFSet -> ZFSet -> table -> ZFSet).

Fixpoint traverse l r :=
  match l with
  | [] => b
  | a::xs => minor a (spine xs) (traverse xs r) r
  end.

Definition branch a xs : SProp :=
  forall y, y ∈ Q xs ->
    trace (Q (cons_value a xs)) (minor a xs y) (fun r => apply_step (c r) a xs y).

Fixpoint branches l : SProp :=
  match l with
  | [] => TrueS
  | a::xs => branch a (spine xs) ∧ branches xs
  end.

Lemma traverse_trace l : branches l ->
    trace (Q (spine l)) (traverse l) (fun r => run b (c r) l).
Proof.
  induction l as [|a l ih]; intro all.
  - exact (M.returns render nodes B rep defs major _ _ nil_ok).
  - destruct all as [head tail].
    exact (M.sequence render nodes B rep defs major _ _ _ _
      (minor a (spine l)) (fun y r => apply_step (c r) a (spine l) y)
      (ih tail) head).
Qed.

Theorem fold_trace l : spine l ∈ L -> branches l ->
    trace (Q (spine l)) (traverse l) (fun r => invoke r (spine l)).
Proof.
  intros inside steps.
  refine (M.trace_eq render nodes B rep defs major _ _ _ _ _
    (traverse_trace l steps) (fun _ => eqS_refl _) _).
  intros r good.
  exact (sym (compute_spine Σ g env i md u v X checked lookup finite size sat
    (γ r) d (prefix r) b (c r) (f r) (syntax r) (typed r good) l inside)).
Qed.

(** The guard passes a descent mark to the head alone. Request the
    corresponding answer once and let the method reuse it. The tail
    result is already available, so it creates no recursive query. *)
Lemma head_branch a xs node child K :
    nodes node -> rep node child ->
    DirectListSoundness.block_call ThunkSoundness.force defs (render child) (render major) ->
    (forall y r, minor a xs y r ≡ K (r node) y) ->
    (forall x y, x ∈ B node -> y ∈ Q xs -> K x y ∈ Q (cons_value a xs)) ->
    (forall r y, total r -> y ∈ Q xs ->
      K (r node) y ≡ apply_step (c r) a xs y) ->
    branch a xs.
Proof.
  intros inside represented edge value closed callback y hy.
  refine (M.trace_eq render nodes B rep defs major _ _ _ _ _ _
    (fun r => sym (value y r)) (fun r good => callback r y good hy)).
  refine (M.sequence render nodes B rep defs major _ _ _ _
    (fun x _ => K x y) (fun x _ => K x y)
    (M.request render nodes B rep defs major node child inside represented edge) _).
  intros x hx. exact (M.returns render nodes B rep defs major _ _ (closed x y hx hy)).
Qed.
End Traces.
End ScopedFoldTrace.
