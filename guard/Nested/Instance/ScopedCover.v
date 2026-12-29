(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Wellfounded.Inverse_Image.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape
  TemplateDirectListGuardSoundness TemplateThunkSoundness.
From MetaRocq.SetModel Require Import SetTheory SetLogic ScopedFold ScopedFoldTrace
  ScopedDescent NestedFixedPoint.

Module ScopedCover (Import Z : IZFU) (D : ScopedFold.FoldBase Z).
Module I := ScopedFoldTrace.ScopedFoldTrace Z D.
Import D D.L.
Set Default Goal Selector "!".

Section Tables.
Context (nodes : fnode -> SProp) (answers : fnode -> ZFSet).
(** Any trace of a certified block yields coverage by induction on the
    certificate's own well-founded relation. This uses the exposed
    source retained by the guard, without a second scan. *)
Section Coverage.
Context {J : Set} (render : J -> Ast.term) (rep : fnode -> J -> SProp)
    (defs : TemplateBasicAst.mfixpoint Ast.term)
    (H actual : fnode -> (fnode -> ZFSet) -> ZFSet)
    (represented : forall t, nodes t -> exS J (rep t))
    (simulate : forall t j, nodes t -> rep t j ->
      I.M.trace render nodes answers rep defs j (answers t) (H t) (actual t)).

Theorem certified_cover depth ds (cert : ScopedDescent.certificate depth ds defs) :
  nested_le nodes (nested_lfp (I.F.F.determined nodes answers H)).
Proof.
  intros t dt. destruct (represented t dt) as [major hmajor].
  pose (X0 := nested_lfp (I.F.F.determined nodes answers H)).
  assert (by_major : forall j,
    Acc (fun a b => DirectListSoundness.block_call ThunkSoundness.force defs (render a) (render b)) j ->
    forall u, nodes u -> rep u j -> X0 u).
  { intros j acc. induction acc as [j _ ih]. intros u du hu.
    apply (nested_lfp_closed _ (I.F.F.determined_mono nodes answers H)).
    split; [exact du|]. intros r s local.
    refine (I.M.trace_local render nodes answers rep defs j _ _ _
      (simulate _ _ du hu) r s _).
    intros c w dc hw edge. exact (local _ (ih w edge c dc hw)). }
  refine (by_major major _ t dt hmajor).
  exact (wf_inverse_image _ _ _ render (ScopedDescent.terminates _ _ _ cert) major).
Qed.
End Coverage.
End Tables.
(** The erased source supplies the induction order. All function types,
    uncurried nodes and body evaluations belong to the annotated block
    at the current valuation, including after scoped transports. *)
Section Solution.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (g : genv) Γ mf (hp : @fix_prems cf gc Σ g Γ mf)
  (hdepth : forall d, PCUICGuardDepth.def_depth d <= guard_depth Σ d)
  depth ds defs (cert : ScopedDescent.certificate depth ds defs)
  (ar : nat -> nat) (inner : nat -> term)
  (rel : forall k, k < #|mf| -> FixShape.relprods (ar k) (fdty mf k))
  (strip : forall k, k < #|mf| ->
    FixShape.strip_lambdas (ar k) (fdbody mf k) = Some (inner k)).
Context (v : valuation) (γ : nat -> ZFSet) (hv : satisfies v (global_ext_constraints Σ))
  (hγ : sat_ctx g v γ Γ).
Let nodes := fnodes g v γ mf ar.
Let answers := fconcl g v γ mf ar.
Let actual := fstep g v γ mf ar inner.

Theorem traced_solution {J : Set} (render : J -> Ast.term) (rep : fnode -> J -> SProp)
    (H : fnode -> (fnode -> ZFSet) -> ZFSet)
    (represented : forall t, nodes t -> exS J (rep t))
    (simulate : forall t j, nodes t -> rep t j ->
      I.M.trace render nodes answers rep defs j (answers t) (H t) (actual t)) :
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf))).
Proof.
  refine (I.F.F.fix_sol_nested g v γ mf ar _ inner H rel strip _ _ _ _).
  - exact (ordinary_fix_bodies Σ g (fun Δ b U => @typing cf gc Σ Δ b U)
      Γ mf hp.2.2.2.1 v γ hv hγ).
  - exact (ordinary_fix_headok Σ g (fun Δ b U => @typing cf gc Σ Δ b U)
      Γ mf hp.2.2.1 v γ hv hγ).
  - exact (typed_fix_dom_ok Σ g Γ mf hdepth hp.2.2.2.2.2.2 v γ hv hγ).
  - exact (certified_cover nodes answers render rep defs H actual represented simulate depth ds cert).
  - exact (I.M.guarded_agreement render nodes answers rep defs H actual represented simulate).
Qed.
End Solution.

End ScopedCover.
