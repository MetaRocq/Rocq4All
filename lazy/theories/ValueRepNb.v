(* Distributed under the terms of the MIT license. *)
(** * ValueRepNb.v — the non-block reflection of canonical codes (W2 plan §3, F1b)

    [canon_ired_cnb] is [ValueRep.canon_ired_a] for [ILRed.ired_nb]: IL steps
    without the fixpoint-component congruences from a canonical code reflect
    ([LazyReflectNb.ired_trans_nb]) into a [red1t_cnb] chain, whose origin is
    a [Red1aNb.reds_nb] chain of the typed source ([reds_origin_cnb]).  No
    hypothesis beyond [ValueRep]'s (after C0 cofixpoints are [Lbad] leaves,
    excluded by the front end).  Not yet consumed: W3 switches the
    consumers of [canon_ired_a] (to [canon_ired_cnb]) and of
    [ValueOrigin.canon_ired] (to [canon_ired_cnb_cumul]); then
    [LazyEngineTyped.reds_origin], [ValueRep.reds_origin_a] and
    [Normalization.red1t_origin] lose their last consumers (W3a-1 probe,
    [lazy/gates/WP-urp-w3a1.md]). *)

From Stdlib Require Import List Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed.
From MetaRocq.Lazy Require LazyFront LazyReflect LazyFrontOk.
From MetaRocq.Lazy Require Import ValueOrigin Red1aNb LazyReflectNb NormalizationNb.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section CoreCnb.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

Local Abbreviation lvl := (LazyFront.front_level decls).

Variables (Γ : context) (tb : LazyFront.tables) (rd : ILRed.readings) (glob : GIdx.gidx -> IL.il) (F : ILRed.flags)
  (body : GIdx.gidx -> option Ast.term) (L : LazyFront.leaf -> Prop).
Hypothesis FO : LazyFrontOk.front_ok decls (trans_local Γ) lvl tb rd glob F body L.

Local Abbreviation canon := (canon (decls := decls) tb).

Lemma canon_ired_cnb {s A U} : typing Σ Γ s A -> Forall L (LazyFront.leaves_at lvl decls 0 (trans s)) ->
  ILRed.ired_nb rd glob F (canon (trans s)) U ->
  ∥ ∑ w, (U = canon (trans w)) × reds_nb Σ Γ s w × typing Σ Γ w A ×
      (Forall L (LazyFront.leaves_at lvl decls 0 (trans w))) ∥.
Proof.
  intros hs HL HR. pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  unfold ValueOrigin.canon in HR. rewrite <- (LazyReflect.strip_tr lvl decls tb LazyFront.strict_policy) in HR.
  destruct (ired_trans_nb decls (trans_local Γ) lvl _ _ _ _ _ FH LazyFront.strict_policy (trans s) U
    (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' wfΣ translated hs)) HL HR) as (t' & Hred & -> & _ & HL').
  destruct (reds_origin_cnb wfΣ hInj translated hs Hred) as [[w [ew [rw hw]]]]. subst t'.
  constructor. exists w. rewrite LazyReflect.strip_tr. split; [reflexivity|]. split; [exact rw|]. split; [exact hw|exact HL'].
Qed.

(** [ValueOrigin.canon_ired]'s form (conversion instead of the chain), for
    its consumers' switch (W3b-2/W3c-2); no guard hypothesis on the steps. *)
Corollary canon_ired_cnb_cumul {s A U} : typing Σ Γ s A -> Forall L (LazyFront.leaves_at lvl decls 0 (trans s)) ->
  ILRed.ired_nb rd glob F (canon (trans s)) U ->
  ∥ ∑ w, (U = canon (trans w)) × cumulSpec0 typing Σ Γ Conv s w A × typing Σ Γ w A ×
      (Forall L (LazyFront.leaves_at lvl decls 0 (trans w))) ∥.
Proof.
  intros hs HL HR. destruct (canon_ired_cnb hs HL HR) as [[w [ew [rw [hw HLw]]]]].
  constructor. exists w. split; [exact ew|]. split; [exact (fst (reds_nb_cumul wfΣ hInj hs rw))|].
  split; [exact hw|exact HLw].
Qed.

End CoreCnb.
