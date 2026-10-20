(* Distributed under the terms of the MIT license. *)
(** * LazyEngineTyped.v — the typing side of the lazy engine's proofs (WP-D4)

    (1) [reds_origin]: a [red1t] sequence from the erasure of a typed term
        ends at the erasure of a typed, convertible annotated term (the
        glue of the C3 review: [red1t_origin] step by step, [cumul_Trans]).
    (2) [pfrag]: the fragment of erased terms the reflection and the
        readback read ([rfrag] and no empty cofixpoint), true of the
        erasure of every typed term ([pfrag_trans]).
    (3) The visited positions ([tpos], the Template mirror of D3's
        [inpos]) and their typed origins.
    (4) Canonical forms: a typed term in [whnf_t] at an inductive type.
    (5) The obligations of [trbw_whnf_t] ([Hatoms], [Hprod], [Hcase],
        [Hneu]) on the strict translation of the erasure of a typed term. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity
  PCUICNormalCaseComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization.
From Stdlib Require Import Relations ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** (1) Many steps: the typed origin of a [red1t] sequence *)

Section Reds.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

Theorem reds_origin {Γ t A raw'} : typing Σ Γ t A ->
  clos_refl_trans Ast.term (fun x y => ∥ red1t decls (trans_local Γ) x y ∥) (trans t) raw' ->
  ∥ ∑ u, (trans u = raw') × cumulSpec0 typing Σ Γ Conv t u A × typing Σ Γ u A ∥.
Proof.
  intros h rs. apply clos_rt_rt1n_iff in rs.
  remember (trans t) as x eqn:ex. induction rs as [x|x y z [step] _ IH] in t, h, ex |- *.
  - subst x. constructor. exists t. split; [reflexivity|]. split; [|exact h].
    exact (cumul_spec_refl _ _ _ _ _ _ h).
  - subst x. destruct (red1t_origin wfΣ hInj translated h step) as [t1 [e1 [r1 h1]]].
    destruct (IH t1 h1 (eq_sym e1)) as [[u [eu [cu hu]]]].
    constructor. exists u. split; [exact eu|]. split; [|exact hu].
    eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local h))| |exact cu].
    exact (red1a_cumul wfΣ hInj Γ t t1 A h r1).
Qed.
End Reds.
