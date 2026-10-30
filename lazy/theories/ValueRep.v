(* Distributed under the terms of the MIT license. *)
(** * ValueRep.v — WP-V3 run 3: the representation invariant by annotated reduction

    The reviewer's route (v6.3, G11): a held value's witness [r] (the
    typed term whose code is the value's decoding [tdec]) REDUCES to the
    held term ([reds_a], many [red1a] steps), instead of being convertible
    to it.  [red1a] reduces erased positions only and keeps the
    annotations, so the relation is componentwise on a stuck spine: the
    children of the held term are reducts of the witness's children, which
    is what [view_holds] needs without "equal erasures ⇒ convertible".

    - [reds_a] and its facts: transitivity, conversion and subject
      reduction ([red1a_cumul]), the origin of a Template reduction
      chain as an annotated chain ([reds_origin_a], C3's [red1t_origin]
      step by step).
    - [canon_ired_a]: IL steps from a canonical code reflect into an
      annotated reduction of its source (D1 + C3).
    - [rep_t] (the new [vrep_t]); [rep_of_ired_a] was removed in GF-1 (no callers). *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyReadback LazyReadbackFacts LazyReflect LazyFrontOk LazyEngineProofs
  LazyEngineTyped.
From MetaRocq.Lazy Require Import TemplateRed OriginTyped Normalization ValueOrigin.
From MetaRocq.Lazy Require Red1aNb.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** 1. Many annotated steps *)

(** [reds_a] lives in [Red1aNb] (W3d-1, W3-PLAN §2: [ValueTypedChain] no longer imports this file);
    the abbreviations keep the qualified [ValueRep.reds_a]/[rs_refl]/[rs_step]/[reds_trans] references
    compiling until each file is edited (they go with this file, W3a-rest). *)
Abbreviation reds_a := Red1aNb.reds_a.
Abbreviation rs_refl := Red1aNb.rs_refl.
Abbreviation rs_step := Red1aNb.rs_step.
Abbreviation reds_trans := Red1aNb.reds_trans.

Section RedsFacts.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

(** Reduction is conversion, and keeps the type. *)
Lemma reds_cumul {Γ t u A} : typing Σ Γ t A -> reds_a Σ Γ t u ->
  cumulSpec0 typing Σ Γ Conv t u A × typing Σ Γ u A.
Proof.
  intros h r. induction r as [t|t u w r _ IH] in A, h |- *.
  - split; [exact (cumul_Refl typing Σ Γ Conv t A h)|exact h].
  - pose proof (red1a_cumul wfΣ hInj Γ t u A h r) as c.
    pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c)) as hu.
    destruct (IH A hu) as [c' hw]. split; [|exact hw].
    exact (cumul_Trans typing Σ Γ Conv t u w A (wf_local_closed_context (typing_wf_local h)) c c').
Qed.

(** C3 step by step: an erased reduction chain of a typed term is the
    erasure of an annotated one. *)
Theorem reds_origin_a {Γ t A raw'} : typing Σ Γ t A ->
  clos_refl_trans Ast.term (fun x y => ∥ red1t decls (trans_local Γ) x y ∥) (trans t) raw' ->
  ∥ ∑ u, (trans u = raw') × reds_a Σ Γ t u × typing Σ Γ u A ∥.
Proof.
  intros h rs. apply clos_rt_rt1n_iff in rs.
  remember (trans t) as x eqn:ex. induction rs as [x|x y z [step] _ IH] in t, h, ex |- *.
  - subst x. constructor. exists t. split; [reflexivity|]. split; [exact (rs_refl t)|exact h].
  - subst x. destruct (red1t_origin wfΣ hInj translated h step) as [t1 [e1 [r1 h1]]].
    destruct (IH t1 h1 (eq_sym e1)) as [[u [eu [ru hu]]]].
    constructor. exists u. split; [exact eu|]. split; [exact (rs_step t t1 u r1 ru)|exact hu].
Qed.

End RedsFacts.

(** ** 2. The reflection, annotated *)

Section CoreA.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

Local Abbreviation lvl := (LazyFront.front_level decls).

Variables (Γ : context) (tb : LazyFront.tables) (rd : ILRed.readings) (glob : GIdx.gidx -> IL.il) (F : ILRed.flags)
  (body : GIdx.gidx -> option Ast.term) (L : LazyFront.leaf -> Prop) (mr : ILMachine.mreadings).
Hypothesis FO : LazyFrontOk.front_ok decls (trans_local Γ) lvl tb rd glob F body L.
Hypothesis Emr : ILMachine.mr_rd mr = rd.

Local Abbreviation canon := (canon (decls := decls) tb).

Lemma canon_ired_a {s A U} : typing Σ Γ s A -> Forall L (LazyFront.leaves_at lvl decls 0 (trans s)) ->
  ILRed.ired rd glob F (canon (trans s)) U ->
  ∥ ∑ w, (U = canon (trans w)) × reds_a Σ Γ s w × typing Σ Γ w A ×
      (Forall L (LazyFront.leaves_at lvl decls 0 (trans w))) ∥.
Proof.
  intros hs HL HR. pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  unfold ValueOrigin.canon in HR. rewrite <- (LazyReflect.strip_tr lvl decls tb LazyFront.strict_policy) in HR.
  destruct (LazyReflect.ired_trans decls (trans_local Γ) lvl _ _ _ _ _ FH LazyFront.strict_policy (trans s) U
    (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' wfΣ translated hs)) HL HR) as (t' & Hred & -> & _ & HL').
  destruct (reds_origin_a wfΣ hInj translated hs Hred) as [[w [ew [rw hw]]]]. subst t'.
  constructor. exists w. rewrite LazyReflect.strip_tr. split; [reflexivity|]. split; [exact rw|]. split; [exact hw|exact HL'].
Qed.

(** The invariant: the decoding is the code of a typed witness that
    reduces to the held term. *)
Definition rep_t (v : ILLazyMachine.tvalue) (t : term) : Type :=
  ∑ r B, (ILLazyDecode.tdec v (canon (trans r)) /\ Forall L (LazyFront.leaves_at lvl decls 0 (trans r))) ×
    typing Σ Γ r B × reds_a Σ Γ r t.

End CoreA.
