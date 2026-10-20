(* Distributed under the terms of the MIT license. *)
(** * ValueOrigin.v — VL1 ([whnf_origin]) at depth, on level atoms (WP-V2)

    The value-level engine's [whnf] ([ValueSpec.VALUE_ENGINE.whnf]) is the
    machine's forcing of a value, at one of two flag sets of one program:
    δ on ([lp_F P]) or δ off ([nodelta (lp_F P)]).  VL1 asks for the
    ORIGIN of its answer: the decode of the result is a typed term
    convertible to the input's meaning and weak-head normal ([whnf_s]),
    resp. weak-head normal modulo δ at δ off.

    This file:

    - Part 1, [ired_mono_flags]: the IL calculus is monotone in the flags
      (by induction on [cred]/[ihead]), for the δ-off variant.
    - Part 2, [force_origin]: the verified lazy-port chain of
      [LazyEngineImpl.reduce_origin_proof] (L1) generalised from "the run
      of the goal's code" to "the forcing of ANY well-formed value whose
      decoding is the code of a typed term", over ANY tables and context
      satisfying WP-D2's [front_ok].  Every link is reused verbatim:
      [ILLazySound.force_val_sound] (A2), [trbw_sound] (D3),
      [LazyReflect.ired_trans] (D1), [reds_origin] (C3),
      [il_to_tterm_strip_trans] (D3), [trbw_whnf_t] with D4's obligations
      ([LazyEngineFrag.obl_*], [LazyEngineTyped.typed_*]),
      [whnf_s_origin] (C3).
    - Part 3, the tables-at-depth device [tb_at]: a context [Γ ,,, Δ] of
      depth [d] whose hypotheses are LEVEL atoms is presented to D1/D3/C3
      as an ordinary tables record whose [tb_atom (AHyp j)] is the atom of
      level [d - 1 - j]; the binders of [Δ] are atoms without a body.  The
      decode at depth [d] is [il_to_tterm (tb_at … d) 0 ∘ trbw], so the
      level clause of the plan's [il_to_tterm'] IS D3's [AHyp] clause,
      read through [tb_at].
    - Part 4, the value engine's [whnf] (the plan's §2.2 definition,
      isolated in [vwhnf] so that V1's [ValueEngine.whnf] re-targets it by
      [reflexivity]) and VL1 for it ([vwhnf_origin]), for values whose
      decoding is canonical (Part 5 of the packet: the spec gap).

    See [lazy/gates/WP-V2.md] for the statements, the spec gaps found, and
    the remainder. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import TemplateRed Normalization.
From MetaRocq.Lazy Require LazyFront LazyReflect LazyReadback LazyReadbackFacts LazyReadbackTrans LazyReadbackWhnf
  LazyFrontOk LazyEngineFrag LazyEngineTyped LazyEngineProofs.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Part 1 — the calculus is monotone in the flags *)

Section FlagsMono.
Import IL ILRed.

(** [F'] has every rule [F] has. *)
Definition flags_le (F F' : flags) : Prop :=
  (f_beta F = true -> f_beta F' = true) /\ (f_zeta F = true -> f_zeta F' = true) /\
  (f_iota F = true -> f_iota F' = true) /\ (f_fix F = true -> f_fix F' = true) /\
  (forall g, f_delta F g = true -> f_delta F' g = true) /\
  (forall p, f_proj F p = true -> f_proj F' p = true).

Variables (rd : readings) (glob : nat -> il).

Lemma ihead_mono_flags F F' : flags_le F F' -> forall t u, ihead rd glob F t u -> ihead rd glob F' t u.
Proof.
  intros (Hb & Hz & Hi & Hf & Hd & Hp) t u H. destruct H.
  - apply ih_beta; auto.
  - apply ih_zeta; auto.
  - eapply ih_iota; eauto.
  - eapply ih_proj; eauto.
  - eapply ih_fix; eauto.
  - apply ih_delta; auto.
Qed.

Lemma cred_mono_flags F F' : flags_le F F' -> forall t u, cred rd glob F t u -> cred rd glob F' t u.
Proof.
  intros Hle t u H. induction H; try (econstructor; eassumption).
  apply cr_head; [|assumption]. eapply ihead_mono_flags; eassumption.
Qed.

Theorem ired_mono_flags F F' : flags_le F F' -> forall t u, ired rd glob F t u -> ired rd glob F' t u.
Proof.
  intros Hle t u H. induction H as [x y Hs|x|x y z _ IH1 _ IH2].
  - apply rt_step. eapply cred_mono_flags; eassumption.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

(** The two flag sets of one program: δ off is below δ on. *)
Definition nodelta (F : flags) : flags :=
  mkflags (f_beta F) (f_zeta F) (f_iota F) (f_fix F) (fun _ => false) (f_proj F).

Lemma nodelta_le F : flags_le (nodelta F) F.
Proof. unfold flags_le, nodelta; cbn. repeat split; auto; discriminate. Qed.

Corollary ired_nodelta F t u : ired rd glob (nodelta F) t u -> ired rd glob F t u.
Proof. apply ired_mono_flags, nodelta_le. Qed.

End FlagsMono.

(** ** Part 2 — the origin of a forced value (the L1 chain, generalised)

    [reduce_origin_proof] runs the goal's code [lp_code P] and reads the
    answer back.  Here the input is any well-formed value [v] ([twf])
    whose decoding ([tdec], the evaluator's semantics, which reads the
    thunks' ghosts) is the code of a typed term [s]; the tables, the
    readings and the context are any for which WP-D2's [front_ok] holds
    and [s]'s leaves are in the program's leaf predicate.  That is the
    shape every value of the value engine has once the tables are read at
    the right depth (Part 3). *)

Section Core.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

Local Abbreviation lvl := (LazyFront.front_level decls).

Lemma pfrag_of' {Γ t A} : typing Σ Γ t A -> LazyFrontOk.pfrag decls (trans t) = true.
Proof. intros h. exact (LazyEngineTyped.pfrag_trans wfΣ Γ t A h decls translated). Qed.

Variables (Γ : context) (tb : LazyFront.tables) (rd : ILRed.readings) (glob : nat -> IL.il) (F : ILRed.flags)
  (body : nat -> option Ast.term) (L : LazyFront.leaf -> Prop) (mr : ILMachine.mreadings).
Hypothesis FO : LazyFrontOk.front_ok decls (trans_local Γ) lvl tb rd glob F body L.
Hypothesis Emr : ILMachine.mr_rd mr = rd.

(** The code of a source term at the tables (the strict translation:
    [strip] erases the laziness markers, [LazyReflect.strip_tr]). *)
Definition canon (t : Ast.term) : IL.il := LazyFront.trans_at decls tb lvl LazyFront.strict_policy 0 t.

Lemma canon_strip π t : IL.strip (LazyFront.trans_at decls tb lvl π 0 t) = canon t.
Proof. apply LazyReflect.strip_tr. Qed.

(** The readback of a canonical code is its source (D3). *)
Lemma canon_back {Γ' w B} : typing Σ Γ' w B -> Forall L (LazyFront.leaves_at lvl decls 0 (trans w)) ->
  LazyReadback.il_to_tterm tb 0 (canon (trans w)) = trans w.
Proof.
  intros hw HL. unfold canon. rewrite <- (canon_strip LazyFront.strict_policy).
  apply LazyReadbackTrans.il_to_tterm_strip_trans; [exact (LazyFrontOk.pfrag_tfront_clean _ _ (pfrag_of' hw))|].
  apply (LazyFrontOk.front_ok_LIs _ _ _ _ _ _ _ _ _ FO). intros l Hl. eapply Forall_forall; eauto.
Qed.

(** Many IL steps from a canonical code reflect into [red1t] steps from
    its source, which keep the type (D1 + C3). *)
Lemma canon_ired {s A U} : typing Σ Γ s A -> Forall L (LazyFront.leaves_at lvl decls 0 (trans s)) ->
  ILRed.ired rd glob F (canon (trans s)) U ->
  ∥ ∑ w, (U = canon (trans w)) × cumulSpec0 typing Σ Γ Conv s w A × typing Σ Γ w A ×
      (Forall L (LazyFront.leaves_at lvl decls 0 (trans w))) ∥.
Proof.
  intros hs HL HR. pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  unfold canon in HR. rewrite <- (canon_strip LazyFront.strict_policy) in HR.
  destruct (LazyReflect.ired_trans decls (trans_local Γ) lvl _ _ _ _ _ FH LazyFront.strict_policy (trans s) U
    (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' hs)) HL HR) as (t' & Hred & -> & _ & HL').
  destruct (LazyEngineTyped.reds_origin wfΣ hInj translated hs Hred) as [[w [ew [cw hw]]]]. subst t'.
  constructor. exists w. rewrite canon_strip. split; [reflexivity|]. split; [exact cw|]. split; [exact hw|exact HL'].
Qed.

(** The normality half: the readback of a forced well-formed value whose
    readback is a canonical code is [whnf_s] at its source (D3 + D4's
    obligations + C3).  [F] has β, ζ, fix on ([front_ok]: [lazy_flags]). *)
Lemma canon_whnf {w B x} : typing Σ Γ w B -> Forall L (LazyFront.leaves_at lvl decls 0 (trans w)) ->
  ILLazyInv.twf F mr glob x -> ILLazyInv.is_thunk x = false -> LazyReadback.trbw x = Some (canon (trans w)) ->
  ∥ EngineSpec.whnf_s Σ Γ w ∥.
Proof.
  intros hw HL' Hw Ht Hu.
  pose proof (pfrag_of' hw) as pfw.
  pose proof (LazyFrontOk.fo_flags _ _ _ _ _ _ _ _ _ FO) as EF.
  assert (Hnf : ∥ whnf_t decls (trans_local Γ) (LazyReadback.il_to_tterm tb 0 (canon (trans w))) ∥).
  { apply (LazyReadbackWhnf.trbw_whnf_t decls (trans_local Γ) tb F mr glob x);
      [rewrite EF; reflexivity|rewrite EF; reflexivity|rewrite EF; reflexivity|exact Hw|exact Ht|exact Hu| | | |].
    - apply (LazyEngineFrag.obl_atoms _ _ _ _ _ _ _ _ _ FO _ pfw HL').
      + eapply LazyEngineTyped.typed_rel; eassumption.
      + eapply LazyEngineTyped.typed_sort; eassumption.
      + eapply LazyEngineTyped.typed_const; eassumption.
    - eapply LazyEngineFrag.obl_prod.
      all: first [exact pfw | exact HL' | (eapply LazyEngineTyped.typed_prod; eassumption)].
    - exact (LazyEngineFrag.obl_case _ _ _ _ _ _ _ _ _ FO _ pfw HL').
    - rewrite Emr. apply (LazyEngineFrag.obl_neu _ _ _ _ _ _ _ _ _ FO _ pfw HL').
      + eapply LazyEngineTyped.typed_case; eassumption.
      + eapply LazyEngineTyped.typed_proj; eassumption.
      + eapply LazyEngineTyped.typed_fix_arg; eassumption. }
  rewrite (canon_back hw HL') in Hnf. destruct Hnf as [Hnf].
  constructor. exact (whnf_s_origin wfΣ hInj translated Γ w B hw Hnf).
Qed.

(** **The core theorem**: forcing a well-formed value whose decoding is
    the code of a typed [s] answers the readback of a typed, convertible,
    [whnf_s] term.  [reduce_origin_proof] is the instance [v := the
    goal's code's thunk], [s := t]. *)
Theorem force_origin s A v x :
  typing Σ Γ s A -> Forall L (LazyFront.leaves_at lvl decls 0 (trans s)) ->
  ILLazyInv.twf F mr glob v -> ILLazyDecode.tdec v (canon (trans s)) ->
  ILLazyMachine.force_val v <> ILLazyMachine.Tbot ->
  LazyReadback.trbw (ILLazyMachine.force_val v) = Some x ->
  ∥ ∑ u, (LazyReadback.il_to_tterm tb 0 x = trans u) × cumulSpec0 typing Σ Γ Conv s u A ×
      EngineSpec.whnf_s Σ Γ u × typing Σ Γ u A ∥.
Proof.
  intros hs HL Hw Hd Hne Hx.
  destruct (ILLazySound.force_val_sound F mr glob v Hw Hne) as (Hw' & Hnt & Hfd).
  destruct (Hfd _ Hd) as (U & HU & HR1).
  destruct (LazyReadbackFacts.trbw_sound F mr glob _ U x Hw' HU Hx) as [HR2 _].
  rewrite Emr in HR1, HR2.
  destruct (canon_ired hs HL (ILRed.ired_trans _ _ _ _ _ _ HR1 HR2)) as [[w [-> [cw [hw HLw]]]]].
  pose proof (canon_back hw HLw) as Eb.
  destruct (canon_whnf hw HLw Hw' (LazyEngineProofs.not_thunk _ Hnt) Hx) as [Hnf].
  constructor. exists w. split; [exact Eb|]. split; [exact cw|]. split; [exact Hnf|exact hw].
Qed.

End Core.
