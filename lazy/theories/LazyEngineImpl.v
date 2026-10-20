(* Distributed under the terms of the MIT license. *)
(** * LazyEngineImpl.v — L1, L2, L3 assembled (WP-D4, milestone M2)

    [reduce_origin_proof] (L1), [reduce_mono_proof] (L2, in
    LazyEngineProofs.v), [reduce_total_proof] (L3) for [LazyEngine.reduce],
    under the driver's premises ([wf Σ], [Property1 Σ], the translated
    declarations) and ONE hypothesis still standing, WP-D2's: the
    translated environment is [env_raw] ([Henv]; D2 run 3 derives it from
    [wf Σ]).

    The chain of L1 (WP-D1 review): [run_sound] ([whnf_sound],
    [trbw_sound]) → [LazyReflect.ired_trans] → [reds_origin] →
    [il_to_tterm_strip_trans] → [trbw_whnf_t] (obligations:
    [LazyEngineFrag.obl_*] with the typing halves [LazyEngineTyped.typed_*])
    → [whnf_s_origin].  L3: [reduce_front_total], [acc_red1t],
    [sn_cred_code], [run_halts] ([eval_halts], [trbw_total]). *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILDecode ILLazyInv.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import TemplateRed Normalization.
From MetaRocq.Lazy Require LazyFront LazyEngine LazyReflect LazyReadback LazyReadbackTrans LazyReadbackWhnf
  LazyFrontFacts LazyFrontOk LazyFrontRaw LazyFrontWf LazyEngineProofs LazyEngineFrag LazyEngineTyped.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Impl.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(declarations) = Some decls).

(** WP-D2's standing hypothesis (D2 run 3: from [wf Σ]). *)
Hypothesis Henv : LazyFrontRaw.env_raw decls.

Local Abbreviation lvl := (LazyFront.front_level decls).

Lemma front_env Γ : wf_local Σ Γ -> LazyFrontOk.env_front decls (trans_local Γ).
Proof.
  intros wfΓ. apply LazyFrontRaw.env_raw_front; [exact Henv|].
  exact (LazyFrontWf.ctx_raw_trans wfΣ translated (LazyEngineTyped.pfrag_typed wfΣ translated)
    (LazyEngineTyped.pfrag_cargs wfΣ translated) Γ wfΓ).
Qed.

Lemma pfrag_of {Γ t A} : typing Σ Γ t A -> LazyFrontOk.pfrag decls (trans t) = true.
Proof. intros h. exact (LazyEngineTyped.pfrag_trans wfΣ Γ t A h decls translated). Qed.

Lemma mem_goal {Γ' raw P} : LazyFrontFacts.front_facts decls Γ' raw P ->
  Forall (LazyFrontFacts.tbl_mem (LazyFront.lp_lists P)) (LazyFront.leaves_at lvl decls 0 raw).
Proof. intros FF. apply Forall_forall. exact (LazyFrontFacts.fo_mem_goal _ _ _ _ FF). Qed.

(** ** L1 *)
Theorem reduce_origin_proof n Γ t A raw' :
  typing Σ Γ t A ->
  LazyEngine.reduce n decls (trans_local Γ) (trans t) = Some raw' ->
  ∥ ∑ u, (trans u = raw') × cumulSpec0 typing Σ Γ Conv t u A × EngineSpec.whnf_s Σ Γ u ∥.
Proof.
  intros ht hr. destruct (LazyEngineProofs.reduce_inv _ _ _ _ _ hr) as (P & EP & hr').
  pose proof (LazyEngineProofs.reduce_front_facts _ _ _ _ _ EP) as FF.
  pose proof (LazyEngineProofs.reduce_front_ok _ _ _ _ _ (front_env Γ (typing_wf_local ht)) EP) as FO.
  clear hr. rename hr' into hr.
  pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  destruct (LazyEngineProofs.run_sound P (LazyFrontFacts.fo_scoped _ _ _ _ FF) (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF)
    n raw' hr) as (v & u & Hw & Ht & Hu & -> & HR & Hc).
  rewrite (LazyFrontFacts.fo_code _ _ _ _ FF), (LazyFrontFacts.fo_mr _ _ _ _ FF) in HR.
  pose proof (pfrag_of ht) as pf.
  destruct (LazyReflect.ired_trans decls (trans_local Γ) lvl _ _ _ _ _ FH LazyFront.lazy_policy (trans t) u
    (LazyFrontOk.pfrag_rfrag _ _ pf) (mem_goal FF) HR) as (t' & Hred & -> & _ & HL').
  destruct (LazyEngineTyped.reds_origin wfΣ hInj translated ht Hred) as [[w [ew [cw hw]]]]. subst t'.
  pose proof (pfrag_of hw) as pfw.
  set (tb := LazyFront.lp_tb P) in *.
  assert (Himg : LazyReadback.il_to_tterm tb 0 (IL.strip (LazyFront.trans_at decls tb lvl LazyFront.lazy_policy 0 (trans w)))
     = trans w).
  { apply LazyReadbackTrans.il_to_tterm_strip_trans; [exact (LazyFrontOk.pfrag_tfront_clean _ _ pfw)|].
    apply (LazyFrontOk.front_ok_LIs _ _ _ _ _ _ _ _ _ FO). intros l Hl. eapply Forall_forall; eauto. }
  rewrite LazyReflect.strip_tr in Hu, Himg |- *.
  pose proof (LazyFrontFacts.fo_mr _ _ _ _ FF) as Emr.
  pose proof (LazyFrontOk.fo_flags _ _ _ _ _ _ _ _ _ FO) as EF.
  assert (Hnf : ∥ whnf_t decls (trans_local Γ)
      (LazyReadback.il_to_tterm tb 0 (LazyFront.trans_at decls tb lvl LazyFront.strict_policy 0 (trans w))) ∥).
  { apply (LazyReadbackWhnf.trbw_whnf_t decls (trans_local Γ) tb (LazyFront.lp_F P) (LazyFront.lp_mr P) (LazyFront.lp_glob P) v);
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
  rewrite Himg in Hnf. destruct Hnf as [Hnf].
  constructor. exists w. split; [exact (eq_sym Himg)|]. split; [exact cw|].
  exact (whnf_s_origin wfΣ hInj translated Γ w A hw Hnf).
Qed.

(** ** L3 *)
Theorem reduce_total_proof : EngineSpec.SN Σ -> forall Γ t A,
  typing Σ Γ t A ->
  exists n raw', LazyEngine.reduce n decls (trans_local Γ) (trans t) = Some raw'.
Proof.
  intros sn Γ t A ht. pose proof (pfrag_of ht) as pf.
  destruct (LazyFrontOk.reduce_front_total decls (trans_local Γ) (trans t) (front_env Γ (typing_wf_local ht)) pf)
    as (n0 & P & HP).
  destruct (HP n0 (le_n _)) as (_ & FF & FO).
  pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  pose proof (LazyReflect.sn_cred_code decls (trans_local Γ) lvl _ _ _ _ _ FH LazyFront.lazy_policy (trans t)
    (acc_red1t wfΣ hInj translated sn Γ t A ht) (LazyFrontOk.pfrag_rfrag _ _ pf) (mem_goal FF)) as HA.
  rewrite <- (LazyFrontFacts.fo_code _ _ _ _ FF), <- (LazyFrontFacts.fo_mr _ _ _ _ FF) in HA.
  destruct (LazyEngineProofs.run_halts P (LazyFrontFacts.fo_scoped _ _ _ _ FF) (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF)
    (LazyFrontFacts.fo_glob_below _ _ _ _ FF) HA) as [h Hh].
  destruct (Hh (Nat.max h n0) (Nat.le_max_l _ _)) as [raw' Hr].
  exists (Nat.max h n0), raw'.
  exact (LazyEngineProofs.reduce_intro _ _ _ _ _ _ (proj1 (HP (Nat.max h n0) (Nat.le_max_r _ _))) Hr).
Qed.

End Impl.

(** ** The instance (milestone M2)

    The one hypothesis left, WP-D2's: the translated environment of a
    well-formed [Σ] is [env_raw] (D2 run 3).  It is the functor's
    parameter until D2 lands; then [LazyEngineImpl] is applied to it. *)

Module Type ENV_RAW.
Axiom env_raw_of : forall {cf : checker_flags} {Σ : global_env_ext} {decls : Ast.Env.global_declarations},
  wf Σ -> trans_global_decls Σ.1.(declarations) = Some decls -> LazyFrontRaw.env_raw decls.
End ENV_RAW.

Module LazyEngineImpl (H : ENV_RAW) <: EngineSpec.LAZY_ENGINE.

Definition reduce : nat -> Ast.Env.global_declarations -> Ast.Env.context -> Ast.term -> option Ast.term :=
  LazyEngine.reduce.

Section Spec.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.

Definition spec_env : Type :=
  wf Σ × Property1 Σ ×
  (trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Theorem reduce_origin : spec_env -> forall n Γ t A raw',
  typing Σ Γ t A ->
  reduce n declarations (trans_local Γ) (trans t) = Some raw' ->
  ∥ ∑ u, (trans u = raw') × cumulSpec0 typing Σ Γ Conv t u A × EngineSpec.whnf_s Σ Γ u ∥.
Proof.
  intros (wfΣ & hInj & translated).
  exact (reduce_origin_proof wfΣ hInj translated (H.env_raw_of wfΣ translated)).
Qed.

Theorem reduce_mono : forall n n' Γ raw raw',
  n <= n' -> reduce n declarations Γ raw = Some raw' -> reduce n' declarations Γ raw = Some raw'.
Proof. intros n n' Γ raw raw'. exact (LazyEngineProofs.reduce_mono_proof n n' declarations Γ raw raw'). Qed.

Theorem reduce_total : spec_env -> EngineSpec.SN Σ -> forall Γ t A,
  typing Σ Γ t A ->
  exists n raw', reduce n declarations (trans_local Γ) (trans t) = Some raw'.
Proof.
  intros (wfΣ & hInj & translated).
  exact (reduce_total_proof wfΣ hInj translated (H.env_raw_of wfΣ translated)).
Qed.

End Spec.
End LazyEngineImpl.

(** ** The hypothesis discharged: WP-D2's [env_raw_trans] with R1
    ([pfrag_typed]) and its constructor-field half ([pfrag_cargs]). *)
Module EnvRawWf : ENV_RAW.
Definition env_raw_of {cf : checker_flags} {Σ : global_env_ext} {decls : Ast.Env.global_declarations}
  (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls) : LazyFrontRaw.env_raw decls :=
  LazyFrontWf.env_raw_trans wfΣ translated (LazyEngineTyped.pfrag_typed wfΣ translated)
    (LazyEngineTyped.pfrag_cargs wfΣ translated).
End EnvRawWf.

(** Milestone M2: the verified lazy engine. *)
Module LazyEngineM := LazyEngineImpl EnvRawWf.
