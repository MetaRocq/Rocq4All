(* Distributed under the terms of the MIT license. *)
(** * W3d-1: the injected suspension is typed at the kernel's closure term (W3-PLAN §1, route (C))

    The kernel's closure of [t] in an environment [env] holding the terms [ts] is the term
    [subst0 ts t] itself (no reannotation, no reduct: [cClosure.ml]'s [inject]).  So the Domain's
    exact injection spec ([ValueTreeDomain.H_inject_spec]: the injected value witnesses
    [subst0 ts t]) is typed by [vty_thunk] from
    - [vtys_of_subslet]: an environment of type-erased witnesses ([rwit]'s [∥∑B, vty Γ v r B∥]) of a
      substitution [ts] for [Ξ] is a [vtys] at [Ξ] ([vty_retype]: annotated typing is unique up to a
      sorted conversion chain, [PCUICAnnotatedTypingUnique.typing_unique_path]);
    - [code_at_icode]: the injection's code [VGInject.icode] is [code_at], given the leaves
      ([nmh] of the translation is W3i's [ValueTypedInst.nmh_trans_at]);
    - the force clause of the suspension: a hypothesis of [vty_inject] (W3d-2 discharges it by
      [ValueTypedMain.vsusp_force_typed]; [vsusp_inject] below is that instance).

    Hypotheses: [wf Σ], [Property1 Σ] only (as in every W0 section).  Probe:
    [lazy/gates/w3plan/w3plan_probe.v]. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICConversionChain PCUICAnnotatedTypingUnique PCUICGuardSpecification PCUICSubslet.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import LazyGuard ValueTypedSubst ValueTyped.
From MetaRocq.Lazy Require LazyFront LazyReflect VGInstance VGInject ValueTypedMain ValueTypedInst.
From IL2 Require Import GIdx IL ILRed ILMachine ILLazyMachine.
From IL2 Require ILLazyInv.
From MetaRocq.Lazy Require ValueTypedRowsCase ValueTypedRowsIota.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Retype.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables} {Ld : nat -> LazyFront.leaf -> Prop}.
Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation code_at := (code_at decls tbd Ld).

Lemma vty_chain {Γ v t A B} (ch : Chain Σ Γ A B) : chain_target_sortings ch -> vty Γ v t A -> vty Γ v t B.
Proof.
  induction ch as [A|A B C [s c] ch IH]; cbn; intros hs h; [exact h|].
  destruct hs as [hB hs]. apply IH; [exact hs|]. eapply vty_cumul; [exact h|exact hB|exact c].
Qed.

(** A value typed at one type of its term is typed at every type of it. *)
Theorem vty_retype {Γ v t A B} : vty Γ v t A -> Σ ;;; Γ |- t : B -> vty Γ v t B.
Proof.
  intros h hB. destruct (typing_unique_path wfΣ Γ t A B (vty_typing wfΣ hInj h) hB) as [ch hs].
  exact (vty_chain ch hs h).
Qed.

(** The injection environment: type-erased witnesses of a substitution are a [vtys]. *)
Lemma vtys_of_subslet {Γ env s Ξ} :
  Forall2 (fun v a => ∥ ∑ B, vty Γ v a B ∥) env s -> subslet Σ Γ s Ξ -> ∥ vtys Γ env s Ξ ∥.
Proof.
  intros hw hs. induction hs as [|Δ s na sT a T hs IH ha|Δ s na sT d T hs IH hd] in env, hw |- *.
  - inversion hw; subst. constructor. constructor.
  - inversion hw as [|v a' env' s' hv hw']; subst. destruct hv as [[B hv]]. destruct (IH _ hw') as [ih].
    constructor. apply vtys_ass; [exact ih|]. exact (vty_retype hv ha).
  - inversion hw as [|v a' env' s' hv hw']; subst. destruct hv as [[B hv]]. destruct (IH _ hw') as [ih].
    constructor. apply vtys_def; [exact ih|exact (vty_retype hv hd)|exact (conv_refl hd)].
Qed.

(** [vty_inject]: the statement W3d-2 reproves [H_inject_ok_g]/[H_dinject_ok_g] on.  The environment
    premise is [rwit]'s typed conjunct (W3b-1), the subslet and typing premises are
    [H_inject_spec]'s, [code_at] is [code_at_icode]'s, the force clause is [vty_thunk]'s. *)
Theorem vty_inject {Γ env ts Ξ c t T th} :
  Forall2 (fun v a => ∥ ∑ B, vty Γ v a B ∥) env ts -> subslet Σ Γ ts Ξ ->
  code_at Γ #|Ξ| c t -> Σ ;;; Γ ,,, Ξ |- t : T ->
  ((Thunk.Thunk.force th = Tbot) +
   (∑ t', vty Γ (Thunk.Thunk.force th) t' (subst0 ts T) × (ILLazyInv.is_thunk (Thunk.Thunk.force th) = false) ×
          cumulSpec0 typing Σ Γ Conv (subst0 ts t) t' (subst0 ts T))) ->
  ∥ vty Γ (Tthunk (None, c, env) th) (subst0 ts t) (subst0 ts T) ∥.
Proof.
  intros hw hs hc ht hf. destruct (vtys_of_subslet hw hs) as [he].
  constructor. eapply vty_thunk; [exact he|exact hc|exact ht|exact hf].
Qed.

(** The type-erased form ([rwit]'s conjunct) of [vty_inject]'s conclusion. *)
Corollary vty_inject_erased {Γ env ts Ξ c t T th} :
  Forall2 (fun v a => ∥ ∑ B, vty Γ v a B ∥) env ts -> subslet Σ Γ ts Ξ ->
  code_at Γ #|Ξ| c t -> Σ ;;; Γ ,,, Ξ |- t : T ->
  ((Thunk.Thunk.force th = Tbot) +
   (∑ t', vty Γ (Thunk.Thunk.force th) t' (subst0 ts T) × (ILLazyInv.is_thunk (Thunk.Thunk.force th) = false) ×
          cumulSpec0 typing Σ Γ Conv (subst0 ts t) t' (subst0 ts T))) ->
  ∥ ∑ B, vty Γ (Tthunk (None, c, env) th) (subst0 ts t) B ∥.
Proof. intros hw hs hc ht hf. destruct (vty_inject hw hs hc ht hf) as [h]. constructor. exact (_; h). Qed.
End Retype.

(** The injection's code is [code_at] given the leaves; [nmh] of the translation is W3i's
    [ValueTypedInst.nmh_trans_at]. *)
Lemma code_at_icode (Q : VGInstance.vprog) Γ d t :
  Forall (VGInstance.vL Q #|Γ|) (LazyFront.leaves_at (LazyFront.front_level (VGInstance.vp_decls Q)) (VGInstance.vp_decls Q) d (trans t)) ->
  code_at (VGInstance.vp_decls Q) (VGInstance.vtbd Q) (VGInstance.vL Q) Γ d (VGInject.icode Q #|Γ| d (trans t)) t.
Proof.
  intros HL. split; [|split; [exact HL|exact (ValueTypedInst.nmh_trans_at _ _ _ _ _ _)]].
  unfold VGInject.icode, tsd. apply LazyReflect.strip_tr.
Qed.

(** [vty_inject] at the machine's suspension [ValueTypedMain.susp] (VGView's [vsusp]): the force
    clause discharged by [ValueTypedMain.vsusp_force_typed] (through [vsusp_vty]).  The section
    hypotheses are [ValueTypedMain]'s (W3i's instance obligations and W1's machine side). *)
Section Susp.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ).
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).
Hypothesis hNoBad : forall n, ~ Ld n LazyFront.Lbad.
Context (F : flags) (mr : mreadings).
Hypothesis hshape : forall r, ValueTypedRowsCase.ctor_shape_ok (Σ := Σ) decls tbd Ld r (mr_npars mr r) (mr_arity mr r).
Hypothesis hproj : forall p r, ValueTypedRowsCase.proj_ok decls tbd Ld (mr_rd mr) p r.
Hypothesis hiota : ValueTypedRowsIota.iota_ok (Σ := Σ) decls tbd Ld mr.
Variables (dA : gidx -> bool) (Ft : flags) (glob : gidx -> il).
Hypothesis HFt_r : forall t u, ired_nb (mr_rd mr) glob F t u -> ired_nb (mr_rd mr) glob Ft t u.
Local Abbreviation vty := (vty Σ decls tbd Ld).

Theorem vsusp_inject Γ n G c env ts Ξ t T :
  ILLazyInv.gtab_ok_nb F dA Ft mr glob G -> Forall (ILLazyInv.twf_nb F dA Ft mr glob) env ->
  iclosed (length env) c = true -> ifix_ok c = true ->
  ValueTypedMain.gtyped_at (Σ := Σ) decls tbd Ld Γ G ->
  Forall2 (fun v a => ∥ ∑ B, vty Γ v a B ∥) env ts -> subslet Σ Γ ts Ξ ->
  code_at decls tbd Ld Γ #|Ξ| c t -> Σ ;;; Γ ,,, Ξ |- t : T ->
  ∥ vty Γ (ValueTypedMain.susp F mr n G c env) (subst0 ts t) (subst0 ts T) ∥.
Proof.
  intros hG he hc hf hGt hw hs hcode ht. destruct (vtys_of_subslet wfΣ hInj hw hs) as [hv].
  constructor. exact (ValueTypedMain.vsusp_vty wfΣ hInj decls tbd Ld hNoBad F mr hshape hproj hiota dA Ft glob HFt_r
    Γ n G c env Ξ ts t T hG he hc hf hGt hv hcode ht).
Qed.
End Susp.
