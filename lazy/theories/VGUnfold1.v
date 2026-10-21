(* Distributed under the terms of the MIT license. *)
(** * VGUnfold1.v — the lazy-δ engine's [unfold1] and its clauses
    (WP-V2 §14, D4)

    [vunfold1 n P v]: [ValueUnfold.unf] (the kernel's
    [unfold_ref_with_args]: the blocking bodied atom of the readback's
    spine replaced by its body's machine value, the frames above re-run)
    then the instance's [whnf] ([vwhnfc]: force + cofixpoint loop, the
    kernel's [whd_stack]).  [None] from [unf]: decline ([Some None]);
    [Tbot]: fuel ([None]).

    DEPARTURE from the plan's definition: the answer's readback is tested
    ([LazyReadback.trbw]; total on every held value, [trbw_total]), a
    value without one answers [None] (fuel).  Reason: [unfold1_mono] has
    no hypothesis on [v]; at fuel [n] a value whose readback is undefined
    (an inner [Tbot] at a non-strict position of [ILLazyMono.tle]: an
    atom's scrutinee, a pap's head, ...) exits the cofixpoint loop at
    once, while its [tle]-bigger fuel-[n'] counterpart may have a readback
    with a projected cofixpoint and step to a diverging forcing, so no
    answer at [n'] exists.  Excluding this without the test needs a fully
    bot-strict variant of [ILLazyMono] (every machine-built non-strict
    position is non-[Tbot] or bot at every fuel).  Cost: one readback of
    the answer per call (the loop's exit already read it once).

    Clauses (under [spec_env], [holds] := [vholds]):
    - [unfold1c_holds]: the answer holds a term convertible to the held
      one, [(whnf_s + vflex_head) × ¬vcofix_head] ([whnfc_holds]'s
      disjunct; [VGFlex] converts [vflex_head]);
    - [unfold1c_rigid]: a decline on a held fixed point of [vwhnfc] is on a
      [whnf_s] term that is not [vflex7] (U2: the readback is not [iflex];
      δ off: [ihnf_nodelta_split]; M-e);
    - [unfold1c_progress] (v6.13): its contrapositive;
    - [unfold1c_mono]: U4 + the loop reads only the readback. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontFacts LazyFrontOk LazyReadback LazyReadbackFacts
  LazyEngineProofs ValueUnfold.
From MetaRocq.Lazy Require Import ValueOrigin ValueRep Red1aMeta VGInstance VGOps VGWhnf.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The operation *)

Definition vunfold1 (n : nat) (P : vprog) (v : ILLazyMachine.tvalue) : option (option ILLazyMachine.tvalue) :=
  match ValueUnfold.unf (LazyFront.lp_F (vp_P P)) (vF P) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_gcode (vp_P P))
          n (vlink (vF P) n (vp_P P)) v with
  | None => Some None
  | Some w =>
      if ILLazyMachine.is_bot w then None else
      match vwhnfc n P w with
      | Some w' => match LazyReadback.trbw w' with Some _ => Some (Some w') | None => None end
      | None => None
      end
  end.

Lemma vunfold1_some n P v v' : vunfold1 n P v = Some (Some v') ->
  exists w, ValueUnfold.unf (LazyFront.lp_F (vp_P P)) (vF P) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_gcode (vp_P P))
          n (vlink (vF P) n (vp_P P)) v = Some w /\ ILLazyMachine.is_bot w = false /\ vwhnfc n P w = Some v' /\
    exists y, LazyReadback.trbw v' = Some y.
Proof.
  unfold vunfold1. destruct (ValueUnfold.unf _ _ _ _ _ _ v) as [w|] eqn:Eu; [|discriminate].
  destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|]. destruct (vwhnfc n P w) as [w'|] eqn:Ew; [|discriminate].
  destruct (LazyReadback.trbw w') as [y|] eqn:Ey; [|discriminate]. intros E. injection E as <-.
  exists w. split; [first [exact Eu|reflexivity]|]. split; [first [exact Eb|reflexivity]|].
  split; [first [exact Ew|reflexivity]|]. exists y. first [exact Ey|reflexivity].
Qed.

Lemma vunfold1_none n P v : vunfold1 n P v = Some None ->
  ValueUnfold.unf (LazyFront.lp_F (vp_P P)) (vF P) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_gcode (vp_P P))
    n (vlink (vF P) n (vp_P P)) v = None.
Proof.
  unfold vunfold1. destruct (ValueUnfold.unf _ _ _ _ _ _ v) as [w|]; [|reflexivity].
  destruct (ILLazyMachine.is_bot w); [discriminate|]. destruct (vwhnfc n P w) as [w'|]; [|discriminate].
  destruct (LazyReadback.trbw w'); discriminate.
Qed.

(** ** The clauses *)

Section Clauses.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).

(** [holds_of_ired] with the run at the SOURCE flags [lp_F] (the δ step
    is a reduction at [lp_F], not at [vF P]); the value well formed at
    [vF P]. *)
Lemma holds_of_ired_F {P Γ w S A U} :
  vctx_ok declarations P Γ -> typing Σ Γ S A ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans S)) ->
  ILLazyInv.twf (vF P) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) w ->
  ILLazyDecode.tdec w U ->
  ILRed.ired (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))
    (canon (decls := declarations) (vtbd P #|Γ|) (trans S)) U ->
  ∥ ∑ u, holds P Γ w u × reds_a Σ Γ S u × cumulSpec0 typing Σ Γ Conv S u A ∥.
Proof.
  intros Hc hS HL Hw Hd HR. pose proof HS as (wfΣ & hInj & translated).
  pose proof (typing_wf_local hS) as wΓ.
  destruct (inst_at HS P Γ Hc wΓ) as [FO Emr].
  destruct (LazyEngineProofs.trbw_total _ _ _ _ Hw) as [x Hx].
  destruct (LazyReadbackFacts.trbw_sound _ _ _ w U x Hw Hd Hx) as [HR2 _]. rewrite Emr in HR2.
  apply (ired_mono_flags _ _ _ _ (vF_le P)) in HR2.
  destruct (canon_ired_a wfΣ hInj translated Γ _ _ _ _ _ _ FO hS HL HR) as [[r [-> [rr [hr HLr]]]]].
  destruct (canon_ired_a wfΣ hInj translated Γ _ _ _ _ _ _ FO hr HLr HR2) as [[u [-> [ru [hu HLu]]]]].
  pose proof (reds_trans _ rr ru) as rSu.
  constructor. exists u. split; [|split; [exact rSu|exact (fst (reds_cumul wfΣ hInj hS rSu))]].
  apply holds_pack; [exact Hc|exact wΓ|exact Hw| |].
  - constructor. exists r, A. split; [split; assumption|]. split; [exact hr|exact ru].
  - unfold vdec, vdecode. rewrite Hx. f_equal. exact (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hu HLu).
Qed.

Theorem unfold1c_holds : forall n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t -> vunfold1 n P v = Some (Some v') ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A ×
      ((EngineSpec.whnf_s Σ Γ u + vflex_head Σ Γ u) × (vcofix_head Σ Γ u -> False)) ∥.
Proof.
  intros n P Γ t A v v' ht Hh E. pose proof HS as (wfΣ & hInj & translated).
  destruct (vunfold1_some n P v v' E) as (w & Eu & Eb & Ew & _).
  destruct (holds_unpack HS Hh) as (Hc & Hw & [(r & B & [Hd HL] & hr & crt)] & _).
  pose proof Hc as (Ed & Er & _). rewrite Ed in Er.
  pose proof (f_FF P Er) as FF.
  destruct (ValueUnfold.unf_sound (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) _ _ _ _ _
    (f_mr P Er) (vF_le P) (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF)
    n _ v _ w (f_vlink P Er n) Hw Hd Eu (ILLazySound.is_bot_false _ Eb)) as (Hw1 & U & HdU & HRU).
  destruct (holds_of_ired_F Hc hr HL Hw1 HdU HRU) as [(u & Hhu & _ & cru)].
  pose proof (conv_at wfΣ Γ ht crt cru) as c1.
  pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c1)) as hu.
  destruct (whnfc_holds HS n P Γ u A w v' hu Hhu Ew) as [_ [(u' & Hh' & c2 & Hnf)]].
  constructor. exists u'. split; [exact Hh'|]. split; [|exact Hnf].
  exact (cumul_Trans typing Σ Γ Conv _ _ _ A (wf_local_closed_context (typing_wf_local ht)) c1 c2).
Qed.

Theorem unfold1c_rigid : forall n m P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc m P v = Some v -> vunfold1 n P v = Some None ->
  ∥ EngineSpec.whnf_s Σ Γ t × (vflex7 Σ Γ t -> False) ∥.
Proof.
  intros n m P Γ t A v ht Hh Ev E. pose proof HS as (wfΣ & hInj & translated).
  pose proof (vunfold1_none n P v E) as Eu.
  destruct (whnfc_holds HS m P Γ t A v v ht Hh Ev) as [Hnt _].
  destruct (held_readback HS P Γ v t A ht Hh) as [(u0 & x & Hx & -> & Hh0 & c & hu0 & HL0)].
  pose proof (held_twf P Γ v t Hh) as Hw.
  pose proof (holds_ctx (Σ := Σ) (declarations := declarations) P Γ v t Hh) as Hc.
  pose proof Hc as (Ed & Er & _). rewrite Ed in Er.
  destruct (inst_at HS P Γ Hc (typing_wf_local ht)) as [FO Emr].
  pose proof (ValueUnfold.unf_decline _ _ _ _ _ n _ v Hw Eu _ Hx) as Hnfl.
  pose proof (LazyReadbackFacts.trbw_hnf _ _ _ (f_vbeta P Er) (f_vzeta P Er) (f_vfix P Er) v _ Hw Hnt Hx) as Hih.
  rewrite Emr in Hih.
  assert (Hnf : ∥ EngineSpec.whnf_s Σ Γ u0 ∥).
  { unfold vF in Hih. destruct (vp_delta P).
    - exact (canon_whnf_ihnf wfΣ hInj translated Γ _ _ _ _ _ _ FO hu0 HL0 Hih).
    - destruct (ihnf_nodelta_split _ _ _ Hih) as [Hi|Hfl]; [|contradiction].
      exact (canon_whnf_ihnf wfΣ hInj translated Γ _ _ _ _ _ _ FO hu0 HL0 Hi). }
  destruct Hnf as [Hnf].
  assert (Et : trans t = trans u0).
  { pose proof (holds_means (Σ := Σ) (declarations := declarations) P Γ v t Hh) as E1.
    pose proof (holds_means (Σ := Σ) (declarations := declarations) P Γ v u0 Hh0) as E2.
    rewrite E1 in E2. congruence. }
  pose proof (whnf_s_erasure wfΣ hInj translated ht hu0 Et Hnf) as Hnft.
  constructor. split; [exact Hnft|]. intros Hf. exact (flex_whnf wfΣ Γ t Hf Hnft).
Qed.

(** v6.13: [unfold1] does not decline on a flexible held weak head. *)
Theorem unfold1c_progress : forall n m P Γ t A v,
  typing Σ Γ t A -> holds P Γ v t -> vwhnfc m P v = Some v -> vflex7 Σ Γ t ->
  vunfold1 n P v <> Some None.
Proof.
  intros n m P Γ t A v ht Hh Ev Hf E.
  destruct (unfold1c_rigid n m P Γ t A v ht Hh Ev E) as [[_ Hn]]. exact (Hn Hf).
Qed.

End Clauses.

(** ** Fuel *)

(** The loop reads only the readback: from a [tle]-bigger start with the
    same (defined) readback it takes the same steps. *)
Lemma vloop_tle P : forall k k' a a2 w' y, k <= k' -> vloop k P a = Some w' -> LazyReadback.trbw w' = Some y ->
  ILLazyMono.tle a a2 ->
  exists w'', vloop k' P a2 = Some w'' /\ LazyReadback.trbw w'' = Some y.
Proof.
  intros [|k] k' a a2 w' y Hk E Ey Hle; [discriminate|]. destruct k' as [|k']; [lia|].
  cbn [vloop] in E |- *.
  destruct (LazyReadback.trbw a) as [x|] eqn:Ex.
  - pose proof (LazyReadbackFacts.trbw_mono a a2 x Ex Hle) as Ex2.
    assert (Es : vstep P a2 = vstep P a) by (unfold vstep; rewrite Ex, Ex2; reflexivity).
    rewrite Es. destruct (vstep P a) as [[a'|]|] eqn:Esa; [|injection E as <-|discriminate].
    + exists w'. split; [exact (vloop_mono k k' P a' w' ltac:(lia) E)|exact Ey].
    + exists a2. split; [reflexivity|]. rewrite Ex2. rewrite Ex in Ey. exact Ey.
  - assert (Es : vstep P a = Some None) by (unfold vstep; rewrite Ex; reflexivity).
    rewrite Es in E. injection E as <-. rewrite Ex in Ey. discriminate.
Qed.

Theorem unfold1c_mono : forall n n' P d v r,
  n <= n' -> vunfold1 n P v = Some r ->
  exists r', vunfold1 n' P v = Some r' /\
    match r, r' with
    | None, None => True
    | Some v', Some v'' => forall u, vdec P d v' = Some u -> vdec P d v'' = Some u
    | _, _ => False
    end.
Proof.
  intros n n' P d v [v'|] Hn E.
  - destruct (vunfold1_some n P v v' E) as (w & Eu & Eb & Ew & y & Ey).
    destruct (ValueUnfold.unf_mono _ _ _ _ n n' _ _ v w Hn (gtle_link _ n n' _ Hn) Eu) as (w2 & Eu2 & Hle).
    pose proof (ILLazyMono.tle_is_bot _ _ Hle Eb) as Eb2.
    unfold vwhnfc, vwhnf', vwhnf in Ew. cbv zeta in Ew.
    destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val w)) eqn:Ef; [discriminate|].
    pose proof (ILLazyMono.tle_force_val _ _ Hle) as Hlef.
    pose proof (ILLazyMono.tle_is_bot _ _ Hlef Ef) as Ef2.
    destruct (vloop_tle P (S n) (S n') _ _ v' y ltac:(lia) Ew Ey Hlef) as (w'' & Ew2 & Ey2).
    exists (Some w''). split.
    + unfold vunfold1. rewrite Eu2, Eb2. unfold vwhnfc, vwhnf', vwhnf. cbv zeta. rewrite Ef2, Ew2, Ey2. reflexivity.
    + intros u Hd. unfold vdec, vdecode in *. rewrite Ey in Hd. rewrite Ey2. exact Hd.
  - pose proof (vunfold1_none n P v E) as Eu. exists None. split; [|exact I].
    unfold vunfold1. rewrite (proj1 (ValueUnfold.unf_none_iff _ _ _ _ n n' _ (vlink (vF P) n' (vp_P P)) v) Eu).
    reflexivity.
Qed.
