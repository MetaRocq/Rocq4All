(* Distributed under the terms of the MIT license. *)
(** * VGReduct.v — reduct-form clauses for the flag-generic instance (WP-U7f3a)

    LAZY_URP_NOFUEL.md §2.6 (F4): the answer of an operation is a REDUCT of
    its input, not only convertible to it.  The existing clauses
    ([whnf_holds], [unfold1_holds], [apply_holds], [plug_holds]) state the
    conversion corollary; here the reduction itself, read off il2's
    soundness chain ([force_val_sound] / [apply_sound] / [whnf_sound] /
    [ValueUnfold.unf_sound] → [canon_ired_a]).

    The carrier is the WITNESS of a value ([rwit P Γ v r]): a typed term [r]
    whose strict code is the value's ghost decoding ([tdec v (canon r)]).
    The order is [red1a] on witnesses (the order [EngineSpec.SN] is
    about), not [cred] on decoded IL terms.  Every [cred] step reflects to a [red1a]
    step ([LazyReflect.red1_trans] + [Normalization.red1t_origin]), so the
    IL-level facts transfer ([rwit_ired], [rwit_cred1]).

    Clauses (all under [spec_env]; [rred] = [red1a*], [rred1] = [red1a+]):
    - [rwit_of_holds]: a held value has a witness convertible to the held term;
    - [whnf_red]: [vwhnfc] — the forcing;
    - [vunfold1_red], [vunfold1_d_red]: [unfold1] (fuelled and diagonal);
      strict ([rred1]) when the unfolding path of the input reaches its
      δ atom through no suspension ([upath_ok]), which every value with a
      flex view head satisfies ([upath_view]);
    - [vunfold1_settled], [vunfold1_d_settled]: [unfold1]'s answer is
      rigid for [unf] at every fuel (the next [unfold1] declines);
    - [apply_red]: [apply v vs] is a reduct of [mkApps r rs] (and
      [apply_red_il], at the IL, for closures without a witness);
    - [VGReductPlug.plug_red]: [plug K h] is a reduct of the frames
      around [h]'s witness.

    Not strict in general (finding of this packet): [unfold1] on a value
    whose [unf] path meets a suspension (a fixpoint blocked on an
    IRRELEVANT recursive argument that is a thunk, [twa_fix]) forces that
    suspension first; the forced value may decode to the same term (zero
    [cred] steps).  The driver's [veqwhnf] calls [unfold1] only on flex
    views, where [upath_view] gives strictness; [vreduce]'s δ loop may
    meet the non-strict case, but then the answer is settled. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalSound.
From MetaRocq.PCUIC Require PCUICAnnotatedSpine.
From MetaRocq.SafeChecker Require TemplateConversionSplitNeutrals.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono.
From IL2 Require Thunk.
From MetaRocq.Lazy Require ValueSpec EngineSpec LazyFront LazyFrontFacts LazyFrontOk LazyReflect LazyReadback LazyReadbackFacts
  LazyEngineProofs LazyEngine ValueUnfold ValueWhnf VGView VGTree VGUnfold1D.
From MetaRocq.Lazy Require Import ValueOrigin ValueRep Normalization VGInstance VGOps VGWhnf VGUnfold1.
From MetaRocq.Lazy Require ValueTyped ValueTypedSubst ValueTypedInst ValueTypedChain TdecDet.
From MetaRocq.Lazy Require Red1aNb LazyReflectNb NormalizationNb ValueRepNb.
#[local] Arguments existT [A]%_type_scope P%_function_scope x _.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** 1. Witnesses and the order *)

Section Wit.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation canon P Γ t := (canon (decls := declarations) (vtbd P #|Γ|) (trans t)).
Local Abbreviation twf P := (vtwf P).
Local Abbreviation IR P := (ILRed.ired (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))).

(** [r] is a witness of [v] at [Γ]: [v] is a well-formed value of the
    program at a context it knows, its ghost decoding is the strict code
    of [r], [r] is typed at [Γ] (so [Acc] of [red1a] at [r] under
    [EngineSpec.SN Σ]), and [v] is closure-typed at SOME index: the two
    halves are decoupled (W3-HOLDS-PLAN §1.4/§6, R-H1).  The chain and the
    measure read [r]; the typed rows read the [vty] half.  Where a consumer
    needs the two related, it obtains the conversion locally (at a machine
    output: [rwit_ired], [apply_red]).  The code and leaves are [r]'s own: the chain
    witness of [canon_ired_a] carries the strict code of [r] and may
    differ from the closure-typed term in its annotations (WP-urp-w3b1 §2). *)
Definition rwit (P : vprog) (Γ : context) (v : ILLazyMachine.tvalue) (r : term) : Prop :=
  vctx_ok declarations P Γ /\ twf P v /\
  ILLazyDecode.tdec v (canon P Γ r) /\
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans r)) /\
  ∥ (∑ B, typing Σ Γ r B) × (∑ r' B', ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ v r' B') ∥.

(** Many and at least one [red1a] step, squashed. *)
(** R2 (GF-3): non-block chains ([Red1aNb.red1a_nb]/[reds_nb]); [rred_rredc] is then
    [reds_nb_cumul], no guard hypothesis.  [rred_reds_a]/[rred1_red1a] embed into the
    [red1a] chains for consumers on [reds_a]. *)
Definition rred (Γ : context) (r r' : term) : Prop := ∥ Red1aNb.reds_nb Σ Γ r r' ∥.
Definition rred1 (Γ : context) (r r' : term) : Prop :=
  ∥ ∑ r1, Red1aNb.red1a_nb Σ Γ r r1 × Red1aNb.reds_nb Σ Γ r1 r' ∥.

Lemma rred_refl Γ r : rred Γ r r.
Proof. constructor. apply Red1aNb.rnb_refl. Qed.

Lemma rred_trans Γ r1 r2 r3 : rred Γ r1 r2 -> rred Γ r2 r3 -> rred Γ r1 r3.
Proof. intros [h1] [h2]. constructor. exact (Red1aNb.reds_nb_trans _ h1 h2). Qed.

Lemma rred1_rred Γ r r' : rred1 Γ r r' -> rred Γ r r'.
Proof. intros [(r1 & h1 & h2)]. constructor. exact (Red1aNb.rnb_step _ _ _ _ _ h1 h2). Qed.

Lemma rred_reds_a Γ r r' : rred Γ r r' -> ∥ reds_a Σ Γ r r' ∥.
Proof. intros [h]. constructor. exact (Red1aNb.reds_a_of_nb Σ h). Qed.

Lemma rred1_red1a Γ r r' : rred1 Γ r r' -> ∥ ∑ r1, red1a Σ Γ r r1 × reds_a Σ Γ r1 r' ∥.
Proof. intros [(r1 & h1 & h2)]. constructor. exists r1. exact (Red1aNb.red1a_of_nb Σ h1, Red1aNb.reds_a_of_nb Σ h2). Qed.

(** One [red1a] step, then [reds_a]: the strictness clause of [ValueTreeDomain.H_unfold1_spec]
    (GF-3 session 4: the unfolding loop's tail runs through [whnf], whose chain is [rredc]'s
    [reds_a] half). *)
Definition rred1a (Γ : context) (r r' : term) : Prop := ∥ ∑ r1, red1a Σ Γ r r1 × reds_a Σ Γ r1 r' ∥.

Lemma rred1_rred1a_l Γ r1 r2 r3 : rred1 Γ r1 r2 -> ∥ reds_a Σ Γ r2 r3 ∥ -> rred1a Γ r1 r3.
Proof.
  intros h [h3]. destruct (rred1_red1a _ _ _ h) as [(x & h1 & h2)]. constructor. exists x.
  exact (h1, Red1aNb.reds_trans Σ h2 h3).
Qed.

(** [rred] and the Iface's [rredc] (W3d-1: [H_whnf]/[H_apply]/[H_plug] and the [clos_wit]/[head_wit]/
    [view_wit] positions state [ValueTypedChain.rredc]): a [reds_nb] chain converts
    ([ValueTypedChain.rredc_of_nb], no guard).  The converse is gone (GF-3 session 4): [rredc]'s chain
    half is a [reds_a] chain, which may step inside blocks (the case frame, W3-PLUGX-NB). *)
Lemma rred_rredc (wfΣ : wf Σ) (hInj : Property1 Σ) {Γ r r'} : rred Γ r r' -> ValueTypedChain.rredc (Σ := Σ) Γ r r'.
Proof. intros [c]. exact (ValueTypedChain.rredc_of_nb wfΣ hInj c). Qed.

Lemma rred1_rred_l Γ r1 r2 r3 : rred1 Γ r1 r2 -> rred Γ r2 r3 -> rred1 Γ r1 r3.
Proof. intros [(x & h1 & h2)] [h3]. constructor. exists x. split; [exact h1|exact (Red1aNb.reds_nb_trans _ h2 h3)]. Qed.

Lemma rred_rred1_l Γ r1 r2 r3 : rred Γ r1 r2 -> rred1 Γ r2 r3 -> rred1 Γ r1 r3.
Proof.
  intros [h1] [(x & h2 & h3)]. destruct h1 as [t|t u w s rest].
  - constructor. exists x. split; assumption.
  - constructor. exists u. split; [exact s|]. exact (Red1aNb.reds_nb_trans _ rest (Red1aNb.rnb_step _ _ _ _ _ h2 h3)).
Qed.

End Wit.

(** ** 2. The bridges: an IL reduction of a witness's code is a [red1a]
    reduction of the witness *)

Section Bridge.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation canon P Γ t := (canon (decls := declarations) (vtbd P #|Γ|) (trans t)).
Local Abbreviation twf P := (vtwf P).
Local Abbreviation IR P := (ILRed.ired (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))).
Local Abbreviation CR P := (ILRed.cred (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))).
Local Abbreviation IRnb P := (ILRed.ired_nb (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))).
Local Abbreviation CRnb P := (ILRed.cred_nb (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))).
Local Abbreviation rwit := (rwit (Σ := Σ) (declarations := declarations)).
Local Abbreviation rred := (rred (Σ := Σ)).
Local Abbreviation rred1 := (rred1 (Σ := Σ)).

(** A held value has a witness, convertible to the held term: the
    closure-typed term itself. *)
Theorem rwit_of_holds {P Γ v t} : holds P Γ v t ->
  exists r, rwit P Γ v r /\ ∥ ∑ B, cumulSpec0 typing Σ Γ Conv r t B ∥.
Proof.
  intros (Hc & Hw & [Hr] & _). pose proof HS as (wfΣ & hInj & _).
  pose proof Hc as (Ed & _).
  destruct (rep_c_conv wfΣ hInj Hw Hr) as [(r & B & (Hd & HL) & hr & c)].
  destruct Hr as (r0 & B0 & h & _).
  exists r. split; [|constructor; exists B; exact c].
  split; [exact Hc|]. split; [exact Hw|]. split; [|split].
  - rewrite Ed in Hd. exact Hd.
  - rewrite Ed in HL. exact HL.
  - constructor. split; [exists B; exact hr|exists r0, B0; exact h].
Qed.

Lemma rwit_typed {P Γ v r} : rwit P Γ v r -> ∥ ∑ B, typing Σ Γ r B ∥.
Proof. intros (_ & _ & _ & _ & [(hr & _)]). constructor. exact hr. Qed.

(** The closure typing of a witnessed value, at some index ([vty_*] rows). *)
Lemma rwit_vty {P Γ v r} : rwit P Γ v r ->
  ∥ ∑ r' B', ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ v r' B' ∥.
Proof. intros (_ & _ & _ & _ & [(_ & hv)]). constructor. exact hv. Qed.

Lemma rwit_twf {P Γ v r} : rwit P Γ v r -> twf P v.
Proof. intros (_ & H & _). exact H. Qed.

Lemma rwit_ctx {P Γ v r} : rwit P Γ v r -> vctx_ok declarations P Γ.
Proof. intros (H & _). exact H. Qed.

(** An IL reduction from the code of a typed term of the program, ending
    at the decoding of a well-formed value: the value has a witness, a
    [red1a]-reduct of the term. *)
Lemma rwit_ired {P Γ r B w U} : vctx_ok declarations P Γ -> typing Σ Γ r B ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans r)) ->
  twf P w -> ∥ ∑ r0 B0, ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ w r0 B0 ∥ ->
  ILLazyDecode.tdec w U -> IR P (canon P Γ r) U ->
  exists r', rwit P Γ w r' /\ ∥ reds_a Σ Γ r r' ∥.
Proof.
  intros Hc hr HL Hw [Hv] Hd HR. pose proof HS as (wfΣ & hInj & translated).
  destruct (inst_at HS P Γ Hc (typing_wf_local hr)) as [FO Emr].
  destruct (canon_ired_a wfΣ hInj translated Γ _ _ _ _ _ _ FO hr HL HR) as [[r' [-> [rr [hr' HL']]]]].
  exists r'. split; [|constructor; exact rr].
  split; [exact Hc|]. split; [exact Hw|]. split; [exact Hd|]. split; [exact HL'|]. constructor. split; [exists B; exact hr'|exact Hv].
Qed.


(** [rwit_ired] for non-block IL chains (GF-2): [ValueRepNb.canon_ired_cnb], no guard
    hypothesis on the steps; the [reds_nb] chain is the [rred]. *)
Lemma rwit_ired_nb {P Γ r B w U} : vctx_ok declarations P Γ -> typing Σ Γ r B ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans r)) ->
  twf P w -> ∥ ∑ r0 B0, ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ w r0 B0 ∥ ->
  ILLazyDecode.tdec w U -> IRnb P (canon P Γ r) U ->
  exists r', rwit P Γ w r' /\ rred Γ r r'.
Proof.
  intros Hc hr HL Hw [Hv] Hd HR. pose proof HS as (wfΣ & hInj & translated).
  destruct (inst_at HS P Γ Hc (typing_wf_local hr)) as [FO Emr].
  destruct (ValueRepNb.canon_ired_cnb wfΣ hInj translated Γ _ _ _ _ _ _ FO hr HL HR) as [[r' [-> [rr [hr' HL']]]]].
  exists r'. split; [|constructor; exact rr].
  split; [exact Hc|]. split; [exact Hw|]. split; [exact Hd|]. split; [exact HL'|]. constructor. split; [exists B; exact hr'|exact Hv].
Qed.

(** [rwit_cred1] for non-block IL steps (GF-2): [LazyReflectNb.red1_trans_nb] and
    [NormalizationNb.red1t_origin_cnb]. *)
Lemma rwit_cred1_nb {P Γ r B w U} : vctx_ok declarations P Γ -> typing Σ Γ r B ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans r)) ->
  twf P w -> ∥ ∑ r0 B0, ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ w r0 B0 ∥ ->
  ILLazyDecode.tdec w U -> clos_trans _ (CRnb P) (canon P Γ r) U ->
  exists r', rwit P Γ w r' /\ rred1 Γ r r'.
Proof.
  intros Hc hr HL Hw Hv Hd HR. pose proof HS as (wfΣ & hInj & translated).
  destruct (inst_at HS P Γ Hc (typing_wf_local hr)) as [FO Emr].
  pose proof (LazyFrontOk.front_ok_hyps _ _ _ _ _ _ _ _ _ FO) as FH.
  assert (HY : exists Y, CRnb P (canon P Γ r) Y /\ IRnb P Y U).
  { apply clos_trans_t1n in HR. destruct HR as [Y HY|Y Z HY HZ].
    - exists Y. split; [exact HY|apply Relation_Operators.rt_refl].
    - exists Y. split; [exact HY|]. apply clos_trans_t1n_iff in HZ. clear -HZ. induction HZ as [a b H|a b c _ IH1 _ IH2]; [apply Relation_Operators.rt_step; exact H|eapply Relation_Operators.rt_trans; eassumption]. }
  destruct HY as (Y & HY & HYU).
  unfold ValueOrigin.canon in HY. rewrite <- (LazyReflect.strip_tr lvl declarations _ LazyFront.strict_policy) in HY.
  destruct (LazyReflectNb.red1_trans_nb declarations (trans_local Γ) lvl _ _ _ _ _ FH LazyFront.strict_policy (trans r) Y
    (LazyFrontOk.pfrag_rfrag _ _ (pfrag_of' wfΣ translated hr)) HL HY) as (u & [step] & -> & _ & HLu).
  destruct (NormalizationNb.red1t_origin_cnb wfΣ hInj translated hr step) as (r1 & Er1 & s1 & hr1). subst u.
  rewrite LazyReflect.strip_tr in HYU.
  destruct (rwit_ired_nb Hc hr1 HLu Hw Hv Hd HYU) as (r' & Hr' & [rr]).
  exists r'. split; [exact Hr'|]. constructor. exists r1. split; [exact s1|exact rr].
Qed.

End Bridge.

(** ** 3. [whnf] *)

Section Whnf.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation canon P Γ t := (canon (decls := declarations) (vtbd P #|Γ|) (trans t)).
Local Abbreviation rwit := (rwit (Σ := Σ) (declarations := declarations)).
Local Abbreviation rred := (rred (Σ := Σ)).
Local Abbreviation rred1 := (rred1 (Σ := Σ)).

(** Forcing. *)
Lemma vwhnf'_red n P Γ v r v' : rwit P Γ v r -> vwhnf' n P v = Some v' ->
  exists r', rwit P Γ v' r' /\ rred Γ r r' /\ ILLazyInv.is_thunk v' = false.
Proof.
  intros (Hc & Hw & Hd & HL & [((B & hr) & (r0 & B0 & hv))]) E.
  unfold vwhnf', vwhnf in E.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)) eqn:Eb; [discriminate|]. injection E as <-.
  destruct (inst_at HS P Γ Hc (typing_wf_local hr)) as [FO Emr].
  destruct (ILLazySound.force_val_sound_nb _ _ _ _ _ v Hw (ILLazySound.is_bot_false _ Eb)) as (Hw' & Hnt & Hfd).
  destruct (vty_force_at HS P Γ v r0 B0 Hc (typing_wf_local hr) hv (ILLazySound.is_bot_false _ Eb)) as [(r1 & hv' & _)].
  destruct (Hfd _ Hd) as (U & HU & HRU). rewrite Emr in HRU.
  destruct (rwit_ired_nb HS Hc hr HL Hw' (sq (r1; (B0; hv'))) HU HRU) as (r' & H1 & H2).
  exists r'. split; [exact H1|]. split; [exact H2|exact (LazyEngineProofs.not_thunk _ Hnt)].
Qed.

(** **[whnf]'s answer is a reduct of its input**: the forcing. *)
Theorem whnf_red n P Γ v r v' : rwit P Γ v r -> vwhnfc n P v = Some v' ->
  exists r', rwit P Γ v' r' /\ rred Γ r r'.
Proof.
  intros Hr E. unfold vwhnfc in E.
  destruct (vwhnf'_red n P Γ v r v' Hr E) as (r1 & Hr1 & R1 & _).
  exists r1. split; [exact Hr1|exact R1].
Qed.

End Whnf.

(** ** 4. [unfold1], at the IL: the unfolding path and the strict step *)

Module UnfStrict.
Import IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv GIdx.

(** [unf]'s recursion meets no suspension on its way to the blocking
    atom.  [unf] steps a thunk by forcing it (no reduction need happen);
    every other step of its path ends in a δ step. *)
Fixpoint upath_ok (v : tvalue) : bool :=
  match v with
  | Tthunk _ _ => false
  | Taccu (TAswitch _ _ _ sc _ _) _ => upath_ok sc
  | Taccu (TAproj _ sc) _ => upath_ok sc
  | Taccu (TAfix r (Tpap _ _ true)) _ => upath_ok r
  | _ => true
  end.


(** GF-2: the non-block twin of [Ct]/[Strict]/[Tlink] ([unf_strict_nb]): the same proof at
    [cred_nb]/[ired_nb] and the [_nb] soundness theorems; every step [unf] adds is a head δ
    step or an application-argument, projection or scrutinee congruence, all non-block. *)
Section CtNb.
Variables (rd : readings) (glob : gidx -> il) (F : flags).
Local Abbreviation CT := (clos_trans il (cred_nb rd glob F)).

Lemma ct_ired_nb : forall a b c, CT a b -> ired_nb rd glob F b c -> CT a c.
Proof.
  intros a b c H1 H2. apply clos_rt_rt1n in H2. induction H2 as [|x y z s _ IH]; [exact H1|].
  apply IH. eapply t_trans; [exact H1|apply t_step; exact s].
Qed.

Lemma ired_ct_nb : forall a b c, ired_nb rd glob F a b -> CT b c -> CT a c.
Proof.
  intros a b c H1 H2. apply clos_rt_rtn1 in H1. induction H1 as [|y z s _ IH]; [exact H2|].
  apply IH. eapply t_trans; [apply t_step; exact s|exact H2].
Qed.

Lemma ct_cong_nb (C : il -> il) : (forall a b, cred_nb rd glob F a b -> cred_nb rd glob F (C a) (C b)) ->
  forall a b, CT a b -> CT (C a) (C b).
Proof. intros HC a b H. induction H as [a b H|a b c _ IH1 _ IH2]; [apply t_step, HC, H|eapply t_trans; eassumption]. Qed.

Lemma ct_mkIApps_head_nb : forall f f' args, CT f f' -> CT (mkIApps f args) (mkIApps f' args).
Proof. intros f f' args. apply (ct_cong_nb (fun x => mkIApps x args)). intros a b H. apply cred_nb_mkIApps_head, H. Qed.

End CtNb.

Section StrictNb.
Variables (rd : readings) (glob : gidx -> il) (F F' : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (bt : gtab).
Hypothesis Emr : mr_rd mr = rd.
Hypothesis Hle : ValueOrigin.flags_le Ft F.
Hypothesis HFt_r : forall t u, ired_nb (mr_rd mr) glob F' t u -> ired_nb (mr_rd mr) glob Ft t u.
Local Abbreviation twf := (ILLazyInv.twf_nb F' dA Ft mr glob).
(** NF-PERF D: the deep step (an [R]-reduct, not necessarily strict). *)
Variable (dp : tvalue -> tvalue).
Local Abbreviation unf := (ValueUnfold.unf F F' mr bt dp).
Local Abbreviation R := (ired_nb (mr_rd mr) glob F).
Local Abbreviation CT := (clos_trans il (cred_nb (mr_rd mr) glob F)).

(** The body table: a δ slot's forced value decodes to a reduct of the
    atom's BODY (so the δ step itself is in front). *)
Definition bt_strict_nb : Prop :=
  forall g, f_delta F g = true -> ValueUnfold.bget bt g <> Tbot ->
    twf (ValueUnfold.bget bt g) /\ exists u, tdec (ValueUnfold.bget bt g) u /\ ired_nb (mr_rd mr) glob Ft (glob g) u.
Hypothesis Hbt : bt_strict_nb.
Hypothesis Hdp : forall y Y, twf y -> tdec y Y -> dp y <> Tbot ->
  twf (dp y) /\ exists U, tdec (dp y) U /\ R Y U.

Lemma up_nb : forall t u, ired_nb (mr_rd mr) glob Ft t u -> R t u.
Proof. exact (ValueTypedInst.ired_nb_mono_flags (mr_rd mr) glob Ft F Hle). Qed.

Lemma rerun_force_ct_nb : forall w T, twf w -> force_val w <> Tbot ->
  (exists u, tdec w u /\ CT T u) ->
  twf (force_val w) /\ exists U, tdec (force_val w) U /\ CT T U.
Proof.
  intros w T Hw Hne (u & Hu & HT). destruct (ILLazySound.force_val_sound_nb F' dA Ft mr glob w Hw Hne) as (Hw' & _ & Hd).
  split; [exact Hw'|]. destruct (Hd u Hu) as (U & HU & HR). exists U. split; [exact HU|].
  exact (ct_ired_nb _ _ _ _ _ _ HT (up_nb _ _ HR)).
Qed.

Theorem unf_strict_nb : forall n G v X w, ILLazyInv.gtab_ok_nb F' dA Ft mr glob G -> twf v -> upath_ok v = true ->
  tdec v X -> unf n G v = Some w -> w <> Tbot ->
  twf w /\ exists U, tdec w U /\ CT X U.
Proof.
  intros n G v X w HG. revert v X w. fix IH 1. intros v X w Hw Hp Hd E Hne.
  destruct v as [t rho|f args skip|mfix rho i|[[og p] e] th|r np bt0 prho fs|na vA vB|a args|];
    cbn [ValueUnfold.unf] in E; try discriminate.
  - inversion Hw as [| | | | | |a' args' Ha Hargs]; subst.
    inversion Hd as [| | | | | | |a' args' ta ts Hda Hts]; subst.
    destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; try discriminate.
    + (* δ *)
      destruct (f_delta F g) eqn:Ed; [|discriminate]. injection E as <-.
      inversion Hda; subst.
      assert (Hw0 : ValueUnfold.bget bt g <> Tbot).
      { intros E0. apply Hne. rewrite E0, (ILLazySound.apply_bot F' mr). reflexivity. }
      destruct (Hbt g Ed Hw0) as (Hw0w & u0 & Hu0 & Hr0).
      pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
      destruct (ILLazySound.apply_sound_nb F' dA Ft mr glob HFt_r n G _ args HG Hw0w Hargs Hne1) as [Hw1 Hd1].
      apply rerun_force_ct_nb; [exact Hw1|exact Hne|].
      destruct (Hd1 u0 ts Hu0 Hts) as (u1 & Hu1 & Hr1). exists u1. split; [exact Hu1|].
      apply (ct_ired_nb _ _ _ _ _ _ (ct_mkIApps_head_nb _ _ _ _ _ _ (t_step _ _ _ _ (crn_head _ _ _ _ _ (ih_delta _ _ _ g Ed) eq_refl)))).
      eapply ired_nb_trans; [apply ired_nb_mkIApps_head; exact (up_nb _ _ Hr0)|exact (up_nb _ _ Hr1)].
    + (* a fixpoint blocked on its recursive argument *)
      destruct fp as [| f pre [|] | | | | | |]; try discriminate.
      cbn [upath_ok] in Hp.
      destruct (ValueUnfold.unf F F' mr bt dp n G r) as [r'|] eqn:Er; [|discriminate].
      destruct (is_bot r') eqn:Eb; [injection E as <-; contradiction|].
      destruct (is_bot (dp r')) eqn:Eb2; [injection E as <-; contradiction|]. injection E as <-.
      inversion Ha as [| | | |r0 mfix rho i pre0 d Hr Hfn Hpre Ed Hlen Hst| | |]; subst.
      inversion Hda as [| | | |r0 fp0 tr tfp Hdr Hdfp| | |]; subst.
      inversion Hdfp as [|f0 pre1 skip0 tf tpre Hdf Hdpre| | | | | |]; subst.
      destruct (IH r tr r' Hr Hp Hdr Er (ILLazySound.is_bot_false _ Eb)) as (Hr' & U' & HU' & HrU').
      destruct (Hdp r' U' Hr' HU' (ILLazySound.is_bot_false _ Eb2)) as (Hx2 & U2 & HU2 & HUU2).
      pose proof (ct_ired_nb _ _ _ _ _ _ HrU' HUU2) as HrU2. clear Hr' HU' HrU' HUU2 U'.
      set (x2 := dp r') in *. clearbody x2. clear dependent r'.
      rename x2 into r', U2 into U', Hx2 into Hr', HU2 into HU', HrU2 into HrU'.
      pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
      assert (Hall : Forall twf (pre ++ r' :: args)) by (apply List.Forall_app; split; [exact Hpre|constructor; assumption]).
      destruct (ILLazySound.apply_sound_nb F' dA Ft mr glob HFt_r n G _ _ HG Hfn Hall Hne1) as [Hw1 Hd1].
      apply rerun_force_ct_nb; [exact Hw1|exact Hne|].
      destruct (Hd1 tf (tpre ++ U' :: ts) Hdf (tdecs_app _ _ _ _ Hdpre (tds_cons _ _ _ _ HU' Hts))) as (u1 & Hu1 & Hr1).
      exists u1. split; [exact Hu1|]. rewrite mkIApps_app in Hr1. cbn [mkIApps] in Hr1.
      refine (ct_ired_nb _ _ _ _ _ _ _ (up_nb _ _ Hr1)).
      apply ct_mkIApps_head_nb. apply (ct_cong_nb _ _ _ (fun x => Iapp (mkIApps tf tpre) x)); [|exact HrU'].
      intros a b H. apply crn_app_r, H.
    + (* a projection *)
      cbn [upath_ok] in Hp.
      destruct (ValueUnfold.unf F F' mr bt dp n G sc) as [sc'|] eqn:Esc; [|discriminate].
      destruct (is_bot sc') eqn:Eb; [injection E as <-; contradiction|].
      destruct (is_bot (dp sc')) eqn:Eb2; [injection E as <-; contradiction|]. injection E as <-.
      inversion Ha as [| | | | |p0 sc0 Hsc Hnt Hpf| |]; subst.
      inversion Hda as [| | | | |p0 sc0 tsc Hdsc| |]; subst.
      destruct (IH sc tsc sc' Hsc Hp Hdsc Esc (ILLazySound.is_bot_false _ Eb)) as (Hsc' & U' & HU' & HrU').
      destruct (Hdp sc' U' Hsc' HU' (ILLazySound.is_bot_false _ Eb2)) as (Hx2 & U2 & HU2 & HUU2).
      pose proof (ct_ired_nb _ _ _ _ _ _ HrU' HUU2) as HrU2. clear Hsc' HU' HrU' HUU2 U'.
      set (x2 := dp sc') in *. clearbody x2. clear dependent sc'.
      rename x2 into sc', U2 into U', Hx2 into Hsc', HU2 into HU', HrU2 into HrU'.
      pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
      destruct (ILLazySound.eval_sound_nb F' dA Ft mr glob HFt_r n G (Iproj p (Irel 0)) [sc'] args HG
        (Forall_cons _ Hsc' (Forall_nil _)) Hargs eq_refl eq_refl Hne1) as [Hw1 Hd1].
      apply rerun_force_ct_nb; [exact Hw1|exact Hne|].
      destruct (Hd1 [U'] ts (tds_cons _ _ _ _ HU' tds_nil) Hts) as (u1 & Hu1 & Hr1).
      exists u1. split; [exact Hu1|]. unfold dsubst in Hr1. cbn [strip isubst Nat.leb Nat.sub nth_error] in Hr1.
      refine (ct_ired_nb _ _ _ _ _ _ _ (up_nb _ _ Hr1)).
      apply ct_mkIApps_head_nb. apply (ct_cong_nb _ _ _ (fun x => Iproj p x)); [|exact HrU'].
      intros a b H. apply crn_proj, H.
    + (* a match *)
      cbn [upath_ok] in Hp.
      destruct (ValueUnfold.unf F F' mr bt dp n G sc) as [sc'|] eqn:Esc; [|discriminate].
      destruct (is_bot sc') eqn:Eb; [injection E as <-; contradiction|].
      destruct (is_bot (dp sc')) eqn:Eb2; [injection E as <-; contradiction|]. injection E as <-.
      inversion Ha as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 Hsc Hnt Hio Henv Hcl Hfx|]; subst.
      inversion Hda as [| | | | | |ci0 pars0 pr0 sc0 brs0 env0 tsc es Hdsc Hes Hcl'|]; subst.
      destruct (IH sc tsc sc' Hsc Hp Hdsc Esc (ILLazySound.is_bot_false _ Eb)) as (Hsc' & U' & HU' & HrU').
      destruct (Hdp sc' U' Hsc' HU' (ILLazySound.is_bot_false _ Eb2)) as (Hx2 & U2 & HU2 & HUU2).
      pose proof (ct_ired_nb _ _ _ _ _ _ HrU' HUU2) as HrU2. clear Hsc' HU' HrU' HUU2 U'.
      set (x2 := dp sc') in *. clearbody x2. clear dependent sc'.
      rename x2 into sc', U2 into U', Hx2 into Hsc', HU2 into HU', HrU2 into HrU'.
      pose proof (ILLazySound.force_val_bot _ Hne) as Hne1.
      assert (Henv' : Forall twf (env ++ [sc'])) by (apply List.Forall_app; split; [exact Henv|constructor; [exact Hsc'|constructor]]).
      assert (Hc1 : iclosed (length (env ++ [sc'])) (Icase ci pars pr (Irel (length env)) brs) = true).
      { rewrite length_app, Nat.add_comm. apply ValueUnfold.iclosed_switch_snoc. exact Hcl. }
      assert (Hf1 : ifix_ok (Icase ci pars pr (Irel (length env)) brs) = true).
      { rewrite ILLazySound.ifix_ok_case_scr, Hfx. reflexivity. }
      destruct (ILLazySound.eval_sound_nb F' dA Ft mr glob HFt_r n G _ _ args HG Henv' Hargs Hc1 Hf1 Hne1) as [Hw1 Hd1].
      apply rerun_force_ct_nb; [exact Hw1|exact Hne|].
      destruct (Hd1 (es ++ [U']) ts (tdecs_app _ _ _ _ Hes (tds_cons _ _ _ _ HU' tds_nil)) Hts) as (u1 & Hu1 & Hr1).
      exists u1. split; [exact Hu1|].
      rewrite (tdecs_length _ _ Hes), ValueUnfold.dsubst_switch_snoc in Hr1.
      2:{ exact (tdecs_closed _ _ Hes). }
      2:{ exact (tdec_closed _ _ HU'). }
      2:{ rewrite <- (tdecs_length _ _ Hes). exact Hcl. }
      refine (ct_ired_nb _ _ _ _ _ _ _ (up_nb _ _ Hr1)).
      apply ct_mkIApps_head_nb. unfold switch_term.
      apply (ct_cong_nb _ _ _ (fun x => Icase _ _ _ x _)); [|exact HrU'].
      intros a b H. apply crn_case_scr, H.
Qed.

End StrictNb.

(** The δ-on link table is strict: a δ slot is the thunk of the atom's
    code, whose forcing is a reduct of the code ([whnf_sound]), the
    atom's body ([fo_gcode_ok]). *)
Section TlinkNb.
Variables (F : flags) (dA : gidx -> bool) (Ft : flags) (mr : mreadings) (glob : gidx -> il).
Hypothesis HFt_d : forall g, f_delta F g = true -> f_delta Ft g = true.
Hypothesis HFt_r : forall t u, ired_nb (mr_rd mr) glob F t u -> ired_nb (mr_rd mr) glob Ft t u.
Hypothesis HdA : forall g, f_delta F g = false -> dA g = false.
Local Abbreviation gtab_ok := (ILLazyInv.gtab_ok_nb F dA Ft mr glob).

Definition gstrict_nb (G : gtab) : Prop :=
  forall g s, gget G g = Some s -> f_delta F g = true -> force_val s <> Tbot ->
    exists u, tdec (force_val s) u /\ ired_nb (mr_rd mr) glob Ft (glob g) u.

Theorem tlink_strict_nb : forall gcode ng mfuel,
  (forall g, gidx_to_nat g < ng -> f_delta F g = true ->
     strip (gcode g) = glob g /\ iscoped (gidx_of_nat ng) 0 (gcode g) = true) ->
  gstrict_nb (tlink F mr gr_none hk_none gcode ng mfuel).
Proof.
  intros gcode ng mfuel Hcode. unfold tlink.
  assert (Hgen : forall l G, gtab_ok G -> gstrict_nb G -> (forall g, In g l -> gidx_to_nat g < ng) ->
            gtab_ok (fold_left (fun G g => gset G g (tlink_slot F mr gr_none hk_none gcode mfuel G g)) l G) /\
            gstrict_nb (fold_left (fun G g => gset G g (tlink_slot F mr gr_none hk_none gcode mfuel G g)) l G)).
  { induction l as [|g l IH]; intros G HG HSG Hl; cbn [fold_left]; [split; assumption|].
    apply IH; [| |intros g' Hg'; apply Hl; right; exact Hg'].
    - split; [intros g' v Eg|intros g' _ Ed; exact (HdA g' Ed)]. rewrite gget_gset in Eg.
      destruct (Nat.eqb_spec (gidx_to_nat g) (gidx_to_nat g')) as [<-%gidx_to_nat_inj|Hne].
      + injection Eg as <-. apply (ILLazySound.tlink_slot_ok_nb F dA Ft mr glob HFt_d HFt_r HdA gcode ng);
          [exact HG|apply Hl; left; reflexivity|].
        apply Hcode. apply Hl. left. reflexivity.
      + exact (proj1 HG g' v Eg).
    - intros g' s Eg Ed Hne. rewrite gget_gset in Eg.
      destruct (Nat.eqb_spec (gidx_to_nat g) (gidx_to_nat g')) as [<-%gidx_to_nat_inj|Hne'].
      + injection Eg as <-. unfold tlink_slot in Hne |- *. rewrite Ed in Hne |- *.
        cbn [force_val] in Hne |- *. rewrite Thunk.Thunk.force_delay in Hne |- *.
        destruct (Hcode g (Hl g (or_introl eq_refl)) Ed) as [Hstrip Hsc]. unfold iscoped in Hsc.
        apply andb_prop in Hsc as [Hsc _]. apply andb_prop in Hsc as [Hc Hf].
        destruct (ILLazySound.whnf_sound_nb F dA Ft mr glob HFt_r (pred mfuel) G (gcode g) [] HG (Forall_nil _) Hc Hf Hne)
          as (_ & _ & Hd).
        destruct (Hd [] tds_nil) as (u & Hu & Hr). exists u. split; [exact Hu|].
        unfold dsubst in Hr. rewrite isubst_nil, Hstrip in Hr. exact Hr.
      + exact (HSG g' s Eg Ed Hne). }
  apply Hgen.
  - split; [intros g v Eg; rewrite gget_leaf in Eg; discriminate|intros g _ Ed; exact (HdA g Ed)].
  - intros g s Eg. rewrite gget_leaf in Eg. discriminate.
  - intros g Hg. rewrite gidx_seq_spec in Hg. apply in_map_iff in Hg as (k & <- & Hk).
    apply in_seq in Hk. rewrite gidx_to_of. lia.
Qed.

End TlinkNb.

End UnfStrict.

(** ** 5. [unfold1] on witnesses *)

Section Unfold1.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation rwit := (rwit (Σ := Σ) (declarations := declarations)).
Local Abbreviation rred := (rred (Σ := Σ)).
Local Abbreviation rred1 := (rred1 (Σ := Σ)).
Local Abbreviation twf P := (vtwf P).


(** GF-2: [gon_strict] at [ired_nb]. *)
Lemma gon_strict_nb P : LazyEngine.reduce_front (vp_fuel P) (vp_decls P) (vp_ctx P) (vp_goal P) = Some (vp_P P) ->
  forall g, ILRed.f_delta (LazyFront.lp_F (vp_P P)) g = true -> ValueUnfold.bget (vp_Gon P) g <> ILLazyMachine.Tbot ->
    ILLazyInv.twf_nb (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
      (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) (ValueUnfold.bget (vp_Gon P) g) /\
    exists u, ILLazyDecode.tdec (ValueUnfold.bget (vp_Gon P) g) u /\
      ILRed.ired_nb (ILMachine.mr_rd (LazyFront.lp_mr (vp_P P))) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))
        (LazyFront.lp_glob (vp_P P) g) u.
Proof.
  intros Er g Ed Hne. pose proof (f_gon P Er) as HG.
  unfold ValueUnfold.bget in *. destruct (ILLazyMachine.gget (vp_Gon P) g) as [s|] eqn:Eg; [|contradiction].
  destruct (proj1 HG g s Eg) as [Hw _].
  destruct (ILLazySound.force_val_sound_nb _ _ _ _ _ s Hw Hne) as (Hw' & _ & _).
  split; [exact Hw'|].
  assert (HT : UnfStrict.gstrict_nb (LazyFront.lp_F (vp_P P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P))
                 (LazyFront.lp_glob (vp_P P)) (vp_Gon P)).
  { rewrite (vp_Gon_eq P). apply (UnfStrict.tlink_strict_nb _ (ILRed.f_delta (vF P)));
      [exact (fun g h => h)|exact (fun t u h => h)|exact (vF_dA P)|].
    intros g' _ Hd. exact (LazyFrontFacts.fo_gcode_ok _ _ _ _ (f_FF P Er) g' Hd). }
  exact (HT g s Eg Ed Hne).
Qed.


(** GF-2: [vunf_strict] at [cred_nb] ([UnfStrict.unf_strict_nb]). *)
Lemma vunf_strict_nb dp P n v X w :
  LazyEngine.reduce_front (vp_fuel P) (vp_decls P) (vp_ctx P) (vp_goal P) = Some (vp_P P) -> dp_snd_nb P dp ->
  twf P v -> UnfStrict.upath_ok v = true ->
  ILLazyDecode.tdec v X -> vunf dp n P v = Some w -> w <> ILLazyMachine.Tbot ->
  ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) w /\ exists U, ILLazyDecode.tdec w U /\
    clos_trans _ (ILRed.cred_nb (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P))) X U.
Proof.
  intros Er Hdp Hw Hp Hd E Hne. pose proof (f_gon P Er) as HG.
  assert (Hw' : ILLazyInv.twf_nb (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
                  (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) v).
  { exact (ValueOrigin.ktwf_flags _ _ _ _ _ _ _ (vF_nd P) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) v Hw). }
  assert (Hdp' : forall y Y, ILLazyInv.twf_nb (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
                  (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) y -> ILLazyDecode.tdec y Y -> dp y <> ILLazyMachine.Tbot ->
    ILLazyInv.twf_nb (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
                  (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) (dp y) /\
    exists U, ILLazyDecode.tdec (dp y) U /\ ILRed.ired_nb (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) Y U).
  { intros y Y Hy HY Hny.
    destruct (Hdp y Y (ValueOrigin.ktwf_flags _ _ _ _ _ _ _ (eq_sym (vF_nd P)) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) y Hy) HY Hny) as (Hy2 & HU).
    split; [|exact HU]. exact (ValueOrigin.ktwf_flags _ _ _ _ _ _ _ (vF_nd P) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) _ Hy2). }
  rewrite <- (f_mr P Er) in Hdp'.
  destruct (UnfStrict.unf_strict_nb (LazyFront.lp_glob (vp_P P))
    (LazyFront.lp_F (vp_P P)) (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
    (LazyFront.lp_mr (vp_P P)) (vp_Gon P) (flags_le_refl _) (fun t u h => h) dp
    (gon_strict_nb P Er) Hdp' n (vp_Gon P) v X w HG Hw' Hp Hd E Hne) as (Hw1 & U & HU & HR).
  split.
  - exact (ValueOrigin.ktwf_flags _ _ _ _ _ _ _ (eq_sym (vF_nd P)) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) w Hw1).
  - exists U. split; [exact HU|]. rewrite <- (f_mr P Er). exact HR.
Qed.

Lemma vunf_red dp n P Γ v r w : VGTypedUnfold.dp_vty (Σ := Σ) P Γ dp -> dp_snd_nb P dp ->
  rwit P Γ v r -> vunf dp n P v = Some w -> ILLazyMachine.is_bot w = false ->
  exists r', rwit P Γ w r' /\ rred Γ r r'.
Proof.
  intros Hdpv Hdps (Hc & Hw & Hd & HL & [((B & hr) & (r0 & B0 & hv))]) Eu Eb. pose proof Hc as (_ & Er & _).
  pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
  destruct (vunf_sound_nb dp P n v _ w Er Hdps Hw Hd Eu Hne) as (_ & U & HdU & HRU).
  destruct (VGUnfold1.vunf_vty HS dp n P Γ v r0 B0 w Hc (typing_wf_local hr) Hdpv Hdps Hw hv Eu Hne) as (Hw1 & [(r1 & hv1 & _)]).
  exact (rwit_ired_nb HS Hc hr HL Hw1 (sq (r1; (B0; hv1))) HdU HRU).
Qed.

Lemma vunf_red1 dp n P Γ v r w : VGTypedUnfold.dp_vty (Σ := Σ) P Γ dp -> dp_snd_nb P dp ->
  rwit P Γ v r -> UnfStrict.upath_ok v = true ->
  vunf dp n P v = Some w -> ILLazyMachine.is_bot w = false ->
  exists r', rwit P Γ w r' /\ rred1 Γ r r'.
Proof.
  intros Hdpv Hdps (Hc & Hw & Hd & HL & [((B & hr) & (r0 & B0 & hv))]) Hp Eu Eb. pose proof Hc as (Ed & Er & _).
  pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
  destruct (vunf_strict_nb dp P n v _ w Er Hdps Hw Hp Hd Eu Hne) as (_ & U & HdU & HRU).
  destruct (VGUnfold1.vunf_vty HS dp n P Γ v r0 B0 w Hc (typing_wf_local hr) Hdpv Hdps Hw hv Eu Hne) as (Hw1 & [(r1 & hv1 & _)]).
  exact (rwit_cred1_nb HS Hc hr HL Hw1 (sq (r1; (B0; hv1))) HdU HRU).
Qed.

Lemma vul_red P Γ : forall k n v r v', rwit P Γ v r -> vul k n P v = Some v' ->
  exists r', rwit P Γ v' r' /\ rred Γ r r'.
Proof.
  induction k as [|k IH]; intros n v r v' Hr E; cbn [vul] in E; [discriminate|].
  pose proof Hr as (Hc & _ & _ & _ & [((B & hr) & _)]).
  pose proof (vdeep_vty HS k n P Γ Hc (typing_wf_local hr)) as Hdpv. pose proof (vdeep_sound_nb P k n (proj1 (proj2 Hc))) as Hdps.
  unfold vdeep in Hdpv, Hdps.
  destruct (vunf (vskip P (fun x => ValueUnfold.vdp (vul k n P x))) n P v) as [w|] eqn:Eu.
  - destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|].
    destruct (vunf_red _ n P Γ v r w Hdpv Hdps Hr Eu Eb) as (r1 & Hr1 & R1).
    destruct (IH n w r1 v' Hr1 E) as (r' & Hr' & R2).
    exists r'. split; [exact Hr'|exact (rred_trans _ _ _ _ R1 R2)].
  - destruct (vwhnfc n P v) as [w'|] eqn:Ew; [|discriminate].
    destruct (whnf_red HS n P Γ v r w' Hr Ew) as (r1 & Hr1 & R1).
    destruct (vunf (vskip P (fun x => ValueUnfold.vdp (vul k n P x))) n P w') as [w2|] eqn:Eu2.
    + destruct (ILLazyMachine.is_bot w2) eqn:Eb; [discriminate|].
      destruct (vunf_red _ n P Γ w' r1 w2 Hdpv Hdps Hr1 Eu2 Eb) as (r2 & Hr2 & R2).
      destruct (IH n w2 r2 v' Hr2 E) as (r' & Hr' & R3).
      exists r'. split; [exact Hr'|exact (rred_trans _ _ _ _ R1 (rred_trans _ _ _ _ R2 R3))].
    + destruct (vexit_ok P w'); [|discriminate]. injection E as <-.
      exists r1. split; [exact Hr1|exact R1].
Qed.

Lemma vul_d_red P Γ : forall k v r v', rwit P Γ v r -> VGTree.vul_d k P v = Some v' ->
  exists r', rwit P Γ v' r' /\ rred Γ r r'.
Proof.
  induction k as [|k IH]; intros v r v' Hr E; cbn [VGTree.vul_d] in E; [discriminate|].
  pose proof Hr as (Hc & _ & _ & _ & [((B & hr) & _)]).
  pose proof (VGUnfold1D.vdeep_d_vty HS k P Γ Hc (typing_wf_local hr)) as Hdpv. pose proof (VGUnfold1D.vdeep_d_sound_nb P k (proj1 (proj2 Hc))) as Hdps.
  unfold VGTree.vdeep_d in Hdpv, Hdps.
  destruct (vunf (vskip P (fun x => ValueUnfold.vdp (VGTree.vul_d k P x))) (S k) P v) as [w|] eqn:Eu.
  - destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|].
    destruct (vunf_red _ (S k) P Γ v r w Hdpv Hdps Hr Eu Eb) as (r1 & Hr1 & R1).
    destruct (IH w r1 v' Hr1 E) as (r' & Hr' & R2).
    exists r'. split; [exact Hr'|exact (rred_trans _ _ _ _ R1 R2)].
  - destruct (vwhnfc k P v) as [w'|] eqn:Ew; [|discriminate].
    destruct (whnf_red HS k P Γ v r w' Hr Ew) as (r1 & Hr1 & R1).
    destruct (vunf (vskip P (fun x => ValueUnfold.vdp (VGTree.vul_d k P x))) (S k) P w') as [w2|] eqn:Eu2.
    + destruct (ILLazyMachine.is_bot w2) eqn:Eb; [discriminate|].
      destruct (vunf_red _ (S k) P Γ w' r1 w2 Hdpv Hdps Hr1 Eu2 Eb) as (r2 & Hr2 & R2).
      destruct (IH w2 r2 v' Hr2 E) as (r' & Hr' & R3).
      exists r'. split; [exact Hr'|exact (rred_trans _ _ _ _ R1 (rred_trans _ _ _ _ R2 R3))].
    + destruct (vexit_ok P w'); [|discriminate]. injection E as <-.
      exists r1. split; [exact Hr1|exact R1].
Qed.

(** **[unfold1]'s answer is a reduct of its input** (lazy instance, the
    fuelled [vunfold1] and the diagonal [vunfold1_d] of the fuel-free
    tree), strictly when [unf]'s path meets no suspension. *)
Theorem vunfold1_red n P Γ v r v' : rwit P Γ v r -> vunfold1 n P v = Some (Some v') ->
  exists r', rwit P Γ v' r' /\ rred Γ r r'.
Proof.
  intros Hr E.
  pose proof Hr as (Hc & _ & _ & _ & [((B & hr) & _)]).
 destruct (vunfold1_some n P v v' E) as (w & Eu & Eb & Ew).
  destruct (vunf_red _ n P Γ v r w (vdeep_vty HS n n P Γ Hc (typing_wf_local hr)) (vdeep_sound_nb P n n (proj1 (proj2 Hc))) Hr Eu Eb) as (r1 & Hr1 & R1).
  destruct (vul_red P Γ n n w r1 v' Hr1 Ew) as (r' & Hr' & R2).
  exists r'. split; [exact Hr'|exact (rred_trans _ _ _ _ R1 R2)].
Qed.

Theorem vunfold1_red1 n P Γ v r v' : rwit P Γ v r -> UnfStrict.upath_ok v = true ->
  vunfold1 n P v = Some (Some v') ->
  exists r', rwit P Γ v' r' /\ rred1 Γ r r'.
Proof.
  intros Hr Hp E.
  pose proof Hr as (Hc & _ & _ & _ & [((B & hr) & _)]).
 destruct (vunfold1_some n P v v' E) as (w & Eu & Eb & Ew).
  destruct (vunf_red1 _ n P Γ v r w (vdeep_vty HS n n P Γ Hc (typing_wf_local hr)) (vdeep_sound_nb P n n (proj1 (proj2 Hc))) Hr Hp Eu Eb) as (r1 & Hr1 & R1).
  destruct (vul_red P Γ n n w r1 v' Hr1 Ew) as (r' & Hr' & R2).
  exists r'. split; [exact Hr'|exact (rred1_rred_l _ _ _ _ R1 R2)].
Qed.

Lemma vunfold1_d_some n P v v' : VGTree.vunfold1_d n P v = Some (Some v') ->
  exists k w, n = S k /\ vunf (VGTree.vdeep_d k P) (S k) P v = Some w /\ ILLazyMachine.is_bot w = false /\ VGTree.vul_d k P w = Some v'.
Proof.
  intros H. destruct n as [|k]; [discriminate H|]. cbn [VGTree.vunfold1_d] in H.
  destruct (vunf (VGTree.vdeep_d k P) (S k) P v) as [w|] eqn:Eu; [|discriminate H].
  destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate H|].
  destruct (VGTree.vul_d k P w) as [w'|] eqn:E; [|discriminate H].
  injection H as <-. exists k, w. split; [reflexivity|]. split; [exact Eu|]. split; [exact Eb|exact E].
Qed.

Theorem vunfold1_d_red n P Γ v r v' : rwit P Γ v r -> VGTree.vunfold1_d n P v = Some (Some v') ->
  exists r', rwit P Γ v' r' /\ rred Γ r r'.
Proof.
  intros Hr E.
  pose proof Hr as (Hc & _ & _ & _ & [((B & hr) & _)]).
 destruct (vunfold1_d_some n P v v' E) as (k & w & -> & Eu & Eb & Ew).
  destruct (vunf_red _ (S k) P Γ v r w (VGUnfold1D.vdeep_d_vty HS k P Γ Hc (typing_wf_local hr)) (VGUnfold1D.vdeep_d_sound_nb P k (proj1 (proj2 Hc))) Hr Eu Eb) as (r1 & Hr1 & R1).
  destruct (vul_d_red P Γ k w r1 v' Hr1 Ew) as (r' & Hr' & R2).
  exists r'. split; [exact Hr'|exact (rred_trans _ _ _ _ R1 R2)].
Qed.

Theorem vunfold1_d_red1 n P Γ v r v' : rwit P Γ v r -> UnfStrict.upath_ok v = true ->
  VGTree.vunfold1_d n P v = Some (Some v') ->
  exists r', rwit P Γ v' r' /\ rred1 Γ r r'.
Proof.
  intros Hr Hp E.
  pose proof Hr as (Hc & _ & _ & _ & [((B & hr) & _)]).
 destruct (vunfold1_d_some n P v v' E) as (k & w & -> & Eu & Eb & Ew).
  destruct (vunf_red1 _ (S k) P Γ v r w (VGUnfold1D.vdeep_d_vty HS k P Γ Hc (typing_wf_local hr)) (VGUnfold1D.vdeep_d_sound_nb P k (proj1 (proj2 Hc))) Hr Hp Eu Eb) as (r1 & Hr1 & R1).
  destruct (vul_d_red P Γ k w r1 v' Hr1 Ew) as (r' & Hr' & R2).
  exists r'. split; [exact Hr'|exact (rred1_rred_l _ _ _ _ R1 R2)].
Qed.

End Unfold1.

(** ** 6. [unfold1]'s answer is settled; flex views have suspension-free paths *)

Lemma vunf_none_all dp dp' n m P v : vunf dp n P v = None -> vunf dp' m P v = None.
Proof. exact (VGUnfold1.vunf_none_any dp dp' n m P v). Qed.

Lemma vul_exit k n P v v' : vul k n P v = Some v' -> forall dp m, vunf dp m P v' = None.
Proof.
  induction k as [|k IH] in v |- *; intros E dp' m; cbn [vul] in E; [discriminate|]. cbv zeta in E.
  destruct (vunf _ n P v) as [w|] eqn:Eu.
  - destruct (ILLazyMachine.is_bot w); [discriminate|exact (IH w E dp' m)].
  - destruct (vwhnfc n P v) as [w'|]; [|discriminate].
    destruct (vunf _ n P w') as [w2|] eqn:Eu2.
    + destruct (ILLazyMachine.is_bot w2); [discriminate|exact (IH w2 E dp' m)].
    + destruct (vexit_ok P w'); [|discriminate]. injection E as <-. exact (vunf_none_all _ dp' n m P w' Eu2).
Qed.

Lemma vul_d_exit k P v v' : VGTree.vul_d k P v = Some v' -> forall dp m, vunf dp m P v' = None.
Proof.
  induction k as [|k IH] in v |- *; intros E dp' m; cbn [VGTree.vul_d] in E; [discriminate|].
  destruct (vunf _ (S k) P v) as [w|] eqn:Eu.
  - destruct (ILLazyMachine.is_bot w); [discriminate|exact (IH w E dp' m)].
  - destruct (vwhnfc k P v) as [w'|]; [|discriminate].
    destruct (vunf _ (S k) P w') as [w2|] eqn:Eu2.
    + destruct (ILLazyMachine.is_bot w2); [discriminate|exact (IH w2 E dp' m)].
    + destruct (vexit_ok P w'); [|discriminate]. injection E as <-. exact (vunf_none_all _ dp' (S k) m P w' Eu2).
Qed.

(** After one answering [unfold1], the next one declines, at every fuel:
    the lazy [unfold1] already goes to the full weak head (WP-V6a,
    variant β), so the driver's δ loop ([vreduce]) answers at most once
    [Some (Some _)] in a row on the same value. *)
Theorem vunfold1_settled n P v v' : vunfold1 n P v = Some (Some v') -> forall m, vunfold1 m P v' = Some None.
Proof.
  intros E m. destruct (vunfold1_some n P v v' E) as (w & _ & _ & Ew).
  unfold vunfold1. rewrite (vul_exit n n P w v' Ew _ m). reflexivity.
Qed.

Theorem vunfold1_d_settled n P v v' : VGTree.vunfold1_d n P v = Some (Some v') ->
  forall m, VGTree.vunfold1_d (S m) P v' = Some None.
Proof.
  intros E m. destruct (vunfold1_d_some n P v v' E) as (k & w & _ & _ & _ & Ew).
  cbn [VGTree.vunfold1_d]. rewrite (vul_d_exit k P w v' Ew _ (S m)). reflexivity.
Qed.

(** A value whose view has a flex head ([HConst]/[HLevel], the driver's
    [vflex]) has a suspension-free [unf] path: the view follows exactly
    the positions [unf] follows, and stops (with a rigid head) at a
    suspension, at a fixpoint blocked on an irrelevant argument, and at a
    frozen case. *)
Definition flex_vhead {V} (h : ValueSpec.vhead V) : bool :=
  match h with ValueSpec.HConst _ _ | ValueSpec.HLevel _ => true | _ => false end.

Theorem upath_view P : forall w acc, flex_vhead (fst (VGView.vspine P w acc)) = true -> UnfStrict.upath_ok w = true.
Proof.
  fix IH 1. intros w acc H.
  destruct w as [t rho|f args skip|mfix rho i|[[og p] e] th|r np bt prho fs|na vA vB|a args|]; try reflexivity.
  - cbn in H. discriminate H.
  - destruct a as [g|r|v0|na d A b env|r fp|p sc|ci pars pr sc brs env|v0]; try reflexivity.
    + destruct fp as [| f pre [|] | | | | | |]; try reflexivity.
      cbn [UnfStrict.upath_ok]. cbn [VGView.vspine] in H.
      destruct f as [| | mfix rho i | | | | |];
        try exact (IH r _ H).
      destruct (ILRed.fix_rel_ok mfix i); [exact (IH r _ H)|cbn in H; discriminate H].
    + cbn [UnfStrict.upath_ok]. cbn [VGView.vspine] in H. exact (IH sc _ H).
    + cbn [UnfStrict.upath_ok]. cbn [VGView.vspine] in H.
      destruct (VGView.frozen P ci).
      * exfalso. unfold VGView.case_head in H. destruct (VGView.case_frame _ _ _ _ _ _); cbn in H; discriminate H.
      * exact (IH sc _ H).
Qed.

Corollary upath_vview P w : flex_vhead (fst (VGView.vview P w)) = true -> UnfStrict.upath_ok w = true.
Proof. exact (upath_view P w []). Qed.

(** ** 7. [apply] *)

(** ** 4a. The coupling on demand (plan amendment A2)

    [rwit] is decoupled: its [vty] half's index [r'] is unrelated to [r].
    Under [hNorm] the coupling is derivable, off the guard path (no IL chain is
    reflected): [v]'s decoding is at once [canon r] (the witness) and [tsd r']
    ([ValueTyped.vty_tdec]), so the two agree ([TdecDet.tdec_det]); [canon_back] on
    both sides gives [trans r = trans r'], and [r'] is convertible to [rb h]
    ([holds_of_vty_full]); hence [r] and [rb h] are convertible
    ([template_erasure_reducts_coherent], as [ValueTreeDomain.wit_conv]). *)

Section Couple.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.
Local Abbreviation rwit := (rwit (Σ := Σ) (declarations := declarations)).

Theorem rwit_couple {P Γ v r} : rwit P Γ v r ->
  ∥ ∑ r' B' (h : ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ v r' B'),
      typing Σ Γ (ValueTypedReadback.rb h) B' ×
      cumulSpec0 typing Σ Γ Conv r' (ValueTypedReadback.rb h) B' ×
      (forall B, typing Σ Γ r B -> typing Σ Γ (ValueTypedReadback.rb h) B ×
         cumulSpec0 typing Σ Γ Conv r (ValueTypedReadback.rb h) B) ∥.
Proof.
  intros (Hc & Hw & Hd & HL & [((B0 & hr) & (r' & B' & h))]).
  pose proof HS as (wfΣ & hInj & translated). pose proof Hc as (Ed & _).
  pose proof (typing_wf_local hr) as wfΓ.
  destruct (inst_at0 HS P Γ Hc wfΓ) as [FO Emr].
  pose proof (hr' := ValueTyped.vty_typing wfΣ hInj h).
  pose proof (HL' := ValueTyped.vty_leaves h). rewrite Ed in HL'.
  pose proof (Ec := TdecDet.tdec_det _ _ _ Hd (ValueTyped.vty_tdec wfΣ h)).
  unfold ValueTyped.tsd in Ec. rewrite Ed in Ec.
  assert (Et : trans r = trans r').
  { rewrite <- (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr HL),
      <- (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr' HL').
    f_equal. exact Ec. }
  destruct (holds_of_vty_full HS P Γ v r' B' Hc wfΓ Hw h) as [(_ & c' & _ & hrb & _)].
  set (t := ValueTypedReadback.rb h) in *.
  destruct (TemplateConversionSplitNeutrals.TemplateConversionShortcutSoundness.template_erasure_reducts_coherent
    wfΣ hInj hNorm Γ r t r r' B0 B' (ValueTypedSubst.conv_refl hr)
    (cumul_Sym typing Σ Γ Conv _ _ _ c') Et) as [c].
  constructor. exists r', B', h. split; [exact hrb|]. split; [exact c'|].
  intros B hB. assert (cB : cumulSpec0 typing Σ Γ Conv r t B).
  { eapply PCUICNormalSound.conversion_retype; [exact wfΣ|exact c|exact hB]. }
  split; [exact (snd (cumul_typing wfΣ Γ Conv _ _ _ cB))|exact cB].
Qed.

(** The witness retyped: some closure typing of [v] at [r]'s type, at an
    index convertible to [r]. *)
Lemma rwit_retype {P Γ v r B} : rwit P Γ v r -> typing Σ Γ r B ->
  ∥ ∑ r', ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ v r' B × cv (Σ := Σ) Γ r r' ∥.
Proof.
  intros Hr hB. pose proof HS as (wfΣ & hInj & _).
  destruct (rwit_couple Hr) as [(r' & B' & h & hrb & c' & cr)].
  destruct (cr B hB) as (_ & cB).
  assert (cv1 : cv (Σ := Σ) Γ r r').
  { intros U hU. pose proof (cv_of wfΣ cB U hU) as c1. pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c1)) as hy.
    pose proof (cv_of wfΣ (cumul_Sym typing Σ Γ Conv _ _ _ c') U hy) as c2.
    exact (cumul_Trans typing Σ Γ Conv _ _ _ U (wf_local_closed_context (typing_wf_local hU)) c1 c2). }
  constructor. exists r'. split; [|exact cv1].
  apply (ValueTypedRowsEval.vty_retype wfΣ hInj _ _ _ h).
  exact (snd (cumul_typing wfΣ Γ Conv _ _ _ (cv1 B hB))).
Qed.

(** The witnesses of a list of witnessed values, as a typed spine of the
    machine (the twin of [VGOps.collect]). *)
Lemma rcollect {P Γ} : forall args vs,
  All (fun a => typing Σ Γ a.(aa_arg) a.(aa_dom)) args ->
  Forall2 (fun v a => rwit P Γ v a) vs (map aa_arg args) ->
  Forall (vtwf P) vs /\
  ∥ ∑ xs, All2 (fun a x => cv (Σ := Σ) Γ a.(aa_arg) x) args xs ×
      ValueTyped.vspine Σ (vp_decls P) (vtbd P) (vL P) Γ vs (map2 with_arg args xs) ∥.
Proof.
  induction args as [|a args IH]; intros vs Ht H; inversion H as [|v a' vs' as' Hv Hvs E1 E2]; subst.
  - split; [constructor|]. constructor. exists []. split; constructor.
  - inversion Ht as [|? ? ha Hts]; subst.
    destruct (rwit_retype Hv ha) as [(s & hv & cas)].
    destruct (IH vs' Hts Hvs) as [Hws [(xs & Hcv & Hsp)]].
    split; [constructor; [exact (proj1 (proj2 Hv))|exact Hws]|]. constructor. exists (s :: xs). split; [constructor; assumption|].
    cbn [map2]. constructor; [|exact Hsp]. cbn [with_arg aa_arg aa_dom]. exact hv.
Qed.

End Couple.

Section Apply.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation canon P Γ t := (canon (decls := declarations) (vtbd P #|Γ|) (trans t)).
Local Abbreviation rwit := (rwit (Σ := Σ) (declarations := declarations)).
Local Abbreviation rred := (rred (Σ := Σ)).
Local Abbreviation twf P := (vtwf P).
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.

Lemma rwit_args {P Γ} : forall xs vs, Forall2 (fun v a => rwit P Γ v a) vs xs ->
  Forall (twf P) vs /\ ILLazyDecode.tdecs vs (map (fun x => canon P Γ x) xs) /\
  Forall (fun x => Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans x))) xs.
Proof.
  induction xs as [|x xs IH]; intros vs H; inversion H as [|v x' vs' xs' Hv Hvs E1 E2]; subst.
  - split; [constructor|]. split; constructor.
  - destruct Hv as (_ & Hw & Hd & HL & _). destruct (IH vs' Hvs) as (Hws & Hds & HLs).
    split; [constructor; assumption|]. split; [constructor; assumption|constructor; assumption].
Qed.

(** **[apply v vs] is a reduct of the application of the witnesses**
    ([ILLazySound.apply_sound]: [ired (mkIApps T Ts)]).  The arguments'
    annotations are the caller's (the typing of the application). *)
(** The same at the IL, for values without a typed witness of their own
    (the closures of a view: a codomain, a predicate, a branch): [apply c
    xs] decodes to an [ired]-reduct of the application of the decodings
    ([ILLazySound.apply_sound]); [rwit_ired] turns it into a witness
    whenever the application's code is the code of a typed term. *)
Theorem apply_red_il n P Γ v vs v' X Xs : vctx_ok declarations P Γ ->
  twf P v -> Forall (twf P) vs -> ILLazyDecode.tdec v X -> ILLazyDecode.tdecs vs Xs ->
  vapply n P v vs = Some v' ->
  twf P v' /\ exists U, ILLazyDecode.tdec v' U /\
    ILRed.ired_nb (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) (IL.mkIApps X Xs) U.
Proof.
  intros Hc Hw Hws Hd Hds Ha. pose proof Hc as (Ed & Er & _). rewrite Ed in Er.
  unfold vapply in Ha. set (w := ILLazyMachine.apply _ _ ILLazyMachine.gr_none ILLazyMachine.hk_none n _ v vs) in Ha.
  destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|]. injection Ha as <-.
  destruct (ILLazySound.apply_sound_nb _ _ _ _ _ (vF_ired_nb P _ _) n (vp_G P) v vs
    (f_vG P Er) Hw Hws (ILLazySound.is_bot_false _ Eb)) as [Hw' Hap].
  split; [exact Hw'|]. destruct (Hap _ _ Hd Hds) as (U & HU & HR). exists U. split; [exact HU|].
  rewrite <- (f_mr P Er). exact HR.
Qed.

(** **[apply v vs] is a reduct of the application of the witnesses**
    ([apply_red_il]: [ired (mkIApps T Ts)]; [rwit_ired]).  The arguments'
    annotations are the caller's (the typing of the application).  The
    output's [vty] half is the typed [apply] ([vty_apply_at]) of the
    inputs' closure typings, coupled to [f] and [args] under [hNorm]
    ([rwit_retype], [rcollect]; plan amendment A2), as [VGOps.apply_holds]. *)
Theorem apply_red n P Γ f args A v vs v' :
  typing Σ Γ (mkApps f args) A -> rwit P Γ v f ->
  Forall2 (fun v a => rwit P Γ v a) vs (map aa_arg args) ->
  vapply n P v vs = Some v' ->
  exists r', rwit P Γ v' r' /\ rred Γ (mkApps f args) r'.
Proof.
  intros ht Hv Hvs Ha. pose proof HS as (wfΣ & hInj & translated).
  pose proof (typing_wf_local ht) as wfΓ.
  pose proof Hv as (Hc & Hw & Hdf & HLf & _).
  destruct (rwit_args _ _ Hvs) as (Hws & Hds & HLs).
  destruct (apply_red_il n P Γ v vs v' _ _ Hc Hw Hws Hdf Hds Ha) as (Hw' & U & HU & HR).
  assert (Hcode : IL.mkIApps (canon P Γ f) (map (fun x => canon P Γ x) (map aa_arg args)) = canon P Γ (mkApps f args)).
  { unfold ValueOrigin.canon. rewrite trans_mkApps, LazyReflect.tr_mkApps, !map_map. reflexivity. }
  rewrite Hcode in HR.
  assert (HLS : Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans (mkApps f args)))).
  { rewrite trans_mkApps, LazyReflect.lv_mkApps. apply List.Forall_app. split; [exact HLf|].
    apply LazyReflect.Forall_concat_map_intro. rewrite <- map_map with (g := trans) (f := aa_arg).
    apply LazyReflect.Forall_map_intro. exact HLs. }
  refine (rwit_ired_nb HS Hc ht HLS Hw' _ HU HR).
  (* the output's [vty] half: the typed [apply] of the coupled inputs *)
  destruct (PCUICAnnotatedSpine.annotated_mkApps_head ht) as [Bf hf].
  destruct (rwit_retype HS hNorm Hv hf) as [(sf & hvf & cfs)].
  destruct (rcollect HS hNorm args vs (args_typed args f A ht) Hvs) as [_ [(xs & Hcv & Hsp)]].
  set (S := mkApps sf (map2 with_arg args xs)).
  pose proof (cv_mkApps wfΣ args xs Hcv f sf A ht cfs) as cS.
  pose proof (cS A ht) as cfS. fold S in cfS.
  pose proof (snd (cumul_typing wfΣ Γ Conv _ _ A cfS)) as hS.
  unfold vapply in Ha. set (w := ILLazyMachine.apply _ _ ILLazyMachine.gr_none ILLazyMachine.hk_none n _ v vs) in Ha.
  destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|]. injection Ha as <-.
  pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
  assert (Hca : ValueTypedRowsEval.capply (Σ := Σ) (vp_decls P) (vtbd P) (vL P) Γ v vs S A).
  { exists sf, Bf, (map2 with_arg args xs). split; [exact hvf|split; [exact Hsp|split; [reflexivity|exact hS]]]. }
  destruct (vty_apply_at HS n P Γ v vs S A Hc wfΓ Hw Hws Hca Hne) as [(t' & hv' & _)].
  constructor. exists t', A. exact hv'.
Qed.

End Apply.
