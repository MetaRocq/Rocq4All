(* Distributed under the terms of the MIT license. *)
(* Distributed under the terms of the MIT license. *)
(** * VGPlugHolds.v — the flag-generic copy of [ValuePlugHolds.v] (WP-V2
    §14, D2): the frames re-run at the machine flags [vF P]; values well
    formed at [vF P].  Statements otherwise verbatim.

    Original header: [plug_holds] for the eager instance (WP-V3, item 2)

    [plug = VGSteps.vplug]: the frames of a held weak-head value re-run,
    innermost first, on a new head.  Proved FRAME BY FRAME, so that the same
    lemma covers any prefix of a view's frames (the kernel's
    [convert_stacks] compares stuck spines frame by frame):

    - §1: the spec's [case_of]/[frames_of] over the instance's [holds]
      (mirrors, as [ValueViewHolds]).
    - §2: conversion helpers and the origin of a value at a term.
    - §3: [vframe_ok], what a frame must satisfy, and that every frame of a
      held value's spine satisfies it ([vspine_frames_ok]).
    - §4: the one-frame lemma ([plug_frame_origin]).
    - §5: any list of good frames ([plug_prefix_holds]) and [plug_holds]. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICClosedTyp PCUICAlphaAdmissible.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono ILStepCalc.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine LazyReadback LazyReadbackFacts LazyReadbackTrans LazyReflect
  LazyFrontOk LazyFrontFacts LazyEngineProofs LazyAstLemmas LazyEngineFrag LazyEngineTyped LazyReadbackWhnf ValueDepth
  OriginSyntactic OriginReady.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueRep VGInstance VGOps VGView VGSteps VGInject
  Red1aSpine.
From MetaRocq.Lazy Require VGWhnf Red1aCtx Normalization ValueTypedPlug.
From MetaRocq.PCUIC Require PCUICAnnotatedSpine PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound PCUICNormalCaseComplete.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ILLazyMachine.

(** ** 1. [case_of] and [frames_of] over the instance's [holds] *)

Section Mirror.
Local Unset Elimination Schemes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext) (declarations : Ast.Env.global_declarations).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation holds_clos := (vholds_clos Σ declarations).

Definition pcase_of (P : vprog) (Γ : context) (ci : case_info) (p : predicate term) (brs : list (branch term))
  (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
  (pars pinvs : list tvalue) (pred : tvalue) (brs' : list (list aname * tvalue)) : Type :=
  Forall2 (fun v a => holds P Γ v a) pars p.(pparams) ×
  Forall2 (fun v a => holds P Γ v a) pinvs p.(pindices) ×
  (assumptions (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
   holds_clos P Γ pred (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn)) ×
  (#|brs'| = #|brs|) ×
  (forall i names b br cdecl,
     nth_error brs' i = Some (names, b) -> nth_error brs i = Some br ->
     nth_error idecl.(ind_ctors) i = Some cdecl ->
     names = map decl_name br.(bcontext) /\
     (assumptions (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) ->
      holds_clos P Γ b (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl) br.(bbody))).

Inductive pframes_of (P : vprog) (Γ : context) (x : term) : list (vframe tvalue) -> term -> Type :=
| pfr_nil : pframes_of P Γ x [] x
| pfr_app vs args K t :
    Forall2 (fun v a => holds P Γ v a) vs (map aa_arg args) ->
    pframes_of P Γ (mkApps x args) K t -> pframes_of P Γ x (FApp vs :: K) t
| pfr_proj p u pars s K t :
    pframes_of P Γ (tProj p u pars s x) K t -> pframes_of P Γ x (FProj p :: K) t
| pfr_fix fixapp na sA sB A B f K t :
    holds P Γ fixapp f ->
    pframes_of P Γ (tApp na sA sB A B f x) K t -> pframes_of P Γ x (FFix fixapp :: K) t
| pfr_case ci p brs mdecl idecl pars pinvs pred brs' K t :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    pcase_of P Γ ci p brs mdecl idecl pars pinvs pred brs' ->
    pframes_of P Γ (tCase ci p x brs) K t ->
    pframes_of P Γ x (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs' :: K) t.

End Mirror.

(** ** 2. Conversion helpers; the origin of a value *)

Section Conv.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma cv_trans {Γ x y z} : cv (Σ := Σ) Γ x y -> cv (Σ := Σ) Γ y z -> cv (Σ := Σ) Γ x z.
Proof.
  intros h1 h2 U hx. pose proof (h1 U hx) as c1. pose proof (snd (cumul_typing wfΣ _ _ _ _ _ c1)) as hy.
  exact (cumul_Trans typing Σ Γ Conv x y z U (wf_local_closed_context (typing_wf_local hx)) c1 (h2 U hy)).
Qed.

Lemma cv_sym_of {Γ x y B} : cumulSpec0 typing Σ Γ Conv x y B -> cv (Σ := Σ) Γ y x.
Proof. intros c. apply (cv_of wfΣ (B := B)). exact (cumul_Sym typing Σ Γ Conv x y B c). Qed.

End Conv.

Section Origin.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation twfnb P := (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).
Local Abbreviation vty P Γ := (ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ).

(** W3c-3: a value closure-typed at a term convertible to [x] (the witness of
    a held value, or of a plugged one, before its readback is compared). *)
Definition wit (P : vprog) (Γ : context) (v : tvalue) (x : term) : Prop :=
  vctx_ok declarations P Γ /\ twfnb P v /\ ∥ ∑ r B, vty P Γ v r B × cv (Σ := Σ) Γ x r ∥.

Lemma wit_of_holds {P Γ v t} : holds P Γ v t -> wit P Γ v t.
Proof.
  pose proof HS as (wfΣ & hInj & _). intros (Hc & Hw & [Hr] & _).
  destruct (vwit_typed wfΣ hInj Hw (sq Hr)) as [(r & B & hv & _ & c)].
  split; [exact Hc|]. split; [exact Hw|]. constructor. exists r, B. split; [exact hv|]. exact (cv_sym_of wfΣ c).
Qed.

Lemma wit_of_origin {P Γ x B v} : vorigin (Σ := Σ) (declarations := declarations) P Γ x B v -> wit P Γ v x.
Proof.
  pose proof HS as (wfΣ & _ & _). intros (u & Hh & c).
  destruct (wit_of_holds Hh) as (Hc & Hw & [(r & A & hv & cr)]).
  split; [exact Hc|]. split; [exact Hw|]. constructor. exists r, A. split; [exact hv|].
  exact (cv_trans wfΣ (cv_of wfΣ c) cr).
Qed.

Lemma origin_retype {P Γ x B A v} : typing Σ Γ x A -> vorigin (Σ := Σ) (declarations := declarations) P Γ x B v ->
  vorigin (Σ := Σ) (declarations := declarations) P Γ x A v.
Proof.
  pose proof HS as (wfΣ & _ & _). intros hx (u & Hh & c). exists u. split; [exact Hh|]. exact (cv_of wfΣ c A hx).
Qed.

(** [VGOps.collect] from witnesses. *)
Lemma collect_w {P Γ} : forall args vs,
  All (fun a => typing Σ Γ a.(aa_arg) a.(aa_dom)) args ->
  Forall2 (fun v a => wit P Γ v a) vs (map aa_arg args) ->
  Forall (twfnb P) vs /\
  ∥ ∑ xs, All2 (fun a x => cv (Σ := Σ) Γ a.(aa_arg) x) args xs ×
      ValueTyped.vspine Σ (vp_decls P) (vtbd P) (vL P) Γ vs (map2 with_arg args xs) ∥.
Proof.
  pose proof HS as (wfΣ & hInj & _).
  induction args as [|a args IH]; intros vs Ht H; inversion H as [|v a' vs' as' Hv Hvs E1 E2]; subst.
  - split; [constructor|]. constructor. exists []. split; constructor.
  - inversion Ht as [|? ? ha Hts]; subst.
    destruct Hv as (_ & Hw & [(s & B & hv & cas)]).
    destruct (IH vs' Hts Hvs) as [Hws [(xs & Hcv & Hsp)]].
    split; [constructor; assumption|]. constructor. exists (s :: xs). split; [constructor; assumption|].
    cbn [map2]. constructor; [|exact Hsp]. cbn [with_arg aa_arg aa_dom].
    apply (ValueTypedRowsEval.vty_retype wfΣ hInj _ _ _ hv).
    exact (snd (cumul_typing wfΣ Γ Conv _ _ _ (cas _ ha))).
Qed.

(** [VGOps.apply_holds] with the head and the arguments given by witnesses. *)
Theorem apply_wit : forall n P Γ f args A v vs v',
  typing Σ Γ (mkApps f args) A -> wit P Γ v f ->
  Forall2 (fun v a => wit P Γ v a) vs (map aa_arg args) ->
  vapply n P v vs = Some v' ->
  ∥ vorigin (Σ := Σ) (declarations := declarations) P Γ (mkApps f args) A v' ∥.
Proof.
  intros n P Γ f args A v vs v' ht Hv Hvs Ha. pose proof HS as (wfΣ & hInj & translated).
  pose proof (typing_wf_local ht) as wfΓ.
  destruct Hv as (Hc & Hw & [(sf & Bf & hvf & csf)]).
  destruct (collect_w args vs (args_typed args f A ht) Hvs) as [Hws [(xs & Hcv & Hsp)]].
  set (S := mkApps sf (map2 with_arg args xs)).
  pose proof (cv_mkApps wfΣ args xs Hcv f sf A ht csf) as cS.
  pose proof (cS A ht) as cfS. fold S in cfS.
  pose proof (snd (cumul_typing wfΣ Γ Conv _ _ A cfS)) as hS.
  unfold vapply in Ha. set (w := ILLazyMachine.apply _ _ ILLazyMachine.gr_none ILLazyMachine.hk_none n _ v vs) in Ha.
  destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|]. injection Ha as <-.
  pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
  destruct (vty_G_at HS P Γ Hc wfΓ) as [hG _].
  pose proof (proj1 (ILLazySound.apply_sound_nb _ _ _ _ _ (vF_ired_nb P _ _) n (vp_G P) v vs hG Hw Hws Hne)) as Hw'.
  assert (Hca : ValueTypedRowsEval.capply (Σ := Σ) (vp_decls P) (vtbd P) (vL P) Γ v vs S A).
  { exists sf, Bf, (map2 with_arg args xs). split; [exact hvf|split; [exact Hsp|split; [reflexivity|exact hS]]]. }
  destruct (vty_apply_at HS n P Γ v vs S A Hc wfΓ Hw Hws Hca Hne) as [(t' & hv' & cSt)].
  destruct (holds_of_vty_full HS P Γ w t' A Hc wfΓ Hw' hv') as [(Hu & ctu & _)].
  constructor. exists (ValueTypedReadback.rb hv'). split; [exact Hu|].
  exact (ValueTypedSubst.conv_trans wfΣ (ValueTypedSubst.conv_trans wfΣ cfS cSt) ctu).
Qed.

End Origin.

(** ** 3. Good frames *)

Section FrameOk.
Context {declarations : Ast.Env.global_declarations}.
Local Abbreviation lvl := (LazyFront.front_level declarations).
Variables (P : vprog) (Γ : context).
Local Abbreviation L := (vL P #|Γ|).
Local Abbreviation ts := (LazyFront.trans_at declarations (vtbd P #|Γ|) lvl LazyFront.strict_policy).

(** A case frame comes from a non-frozen switch of a value whose readback
    is the strict code of a well-formed term: the switch's readback (with
    any scrutinee) is the code of a case node [Ast.tCase ci0 p0 c0 brs0]
    (with the scrutinee's code) whose leaves are loaded. *)
Definition case_frame_ok (Fr : vframe tvalue) : Prop :=
  exists ci pars pr brs rho es ci0 p0 c0 brs0,
    Fr = case_frame P ci pars pr brs rho /\ LazyReadback.trbws rho = Some es /\
    LazyFrontOk.pfrag declarations (Ast.tCase ci0 p0 c0 brs0) = true /\
    Forall L (LazyFront.leaves_at lvl declarations 0 (Ast.tCase ci0 p0 c0 brs0)) /\
    ts 0 (Ast.tCase ci0 p0 c0 brs0) = ILDecode.switch_term es ci pars pr (ts 0 c0) brs.

(** What [plug] needs of a frame beyond [frames_of]: a projection's
    leaves are loaded; a case frame is [case_frame_ok]. *)
Definition vframe_ok (Fr : vframe tvalue) : Prop :=
  match Fr with
  | FProj p => L (LazyFront.Lproj p) /\ L (LazyFront.Lind p.(proj_ind) false)
  | FCase _ _ _ _ _ _ _ => case_frame_ok Fr
  | FApp _ | FFix _ => True
  end.

End FrameOk.


(** ** 4. Syntactic facts *)

Section Facts.
Variables (Σd : Ast.Env.global_declarations) (tb : LazyFront.tables) (lvl : nat).
Local Abbreviation ts := (LazyFront.trans_at Σd tb lvl LazyFront.strict_policy).
Local Abbreviation img := (LazyReadback.il_to_tterm tb 0).

(** The readback of a switch and the code of a case node do not look
    at the scrutinee beyond its own position. *)
Lemma img_switch_swap es ci pars pr X Y brs :
  img (ILDecode.switch_term es ci pars pr X brs) =
  match img (ILDecode.switch_term es ci pars pr Y brs) with
  | Ast.tCase ci' p' _ brs' => Ast.tCase ci' p' (img X) brs'
  | t => t
  end.
Proof.
  unfold ILDecode.switch_term. cbn [LazyReadback.il_to_tterm]. unfold LazyReadback.case_term.
  destruct (LazyFront.tb_inst_of tb (IL.ci_inst_i ci)) as [u [m|]]; reflexivity.
Qed.

Lemma ts_case_swap d ci p X Y brs :
  ts d (Ast.tCase ci p X brs) =
  match ts d (Ast.tCase ci p Y brs) with
  | IL.Icase a b c _ e => IL.Icase a b c (ts d X) e
  | t => t
  end.
Proof. rewrite !LazyReflect.tr_case. reflexivity. Qed.

Lemma lv_case_swap d ci p X Y brs l :
  In l (LazyFront.leaves_at lvl Σd d (Ast.tCase ci p X brs)) ->
  In l (LazyFront.leaves_at lvl Σd d (Ast.tCase ci p Y brs)) \/ In l (LazyFront.leaves_at lvl Σd d X).
Proof. rewrite !LazyReflect.lv_case. cbn [In]. rewrite !in_app_iff. tauto. Qed.

End Facts.

Lemma drop_lams_lams : forall m X, LazyReadback.drop_lams m (lams m X) = X.
Proof. induction m as [|m IH]; intros X; [reflexivity|]. cbn [lams LazyReadback.drop_lams]. apply IH. Qed.

Lemma map_eq_nth {A B C} (f : A -> C) (g : B -> C) : forall l1 l2, #|l1| = #|l2| ->
  (forall i a b, nth_error l1 i = Some a -> nth_error l2 i = Some b -> f a = g b) -> map f l1 = map g l2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] E H; cbn in *; try discriminate; [reflexivity|].
  f_equal; [exact (H 0 a b eq_refl eq_refl)|]. apply IH; [lia|]. intros i. exact (H (S i)).
Qed.

Lemma Forall2_nth {A B} (R : A -> B -> Prop) : forall l1 l2 i a b, Forall2 R l1 l2 ->
  nth_error l1 i = Some a -> nth_error l2 i = Some b -> R a b.
Proof.
  intros l1 l2 i a b H. revert i. induction H as [|x y l1 l2 Hxy _ IH]; intros [|i] E1 E2; cbn in *; try discriminate.
  - injection E1 as <-. injection E2 as <-. exact Hxy.
  - exact (IH i E1 E2).
Qed.

(** The readback of a closure, its binders dropped. *)
Lemma vclos_drop P m c rho es U : LazyReadback.trbws rho = Some es ->
  LazyReadback.trbw (vclos P m c rho) = Some U -> LazyReadback.drop_lams m U = ILDecode.dsubst es m c.
Proof.
  intros He. destruct m as [|m].
  - cbn [vclos]. unfold vsusp. rewrite LazyReadbackFacts.trbw_thunk, He. intros E. injection E as <-.
    reflexivity.
  - unfold vclos. rewrite LazyReadbackFacts.trbw_clos, He. intros E. injection E as <-.
    rewrite ILStepCalc.dsubst_lam, dsubst_lams. cbn [LazyReadback.drop_lams]. rewrite drop_lams_lams.
    unfold ILDecode.dsubst. cbn [IL.strip]. f_equal. lia.
Qed.

Lemma pred_drop k D c rho es U : LazyReadback.trbws rho = Some es ->
  LazyReadback.trbw (Tclos (IL.Ilam vanon D (lams k c)) rho) = Some U ->
  LazyReadback.drop_lams (S k) U = ILDecode.dsubst es (S k) c.
Proof.
  intros He. rewrite LazyReadbackFacts.trbw_clos, He. intros E. injection E as <-.
  rewrite ILStepCalc.dsubst_lam, dsubst_lams. cbn [LazyReadback.drop_lams]. rewrite drop_lams_lams.
  f_equal. lia.
Qed.

(** ** 5. One frame *)

Section OneFrame.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation canon P Γ t := (canon (decls := declarations) (vtbd P #|Γ|) (trans t)).
Local Abbreviation twf P := (ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).
Local Abbreviation origin := (vorigin (Σ := Σ) (declarations := declarations)).

(** [case_of] gives the predicate and branch closures only under let-free
    contexts (C4); [case_letfree]: those contexts are let-free. *)
Definition case_letfree (ci : case_info) (p : predicate term) (brs : list (branch term))
  (mdecl : mutual_inductive_body) (idecl : one_inductive_body) : Prop :=
  assumptions (case_predicate_context ci.(ci_ind) mdecl idecl p) /\
  forall i br cdecl, nth_error brs i = Some br -> nth_error idecl.(ind_ctors) i = Some cdecl ->
    assumptions (case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl).

Lemma decodes_held P Γ : forall vs ts, Forall2 (fun v a => holds P Γ v a) vs ts ->
  xdecodes (vdec P) #|Γ| vs = Some (map trans ts).
Proof.
  induction 1 as [|v a vs ts Hv _ IH]; [reflexivity|]. unfold xdecodes in *. cbn [monad_map map].
  rewrite (holds_means P Γ v a Hv), IH. reflexivity.
Qed.

(** The decode of a case frame, from [case_of] and [case_letfree]. *)
Lemma case_frame_decode P Γ ci p x brs T mdecl idecl pars pinvs pred brs' ci_c pars_c pr_c brs_c rho es k X :
  vctx_ok declarations P Γ -> typing Σ Γ (tCase ci p x brs) T ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  pcase_of Σ declarations P Γ ci p brs mdecl idecl pars pinvs pred brs' ->
  case_letfree ci p brs mdecl idecl ->
  LazyReadback.trbws rho = Some es ->
  pred = Tclos (IL.Ilam vanon (IL.Icase ci_c pars_c pr_c (IL.Ictor GIdx.gidx_first) brs_c) (lams k pr_c)) rho ->
  #|p.(pcontext)| = S k ->
  brs' = map (fun br => (map fst (fst br), vclos P #|fst br| (snd br) rho)) brs_c ->
  xdecode_frame (vdec P) #|Γ| (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') X =
  Some (Ast.tCase ci {| Ast.puinst := p.(puinst); Ast.pparams := map trans p.(pparams);
                        Ast.pcontext := map decl_name p.(pcontext); Ast.preturn := trans p.(preturn);
                        Ast.pinvert := Some (map trans p.(pindices)) |} X
          (map (fun b => {| Ast.bcontext := map decl_name b.(bcontext); Ast.bbody := trans b.(bbody) |}) brs)).
Proof.
  intros Hc ht Hdecl (Hpars & Hpinvs & Hpred & Hlen & Hbrs) (Hpa & Hbx) Hes -> Ek ->.
  pose proof HS as (wfΣ & hInj & translated).
  destruct (inst_at HS P Γ Hc (typing_wf_local ht)) as [FO Emr].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht)
    as (ps & md & id & hd & hp & hx & hs & hb).
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd) (declared_inductive_to_gen (wfΣ := wfΣ) Hdecl)) as [<- <-].
  destruct hs as [_ wf_pred _ _ _ _ _ _ _ _ _ _]. destruct hb as [wf_brs brs_ty].
  (* the predicate *)
  destruct (Hpred Hpa) as (_ & _ & (U & EU & EdU & HLp)).
  pose proof (pred_drop k _ pr_c rho es U Hes EU) as Ed.
  rewrite (case_predicate_context_length wf_pred), Ek, Ed in EdU.
  rewrite (case_predicate_context_length wf_pred), Ek in HLp.
  assert (Ep : xdecode_closure (vdec P) #|Γ| #|map decl_name p.(pcontext)|
                 (Tclos (IL.Ilam vanon (IL.Icase ci_c pars_c pr_c (IL.Ictor GIdx.gidx_first) brs_c) (lams k pr_c)) rho) =
               Some (trans p.(preturn))).
  { rewrite length_map, Ek, (decclos_dom P #|Γ| k _ pr_c rho es Hes), EdU. f_equal.
    apply (back P Γ FO); [exact (pfrag_of' wfΣ translated hp)|]. exact HLp. }
  (* the branches *)
  assert (Eb : xdecode_branches (vdec P) #|Γ| (map (fun br => (map fst (fst br), vclos P #|fst br| (snd br) rho)) brs_c) =
               Some (map (fun b => {| Ast.bcontext := map decl_name b.(bcontext); Ast.bbody := trans b.(bbody) |}) brs)).
  { rewrite (dec_branches P #|Γ| rho es Hes brs_c). f_equal.
    apply map_eq_nth; [rewrite length_map in Hlen; exact Hlen|]. intros i brc br Ec Eb.
    destruct (All2i_nth_error_r _ _ _ _ _ _ brs_ty Eb) as (cdecl & Ecd & (_ & _ & hbody & _)).
    pose proof (Forall2_nth _ _ _ _ _ _ wf_brs Ecd Eb) as wfb.
    assert (Ebr' : nth_error (map (fun br => (map fst (fst br), vclos P #|fst br| (snd br) rho)) brs_c) i =
                   Some (map fst (fst brc), vclos P #|fst brc| (snd brc) rho)) by (rewrite nth_error_map, Ec; reflexivity).
    destruct (Hbrs i _ _ br cdecl Ebr' Eb Ecd) as [En Hcl].
    pose proof (Hbx i br cdecl Eb Ecd) as Hba.
    destruct (Hcl Hba) as (_ & _ & (Ub & EUb & EdUb & HLb)).
    rewrite (case_branch_context_length wfb) in HLb.
    pose proof (vclos_drop P _ _ rho es Ub Hes EUb) as Edb.
    assert (Em : #|fst brc| = #|br.(bcontext)|) by (rewrite <- (length_map fst (fst brc)), En, length_map; reflexivity).
    rewrite (case_branch_context_length wfb), <- Em, Edb in EdUb.
    rewrite En, EdUb, Em. f_equal.
    apply (back P Γ FO); [exact (pfrag_of' wfΣ translated hbody)|]. exact HLb. }
  cbn [xdecode_frame]. unfold xdecode_case.
  rewrite (decodes_held P Γ _ _ Hpars), Ep, Eb, (decodes_held P Γ _ _ Hpinvs). reflexivity.
Qed.


(** The re-run code of a case frame, decoded over the new head's code. *)
Lemma rerun_code es ci pars pr brs U n :
  #|es| = n -> IL.strip (ILDecode.switch_term es ci pars pr U brs) = ILDecode.switch_term es ci pars pr U brs ->
  IL.iclosed 0 (ILDecode.switch_term es ci pars pr U brs) = true ->
  ILDecode.dsubst es 0 (IL.Icase ci pars pr (IL.Irel n) brs) = ILDecode.switch_term es ci pars pr (IL.Irel 0) brs /\
  ILDecode.dsubst [U] 0 (ILDecode.switch_term es ci pars pr (IL.Irel 0) brs) = ILDecode.switch_term es ci pars pr U brs.
Proof.
  intros En Hs Hcl. split.
  - rewrite ILDecode.dsubst_case. f_equal. unfold ILDecode.dsubst. cbn [IL.strip IL.isubst].
    destruct (Nat.leb_spec 0 n); [|lia]. rewrite Nat.sub_0_r, (proj2 (nth_error_None es n)) by lia.
    f_equal. lia.
  - assert (E1 : ILDecode.dsubst [U] 0 (ILDecode.switch_term es ci pars pr U brs) = ILDecode.switch_term es ci pars pr U brs).
    { unfold ILDecode.dsubst. rewrite Hs. apply IL.isubst_closed. exact Hcl. }
    unfold ILDecode.switch_term at 1 in E1. unfold ILDecode.switch_term at 1.
    rewrite ILDecode.dsubst_case in E1 |- *. unfold ILDecode.switch_term in E1 |- *.
    injection E1 as E1 E2 E3 E4. rewrite E1, E2, E4. unfold ILDecode.dsubst at 2. cbn [IL.strip IL.isubst nth_error].
    reflexivity.
Qed.

(** The decode of a case frame on any scrutinee is the translation of the
    PCUIC case node on it (D5′ drop, WP-urp-u8fix): what [case_frame_decode]
    derives from [case_of] at let-free contexts, here a premise, so that the
    plug of a case frame needs no let-freeness — the frame's code is re-run
    on the new head as the kernel's [Zcase] re-runs [mkCase] (the driver
    derives the premise from [view_means] for the frames of a view). *)
Definition case_decodes (P : vprog) (Γ : context) (ci : case_info) (p : predicate term) (brs : list (branch term))
  (Fr : vframe tvalue) : Prop :=
  forall y, xdecode_frame (vdec P) #|Γ| Fr (trans y) = Some (trans (tCase ci p y brs)).

Lemma plug_case_d n P Γ ci p brs pars pinvs pred brs' x0 B h C :
  case_decodes P Γ ci p brs (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') ->
  origin P Γ x0 B h -> typing Σ Γ (tCase ci p x0 brs) C ->
  vframe_ok (declarations := declarations) P Γ (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') ->
  is_bot (plug_frame n P (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h) = false ->
  ∥ origin P Γ (tCase ci p x0 brs) C
      (plug_frame n P (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h) ∥.
Proof.
  intros Hdec Ho ht Hok Eb. pose proof HS as (wfΣ & hInj & translated).
  pose proof (typing_wf_local ht) as wfΓ.
  destruct (wit_of_origin HS Ho) as (Hc & Hw & [(r & Bh & hv & cr)]).
  pose proof (ValueTyped.vty_leaves hv) as HL. rewrite (proj1 Hc) in HL.
  destruct (inst_at HS P Γ Hc (typing_wf_local ht)) as [FO Emr].
  cbn [vframe_ok] in Hok.
  destruct Hok as (ci_c & pars_c & pr_c & brs_c & rho & es & ci0 & p0 & c0 & brs0 & Efr & Hes & pf0 & HL0 & Ets).
  pose proof Efr as Efr'.
  unfold case_frame in Efr. destruct (LazyFront.tb_inst_of (LazyFront.lp_tb (vp_P P)) (IL.ci_inst_i ci_c)) as [u1 o].
  destruct (split_pars o _) as [pv pinv]. injection Efr as _ _ _ _ Epn Epred Ebrs.
  unfold case_pred in Epred. destruct #|IL.ci_pnames ci_c| as [|k] eqn:Ek.
  { exfalso. rewrite Epred in Eb. cbn in Eb. discriminate. }
  (* the witness *)
  set (S := tCase ci p r brs).
  assert (cS : cv (Σ := Σ) Γ (tCase ci p x0 brs) S).
  { intros U hU. exact (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ hU cr). }
  pose proof (snd (cumul_typing wfΣ _ _ _ _ _ (cS C ht))) as hS.
  (* REVIEW-W3h0's route: the node abstracted at its scrutinee, typed at one slot *)
  destruct (ValueTypedPlug.type_case_abstract wfΣ hS) as (sA & hI & hr & Hab).
  (* its erasure: the frame's decode on the witness of the head *)
  pose proof (Hdec r) as Edec.
  pose proof (dec_case_frame P #|Γ| ci_c pars_c pr_c brs_c rho es (canon P Γ r) Hes) as Edec'.
  rewrite <- Efr', (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr HL), Edec in Edec'.
  apply some_eq in Edec'.
  pose proof (back P Γ FO _ 0 pf0 HL0) as E0. rewrite Ets in E0.
  rewrite (img_switch_swap _ _ _ _ _ _ (LazyFront.trans_at declarations (vtbd P #|Γ|) lvl LazyFront.strict_policy 0 c0)),
    E0, (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hr HL) in Edec'.
  assert (ES : trans S = Ast.tCase ci0 p0 (trans r) brs0) by exact Edec'.
  (* its code and leaves *)
  assert (ECS : canon P Γ S = ILDecode.switch_term es ci_c pars_c pr_c (canon P Γ r) brs_c).
  { unfold ValueOrigin.canon. rewrite ES, (ts_case_swap _ _ _ 0 ci0 p0 (trans r) c0 brs0), Ets. reflexivity. }
  assert (HLS : Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans S))).
  { rewrite ES. apply Forall_forall. intros l Hl.
    destruct (lv_case_swap _ _ 0 ci0 p0 (trans r) c0 brs0 l Hl) as [H1|H1].
    - exact (proj1 (Forall_forall _ _) HL0 l H1).
    - exact (proj1 (Forall_forall _ _) HL l H1). }
  destruct (VGWhnf.canon_scoped HS P Γ S C Hc hS HLS) as [Hcl Hfx]. rewrite ECS in Hcl, Hfx.
  assert (Hst : IL.strip (ILDecode.switch_term es ci_c pars_c pr_c (canon P Γ r) brs_c) =
                ILDecode.switch_term es ci_c pars_c pr_c (canon P Γ r) brs_c).
  { rewrite <- ECS. unfold ValueOrigin.canon. apply LazyReflect.strip_tr. }
  destruct (rerun_code es ci_c pars_c pr_c brs_c (canon P Γ r) #|rho| (LazyReadbackFacts.trbws_length _ _ Hes) Hst Hcl)
    as [EC1 EC2].
  (* the re-run *)
  rewrite Epred in Eb |- *. cbn [plug_frame case_code] in Eb |- *. rewrite Hes in Eb |- *. rewrite EC1 in Eb |- *.
  assert (Hcl1 : IL.iclosed 1 (ILDecode.switch_term es ci_c pars_c pr_c (IL.Irel 0) brs_c) = true).
  { unfold ILDecode.switch_term in Hcl |- *. rewrite ILDecode.iclosed_case_scr in Hcl |- *.
    apply andb_prop in Hcl as [Hcl _]. rewrite (IL.iclosed_up _ 0 1 ltac:(lia) Hcl). reflexivity. }
  assert (Hfx1 : IL.ifix_ok (ILDecode.switch_term es ci_c pars_c pr_c (IL.Irel 0) brs_c) = true).
  { unfold ILDecode.switch_term in Hfx |- *. rewrite ILLazySound.ifix_ok_case_scr in Hfx |- *.
    apply andb_prop in Hfx as [Hfx _]. rewrite Hfx. reflexivity. }
  (* the typed re-run *)
  set (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort sA |}).
  destruct (Hab na eq_refl) as (Bc & hB).
  pose proof (ValueTypedPlug.vtys_one na sA (ValueTypedRowsEval.vty_retype wfΣ hInj _ _ _ hv hr)) as hs.
  pose proof HLS as HLS'. rewrite <- (proj1 Hc) in HLS'.
  pose proof (ValueTypedPlug.code_hole (decls := vp_decls P) (tbd := vtbd P) (Ld := vL P) Γ S
    (ex_intro _ ci (ex_intro _ p (ex_intro _ r (ex_intro _ brs eq_refl)))) HLS') as hcode.
  assert (Ec : match ValueTyped.tsd (vp_decls P) (vtbd P) Γ 0 S with
               | IL.Icase ci pars pr _ brs => IL.Icase ci pars pr (IL.Irel 0) brs | x => x end =
               ILDecode.switch_term es ci_c pars_c pr_c (IL.Irel 0) brs_c).
  { unfold ValueTyped.tsd. rewrite (proj1 Hc).
    change (LazyFront.trans_at declarations (vtbd P #|Γ|) (LazyFront.front_level declarations) LazyFront.strict_policy 0 (trans S))
      with (canon P Γ S).
    rewrite ECS. reflexivity. }
  rewrite Ec in hcode.
  pose proof (ValueTypedRowsEval.ceval_sub0 wfΣ hInj _ _ _ hs hcode hB) as hce.
  rewrite ValueTypedPlug.subst_set_scrut_hole in hce.
  assert (ES2 : ValueTyped.set_scrut S r = S) by reflexivity. rewrite ES2 in hce.
  destruct (vty_whnf_at HS n P Γ (ILDecode.switch_term es ci_c pars_c pr_c (IL.Irel 0) brs_c) [h] _ _ Hc wfΓ
    (Forall_cons _ Hw (Forall_nil _)) Hcl1 Hfx1 hce (ILLazySound.is_bot_false _ Eb)) as [(t' & hw & ct)].
  destruct (vty_G_at HS P Γ Hc wfΓ) as [hG _].
  pose proof (proj1 (ILLazySound.whnf_sound_nb _ _ _ _ _ (vF_ired_nb P _ _) n (vp_G P)
    (ILDecode.switch_term es ci_c pars_c pr_c (IL.Irel 0) brs_c) [h] hG
    (Forall_cons _ Hw (Forall_nil _)) Hcl1 Hfx1 (ILLazySound.is_bot_false _ Eb))) as Hw'.
  destruct (holds_of_vty_full HS P Γ _ t' _ Hc wfΓ Hw' hw) as [(Hu & ctu & _)].
  constructor. exists (ValueTypedReadback.rb hw). split; [exact Hu|].
  pose proof (ValueTypedSubst.conv_trans wfΣ ct ctu) as cSu.
  exact (cv_trans wfΣ cS (cv_of wfΣ cSu) C ht).
Qed.

(** [plug_case_d] at a let-free case frame: [case_frame_decode] gives [case_decodes]. *)
Lemma plug_case n P Γ ci p brs mdecl idecl pars pinvs pred brs' x0 B h C :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  pcase_of Σ declarations P Γ ci p brs mdecl idecl pars pinvs pred brs' ->
  case_letfree ci p brs mdecl idecl ->
  origin P Γ x0 B h -> typing Σ Γ (tCase ci p x0 brs) C ->
  vframe_ok (declarations := declarations) P Γ (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') ->
  is_bot (plug_frame n P (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h) = false ->
  ∥ origin P Γ (tCase ci p x0 brs) C
      (plug_frame n P (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h) ∥.
Proof.
  intros Hdecl Hco Hx Ho ht Hok Eb.
  apply (plug_case_d n P Γ ci p brs pars pinvs pred brs' x0 B h C); [|exact Ho|exact ht|exact Hok|exact Eb].
  pose proof (wit_of_origin HS Ho) as (Hc & _).
  pose proof Hok as Hok'. cbn [vframe_ok] in Hok'.
  destruct Hok' as (ci_c & pars_c & pr_c & brs_c & rho & es & ci0 & p0 & c0 & brs0 & Efr & Hes & _).
  unfold case_frame in Efr. destruct (LazyFront.tb_inst_of (LazyFront.lp_tb (vp_P P)) (IL.ci_inst_i ci_c)) as [u1 o].
  destruct (split_pars o _) as [pv pinv]. injection Efr as _ _ _ _ Epn Epred Ebrs.
  unfold case_pred in Epred. destruct #|IL.ci_pnames ci_c| as [|k] eqn:Ek.
  { exfalso. rewrite Epred in Eb. cbn in Eb. discriminate. }
  assert (Ek' : #|p.(pcontext)| = S k) by (rewrite <- (length_map decl_name), Epn; exact Ek).
  intros y. exact (case_frame_decode P Γ ci p x0 brs C mdecl idecl pars pinvs pred brs' ci_c pars_c pr_c brs_c rho es k
    (trans y) Hc ht Hdecl Hco Hx Hes Epred Ek' Ebrs).
Qed.


Lemma plug_app n P Γ vs args x0 B h C :
  Forall2 (fun v a => holds P Γ v a) vs (map aa_arg args) ->
  origin P Γ x0 B h -> typing Σ Γ (mkApps x0 args) C ->
  is_bot (plug_frame n P (FApp vs) h) = false ->
  ∥ origin P Γ (mkApps x0 args) C (plug_frame n P (FApp vs) h) ∥.
Proof.
  intros Hvs Ho ht Eb. apply (apply_wit HS n P Γ x0 args C h vs); [exact ht|exact (wit_of_origin HS Ho)| |].
  - clear - gcc Hvs HS. induction Hvs; constructor; [exact (wit_of_holds HS H)|exact IHHvs].
  - unfold vapply. cbn [plug_frame] in Eb. rewrite Eb. reflexivity.
Qed.

Lemma plug_fix n P Γ fixapp na sA sB A B0 f x0 B h C :
  holds P Γ fixapp f ->
  origin P Γ x0 B h -> typing Σ Γ (tApp na sA sB A B0 f x0) C ->
  is_bot (plug_frame n P (FFix fixapp) h) = false ->
  ∥ origin P Γ (tApp na sA sB A B0 f x0) C (plug_frame n P (FFix fixapp) h) ∥.
Proof.
  intros Hf Ho ht Eb.
  change (tApp na sA sB A B0 f x0) with (mkApps f [mk_app_annot na sA sB A B0 x0]) in ht |- *.
  apply (apply_wit HS n P Γ f _ C fixapp [h]); [exact ht|exact (wit_of_holds HS Hf)| |].
  - constructor; [exact (wit_of_origin HS Ho)|constructor].
  - unfold vapply. cbn [plug_frame] in Eb. rewrite Eb. reflexivity.
Qed.

Lemma plug_proj n P Γ p u pars s x0 B h C :
  origin P Γ x0 B h -> typing Σ Γ (tProj p u pars s x0) C ->
  vframe_ok (declarations := declarations) P Γ (FProj p) ->
  is_bot (plug_frame n P (FProj p) h) = false ->
  ∥ origin P Γ (tProj p u pars s x0) C (plug_frame n P (FProj p) h) ∥.
Proof.
  intros Ho ht [HLp HLi] Eb. pose proof HS as (wfΣ & hInj & translated).
  pose proof (typing_wf_local ht) as wfΓ.
  destruct (wit_of_origin HS Ho) as (Hc & Hw & [(r & Bh & hv & cr)]).
  set (S := tProj p u pars s r).
  assert (cS : cv (Σ := Σ) Γ (tProj p u pars s x0) S).
  { intros U hU. exact (PCUICComputationalNormalSound.ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ hU cr). }
  pose proof (snd (cumul_typing wfΣ _ _ _ _ _ (cS C ht))) as hS.
  (* REVIEW-W3h0's route: the node abstracted at its scrutinee, typed at one slot. *)
  destruct (ValueTypedPlug.type_proj_abstract wfΣ hS) as (sA & hI & hr & Hab).
  set (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort sA |}).
  destruct (Hab na eq_refl) as (Bp & hB).
  pose proof (ValueTypedPlug.vtys_one na sA (ValueTypedRowsEval.vty_retype wfΣ hInj _ _ _ hv hr)) as hs.
  pose proof (ValueTypedPlug.code_proj_at (decls := vp_decls P) (tbd := vtbd P) (Ld := vL P) Γ p u (map (lift0 1) pars) s HLp HLi) as hcode.
  pose proof (ValueTypedRowsEval.ceval_sub0 wfΣ hInj _ _ _ hs hcode hB) as hce.
  assert (ES : subst0 [r] (tProj p u (map (lift0 1) pars) s (tRel 0)) = S).
  { unfold S. cbn [subst]. f_equal; [|apply PCUICLiftSubst.lift0_id].
    rewrite map_map. apply map_id_f. intros a. apply PCUICLiftSubst.simpl_subst_k. reflexivity. }
  rewrite ES in hce.
  cbn [plug_frame] in Eb |- *.
  destruct (vty_whnf_at HS n P Γ (IL.Iproj (LazyFront.tb_proj (LazyFront.lp_tb (vp_P P)) p) (IL.Irel 0)) [h] _ _ Hc wfΓ (Forall_cons _ Hw (Forall_nil _)) eq_refl eq_refl hce
    (ILLazySound.is_bot_false _ Eb)) as [(t' & hw & ct)].
  destruct (vty_G_at HS P Γ Hc wfΓ) as [hG _].
  pose proof (proj1 (ILLazySound.whnf_sound_nb _ _ _ _ _ (vF_ired_nb P _ _) n (vp_G P) (IL.Iproj (LazyFront.tb_proj (LazyFront.lp_tb (vp_P P)) p) (IL.Irel 0)) [h] hG
    (Forall_cons _ Hw (Forall_nil _)) eq_refl eq_refl (ILLazySound.is_bot_false _ Eb))) as Hw'.
  destruct (holds_of_vty_full HS P Γ _ t' _ Hc wfΓ Hw' hw) as [(Hu & ctu & _)].
  constructor. exists (ValueTypedReadback.rb hw). split; [exact Hu|].
  pose proof (ValueTypedSubst.conv_trans wfΣ ct ctu) as cSu.
  exact (cv_trans wfΣ cS (cv_of wfΣ cSu) C ht).
Qed.

End OneFrame.

(** ** 6. The frames of a held value's spine are good *)

Section SpineOk.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Variables (P : vprog) (Γ : context).
Local Abbreviation P0 := (vp_P P).
Local Abbreviation tb := (vtbd P #|Γ|).
Local Abbreviation L := (vL P #|Γ|).
Local Abbreviation ts := (LazyFront.trans_at declarations (vtbd P #|Γ|) lvl LazyFront.strict_policy).
Local Abbreviation F := (LazyFront.lp_F P0).
Local Abbreviation FM := (vF P).
Local Abbreviation mr := (LazyFront.lp_mr P0).
Local Abbreviation glob := (LazyFront.lp_glob P0).
Local Abbreviation T := (LazyFront.lp_tb P0).
Local Abbreviation ok := (vframe_ok (declarations := declarations) P Γ).

Hypothesis FO : LazyFrontOk.front_ok declarations (trans_local Γ) lvl tb (LazyFront.lp_rd P0) glob F (LazyFront.lp_body P0) L.

Definition VF (w : tvalue) : Prop := forall s B acc, typing Σ Γ s B ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans s)) ->
  ILLazyInv.twf FM (ILRed.f_delta FM) F mr glob w -> ILLazyInv.is_thunk w = false ->
  LazyReadback.trbw w = Some (ts 0 (trans s)) ->
  Forall ok acc -> Forall ok (snd (vspine P w acc)).

Lemma cons_app_ok args acc : Forall ok acc -> Forall ok (cons_app args acc).
Proof. intros H. destruct args; [exact H|]. constructor; [exact I|exact H]. Qed.

Lemma vf_leaf w : (forall acc, snd (vspine P w acc) = acc \/ exists args, snd (vspine P w acc) = cons_app args acc) -> VF w.
Proof.
  intros Hv s B acc _ _ _ _ _ Hacc. destruct (Hv acc) as [->|[args ->]]; [exact Hacc|exact (cons_app_ok args acc Hacc)].
Qed.

Lemma vf_proj p w args : VF w -> VF (Taccu (TAproj p w) args).
Proof.
  intros IH s B acc hs HL Hw _ Hy Hacc. inversion Hw as [| | | | | |? ? Ha Hwargs]; subst.
  inversion Ha as [| | | | |? ? Hw' Ht' _| |]; subst.
  rewrite LazyReadbackFacts.trbw_accu in Hy. cbn [LazyReadback.trbw_atom] in Hy.
  destruct (LazyReadback.trbw w) as [tw|] eqn:Ew; [|discriminate].
  destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate]. apply some_eq in Hy.
  pose proof (pfrag_of' wfΣ translated hs) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans s) (IL.Iproj p tw) xs (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym Hy)) as (th & targs & Es & Hna & Eh & Exs').
  pose proof pf as pf'. pose proof HL as HL'. rewrite Es in pf', HL'.
  destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L th targs Hna pf' HL') as (pfh & HLh & Hargs).
  destruct (LazyEngineFrag.ts_inv_proj declarations tb lvl 0 th p tw (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (pr & c0 & -> & -> & Ep).
  destruct (LazyEngineTyped.origin_spine hs Es eq_refl I) as [h [spine [U [-> [eh [_ hh]]]]]].
  destruct (OriginSyntactic.tred_proj_inv eh) as (u & pars & sx & c1 & -> & ->).
  destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) hh) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  rewrite LazyReflect.lv_proj in HLh. apply Forall_cons_iff in HLh as [HLp HLh']. apply Forall_cons_iff in HLh' as [HLi HLc].
  cbn [vspine]. apply (IH c1 _ _ hc HLc Hw' Ht' Ew). constructor; [|exact (cons_app_ok args acc Hacc)].
  pose proof (VGView.L_inv P Γ FO _ HLp) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
  cbn [vframe_ok]. rewrite Ep. change (LazyFront.tb_proj_of T) with (LazyFront.tb_proj_of tb). rewrite Hi. split; assumption.
Qed.

Lemma vframe_ok_case_frame ci pars pr brs rho :
  case_frame_ok (declarations := declarations) P Γ (case_frame P ci pars pr brs rho) -> ok (case_frame P ci pars pr brs rho).
Proof.
  intros H. unfold case_frame in *. destruct (LazyFront.tb_inst_of _ _) as [u o]. destruct (split_pars o _) as [pv pinv].
  exact H.
Qed.

Lemma vf_switch ci pars pr w brs rho args : VF w -> VF (Taccu (TAswitch ci pars pr w brs rho) args).
Proof.
  intros IH s B acc hs HL Hw _ Hy Hacc. inversion Hw as [| | | | | |? ? Ha Hwargs]; subst.
  inversion Ha as [| | | | | |? ? ? ? ? ? Hw' Ht' _ _ _ _|]; subst.
  rewrite LazyReadbackFacts.trbw_accu, LazyReadbackFacts.trbw_aswitch in Hy.
  destruct (LazyReadback.trbw w) as [tw|] eqn:Ew; [|discriminate].
  destruct (LazyReadback.trbws rho) as [es|] eqn:Ees; [|discriminate].
  destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate]. apply some_eq in Hy.
  cbn [vspine]. destruct (VGView.frozen P ci); [exact (cons_app_ok args acc Hacc)|].
  pose proof (pfrag_of' wfΣ translated hs) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans s) (ILDecode.switch_term es ci pars pr tw brs) xs
    (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? E; unfold ILDecode.switch_term in E; discriminate E)
    ltac:(intros ? E; unfold ILDecode.switch_term in E; discriminate E) (eq_sym Hy)) as (th & targs & Es & Hna & Eh & _).
  pose proof pf as pf'. pose proof HL as HL'. rewrite Es in pf', HL'.
  destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L th targs Hna pf' HL') as (pfh & HLh & _).
  pose proof Eh as Eh0. unfold ILDecode.switch_term in Eh.
  destruct (LazyEngineFrag.ts_inv_case declarations tb lvl 0 th _ _ _ _ _ (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh)
    as (ci0 & p0 & c0 & brs0 & -> & Ec0 & _).
  destruct (LazyEngineTyped.origin_spine hs Es eq_refl I) as [h [spine [U [-> [eh [_ hh]]]]]].
  destruct (OriginSyntactic.tred_case_inv eh) as (p1 & c1 & brs1 & -> & _ & Ec1 & _).
  pose proof (PCUICNormalCaseComplete.typing_case_scrutinee hh) as hc.
  assert (HLc : Forall L (LazyFront.leaves_at lvl declarations 0 (trans c1))).
  { apply Forall_forall. intros l Hl. apply (proj1 (Forall_forall _ _) HLh). rewrite LazyReflect.lv_case.
    right; right. rewrite !in_app_iff. rewrite Ec1. auto 6. }
  rewrite Ec1 in Ec0.
  apply (IH c1 _ _ hc HLc Hw' Ht' (eq_trans Ew (f_equal Some Ec0))). constructor; [|exact (cons_app_ok args acc Hacc)].
  apply vframe_ok_case_frame. exists ci, pars, pr, brs, rho, es, ci0, p0, (trans c1), brs0.
  split; [reflexivity|]. split; [exact Ees|]. split; [rewrite <- Ec1; exact pfh|]. split; [rewrite <- Ec1; exact HLh|].
  rewrite <- Ec1, Eh0, Ec0, <- Ec1. reflexivity.
Qed.

Lemma vf_afix r fp args : VF r -> VF (Taccu (TAfix r fp) args).
Proof.
  intros IH s B acc hs HL Hw _ Hy Hacc. inversion Hw as [| | | | | |? ? Ha Hwargs]; subst.
  inversion Ha as [| | | |? mfix rho i pre d0 Hr Hfx Hpre Ed Hlpre Hnc| | |]; subst.
  rewrite LazyReadbackFacts.trbw_accu, LazyReadbackFacts.trbw_afix in Hy.
  destruct (LazyReadback.trbw r) as [tr|] eqn:Er; [|discriminate].
  destruct (LazyReadback.trbw (Tfix mfix rho i)) as [yf|] eqn:Ef; [|discriminate].
  destruct (LazyReadback.trbws pre) as [tpre|] eqn:Epre; [|discriminate].
  destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate]. apply some_eq in Hy.
  pose proof Ef as Ef'. rewrite LazyReadbackFacts.trbw_fix in Ef'.
  destruct (LazyReadback.trbws rho) as [es|] eqn:Ees; [|discriminate]. apply some_eq in Ef'. subst yf.
  rewrite ILStepCalc.dsubst_fix in Ef, Hy.
  set (Yf := IL.Ifix (ILStepCalc.fix_dec es mfix) i) in *.
  assert (Hflat : IL.mkIApps (IL.Iapp (IL.mkIApps Yf tpre) tr) xs = IL.mkIApps Yf (tpre ++ tr :: xs)).
  { rewrite <- IL.mkIApps_snoc, <- IL.mkIApps_app, <- app_assoc. reflexivity. }
  rewrite Hflat in Hy.
  cbn [vspine]. unfold ILRed.fix_rel_ok. rewrite Ed. destruct (ILRed.fd_rel_ok d0) eqn:Erel;
    [|exact (cons_app_ok _ acc Hacc)].
  destruct (Hnc (VGView.FM_fix P Γ FO) eq_refl) as [_ Hnt].
  pose proof (pfrag_of' wfΣ translated hs) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans s) Yf _ (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? E; discriminate E) ltac:(intros ? E; discriminate E) (eq_sym Hy)) as (th & targs & Es & Hna & Eh & Etargs).
  pose proof pf as pf'. pose proof HL as HL'. rewrite Es in pf', HL'.
  destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L th targs Hna pf' HL') as (pfh & HLh & Hargs).
  pose proof (LazyReadbackFacts.trbws_length _ _ Epre) as Elp.
  assert (Hn : nth_error (map (ts 0) targs) #|pre| = Some tr).
  { rewrite <- Etargs, nth_error_app2 by lia. replace (#|pre| - #|tpre|) with 0 by lia. reflexivity. }
  rewrite nth_error_map in Hn. destruct (nth_error targs #|pre|) as [x0|] eqn:Ex0; [|discriminate].
  cbn [option_map] in Hn. apply some_eq in Hn.
  destruct (LazyReflect.ts_inv_fix declarations tb lvl 0 th _ i (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (mfix0 & -> & _).
  destruct (LazyEngineTyped.origin_spine hs Es eq_refl I) as [h [spine [U [Eh' [eh [ess hh]]]]]].
  rewrite <- ess, nth_error_map in Ex0. destruct (nth_error spine #|pre|) as [arg|] eqn:Earg; [|discriminate].
  cbn [option_map] in Ex0. apply some_eq in Ex0. subst x0.
  rewrite Eh' in hs. pose proof (fst (OriginReady.spine_argument_typing hs Earg)) as harg.
  assert (HLx : Forall L (LazyFront.leaves_at lvl declarations 0 (trans (aa_arg arg)))).
  { rewrite <- ess in Hargs. apply LazyReflect.Forall_map_inv in Hargs.
    exact (proj2 (proj1 (Forall_forall _ _) Hargs arg (nth_error_In _ _ Earg))). }
  apply (IH (aa_arg arg) _ _ harg HLx Hr Hnt (eq_trans Er (f_equal Some (eq_sym Hn)))).
  constructor; [exact I|exact (cons_app_ok args acc Hacc)].
Qed.

Theorem vspine_frames_ok : forall w, VF w.
Proof.
  fix IH 1. intros w. destruct w as [t rho|f args skip|mfix rho i|ope th|r np bt prho fs|na vA vB|a args|].
  - apply vf_leaf. intros acc. cbn [vspine]. destruct t; cbn; auto.
  - apply vf_leaf. intros acc. cbn [vspine].
    destruct f; cbn; auto; destruct skip; cbn; auto.
    + destruct (LazyReadback.drop_lams _ _); cbn; auto.
    + destruct (nth_error _ _) as [d|]; cbn; auto. destruct (LazyReadback.drop_lams _ _); cbn; auto.
    + right. eexists. reflexivity.
  - apply vf_leaf. intros acc. left. reflexivity.
  - apply vf_leaf. intros acc. left. reflexivity.
  - apply vf_leaf. intros acc. cbn [vspine]. destruct (LazyFront.tb_ctor_of _ _) as [[i k] u]. right. eexists. reflexivity.
  - apply vf_leaf. intros acc. left. reflexivity.
  - destruct a as [g|r|w|na d0 A b rho|r fp|p w|ci pars pr w brs rho|w].
    + apply vf_leaf. intros acc. cbn [vspine]. unfold atom_view.
      destruct (GIdx.gidx_leb _ g); [right; eexists; reflexivity|].
      destruct (LazyFront.tb_atom_of _ g); try (right; eexists; reflexivity); left; reflexivity.
    + apply vf_leaf. intros acc. cbn [vspine]. destruct (LazyFront.tb_ctor_of _ _) as [[i k] u]. right. eexists. reflexivity.
    + intros s B acc _ _ Hw _ _ Hacc. inversion Hw as [| | | | | |? ? Ha _]; subst.
      inversion Ha as [| |? ? _ _| | | | |]; subst. cbn [vspine]. destruct t; exact (cons_app_ok args acc Hacc).
    + apply vf_leaf. intros acc. left. reflexivity.
    + apply vf_afix, IH.
    + apply vf_proj, IH.
    + apply vf_switch, IH.
    + intros s B acc _ _ Hw _ _ Hacc. inversion Hw as [| | | | | |? ? Ha _]; subst.
      inversion Ha as [| | | | | | |? ? ? Hp]; subst. cbn [vspine]. exact (cons_app_ok args acc Hacc).
  - intros s B acc _ _ Hw. inversion Hw.
Qed.

End SpineOk.

(** ** 7. Any list of good frames; [plug_holds] *)

Section Plug.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation origin := (vorigin (Σ := Σ) (declarations := declarations)).
Local Abbreviation frames_of := (pframes_of Σ declarations).

(** The extra facts at every case frame of a [frames_of] derivation. *)
Fixpoint frames_letfree {P Γ x K t} (D : frames_of P Γ x K t) {struct D} : Prop :=
  match D with
  | pfr_nil => True
  | pfr_app _ _ _ _ _ D' => frames_letfree D'
  | pfr_proj _ _ _ _ _ _ D' => frames_letfree D'
  | pfr_fix _ _ _ _ _ _ _ _ _ _ D' => frames_letfree D'
  | pfr_case ci p brs mdecl idecl _ _ _ _ _ _ _ _ D' =>
      case_letfree ci p brs mdecl idecl /\ frames_letfree D'
  end.

(** The decode facts at every case frame of a [frames_of] derivation
    ([case_decodes]; D5′ drop: no let-freeness). *)
Fixpoint frames_decoded {P Γ x K t} (D : frames_of P Γ x K t) {struct D} : Prop :=
  match D with
  | pfr_nil => True
  | pfr_app _ _ _ _ _ D' => frames_decoded D'
  | pfr_proj _ _ _ _ _ _ D' => frames_decoded D'
  | pfr_fix _ _ _ _ _ _ _ _ _ _ D' => frames_decoded D'
  | pfr_case ci p brs _ _ pars pinvs pred brs' _ _ _ _ D' =>
      case_decodes P Γ ci p brs (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') /\
      frames_decoded D'
  end.

(** The inner terms of a typed [frames_of] are typed. *)
Lemma frames_sub_typing {P Γ} : forall x K t (D : frames_of P Γ x K t) A, typing Σ Γ t A -> ∥ ∑ B, typing Σ Γ x B ∥.
Proof.
  pose proof HS as (wfΣ & _ & _).
  fix IH 4. intros x K t D A ht. destruct D as [|vs args K t _ D|p u pars s K t D|fixapp na sA sB A0 B0 f K t _ D
    |ci p brs mdecl idecl pars pinvs pred brs' K t _ _ D].
  - constructor. exists A. exact ht.
  - destruct (IH _ _ _ D A ht) as [(C & hC)]. destruct (PCUICAnnotatedSpine.annotated_mkApps_head hC) as [U hU].
    constructor. exists U. exact hU.
  - destruct (IH _ _ _ D A ht) as [(C & hC)].
    destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) hC) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    constructor. eexists. exact hc.
  - destruct (IH _ _ _ D A ht) as [(C & hC)]. destruct (inversion_tApp (wfΣ := wfΣ) hC) as (_ & _ & _ & ha).
    constructor. eexists. exact ha.
  - destruct (IH _ _ _ D A ht) as [(C & hC)].
    constructor. eexists. exact (PCUICNormalCaseComplete.typing_case_scrutinee hC).
Qed.

(** **The frame-by-frame plug.**  Any list of good frames, read through
    [frames_of], plugged on a value with an origin at the innermost term. *)
Theorem vplug_frames_origin n P Γ : forall x K t (D : frames_of P Γ x K t) A h B v',
  frames_letfree D -> Forall (vframe_ok (declarations := declarations) P Γ) K -> typing Σ Γ t A ->
  origin P Γ x B h -> vplug n P K h = Some v' -> ∥ origin P Γ t A v' ∥.
Proof.
  pose proof HS as (wfΣ & _ & _).
  fix IH 4. intros x K t D A h B v' Hx Hok ht Ho E.
  destruct D as [|vs args K t Hvs D|p u pars s K t D|fixapp na sA sB A0 B0 f K t Hf D
    |ci p brs mdecl idecl pars pinvs pred brs' K t Hdecl Hco D]; cbn [vplug] in E.
  - injection E as <-. constructor. exact (origin_retype HS ht Ho).
  - apply Forall_cons_iff in Hok as [_ Hok]. cbn [frames_letfree] in Hx.
    destruct (is_bot (plug_frame n P (FApp vs) h)) eqn:Eb; [discriminate|].
    destruct (frames_sub_typing _ _ _ D A ht) as [(C & hC)].
    destruct (plug_app HS n P Γ vs args x B h C Hvs Ho hC Eb) as [Ho'].
    exact (IH _ _ _ D A _ C v' Hx Hok ht Ho' E).
  - apply Forall_cons_iff in Hok as [Hp Hok]. cbn [frames_letfree] in Hx.
    destruct (is_bot (plug_frame n P (FProj p) h)) eqn:Eb; [discriminate|].
    destruct (frames_sub_typing _ _ _ D A ht) as [(C & hC)].
    destruct (plug_proj HS n P Γ p u pars s x B h C Ho hC Hp Eb) as [Ho'].
    exact (IH _ _ _ D A _ C v' Hx Hok ht Ho' E).
  - apply Forall_cons_iff in Hok as [_ Hok]. cbn [frames_letfree] in Hx.
    destruct (is_bot (plug_frame n P (FFix fixapp) h)) eqn:Eb; [discriminate|].
    destruct (frames_sub_typing _ _ _ D A ht) as [(C & hC)].
    destruct (plug_fix HS n P Γ fixapp na sA sB A0 B0 f x B h C Hf Ho hC Eb) as [Ho'].
    exact (IH _ _ _ D A _ C v' Hx Hok ht Ho' E).
  - apply Forall_cons_iff in Hok as [Hc Hok]. cbn [frames_letfree] in Hx. destruct Hx as [Hx0 Hx].
    destruct (is_bot (plug_frame n P (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h))
      eqn:Eb; [discriminate|].
    destruct (frames_sub_typing _ _ _ D A ht) as [(C & hC)].
    destruct (plug_case HS n P Γ ci p brs mdecl idecl pars pinvs pred brs' x B h C Hdecl Hco Hx0 Ho hC Hc Eb) as [Ho'].
    exact (IH _ _ _ D A _ C v' Hx Hok ht Ho' E).
Qed.

(** The same on [frames_decoded] (D5′ drop): any case frame, let-bearing or not. *)
Theorem vplug_frames_origin_d n P Γ : forall x K t (D : frames_of P Γ x K t) A h B v',
  frames_decoded D -> Forall (vframe_ok (declarations := declarations) P Γ) K -> typing Σ Γ t A ->
  origin P Γ x B h -> vplug n P K h = Some v' -> ∥ origin P Γ t A v' ∥.
Proof.
  pose proof HS as (wfΣ & _ & _).
  fix IH 4. intros x K t D A h B v' Hx Hok ht Ho E.
  destruct D as [|vs args K t Hvs D|p u pars s K t D|fixapp na sA sB A0 B0 f K t Hf D
    |ci p brs mdecl idecl pars pinvs pred brs' K t Hdecl Hco D]; cbn [vplug] in E.
  - injection E as <-. constructor. exact (origin_retype HS ht Ho).
  - apply Forall_cons_iff in Hok as [_ Hok]. cbn [frames_decoded] in Hx.
    destruct (is_bot (plug_frame n P (FApp vs) h)) eqn:Eb; [discriminate|].
    destruct (frames_sub_typing _ _ _ D A ht) as [(C & hC)].
    destruct (plug_app HS n P Γ vs args x B h C Hvs Ho hC Eb) as [Ho'].
    exact (IH _ _ _ D A _ C v' Hx Hok ht Ho' E).
  - apply Forall_cons_iff in Hok as [Hp Hok]. cbn [frames_decoded] in Hx.
    destruct (is_bot (plug_frame n P (FProj p) h)) eqn:Eb; [discriminate|].
    destruct (frames_sub_typing _ _ _ D A ht) as [(C & hC)].
    destruct (plug_proj HS n P Γ p u pars s x B h C Ho hC Hp Eb) as [Ho'].
    exact (IH _ _ _ D A _ C v' Hx Hok ht Ho' E).
  - apply Forall_cons_iff in Hok as [_ Hok]. cbn [frames_decoded] in Hx.
    destruct (is_bot (plug_frame n P (FFix fixapp) h)) eqn:Eb; [discriminate|].
    destruct (frames_sub_typing _ _ _ D A ht) as [(C & hC)].
    destruct (plug_fix HS n P Γ fixapp na sA sB A0 B0 f x B h C Hf Ho hC Eb) as [Ho'].
    exact (IH _ _ _ D A _ C v' Hx Hok ht Ho' E).
  - apply Forall_cons_iff in Hok as [Hc Hok]. cbn [frames_decoded] in Hx. destruct Hx as [Hx0 Hx].
    destruct (is_bot (plug_frame n P (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs') h))
      eqn:Eb; [discriminate|].
    destruct (frames_sub_typing _ _ _ D A ht) as [(C & hC)].
    destruct (plug_case_d HS n P Γ ci p brs pars pinvs pred brs' x B h C Hx0 Ho hC Hc Eb) as [Ho'].
    exact (IH _ _ _ D A _ C v' Hx Hok ht Ho' E).
Qed.


(** Every frame of a held forced value's view is good. *)
Lemma view_frames_ok n P Γ v t h K :
  holds P Γ v t -> VGWhnf.vwhnfc n P v = Some v -> vview P v = (h, K) ->
  Forall (vframe_ok (declarations := declarations) P Γ) K.
Proof.
  intros Hh E Hv. pose proof HS as (wfΣ & hInj & translated).
  destruct (held_canon HS Hh) as [(w & B & hw & HLw & Hx & _)].
  destruct (holds_unpack HS Hh) as (Hc & Htw & _).
  destruct (VGWhnf.held_typed HS P Γ v t Hh) as [[Bt ht]].
  destruct (VGWhnf.whnfc_holds HS n P Γ t Bt v v ht Hh E) as [Hnt _].
  destruct (inst_at HS P Γ Hc (typing_wf_local hw)) as [FO _].
  pose proof (vspine_frames_ok wfΣ translated P Γ FO v w B [] hw HLw Htw Hnt Hx (Forall_nil _)) as H.
  unfold vview in Hv. rewrite Hv in H. exact H.
Qed.

(** **VL5' (v6.8), [plug_prefix_holds]**, for case frames with
    [case_letfree] (see [frames_letfree]). *)
Theorem plug_prefix_holds_c : forall n P Γ v t h K1 K2 x t0' t1 A v',
  holds P Γ v t -> VGWhnf.vwhnfc n P v = Some v -> vview P v = (h, K1 ++ K2) ->
  holds P Γ x t0' -> forall (D : frames_of P Γ t0' K1 t1), frames_letfree D -> typing Σ Γ t1 A ->
  vplug n P K1 x = Some v' -> ∥ origin P Γ t1 A v' ∥.
Proof.
  intros n P Γ v t h K1 K2 x t0' t1 A v' Hh E Hv Hx D HD ht Ep. pose proof HS as (wfΣ & _ & _).
  pose proof (view_frames_ok n P Γ v t h _ Hh E Hv) as Hok. apply Forall_app in Hok as [Hok _].
  destruct (frames_sub_typing _ _ _ D A ht) as [(B & hB)].
  assert (Ho : origin P Γ t0' B x) by (exists t0'; split; [exact Hx|exact (cumul_Refl typing Σ Γ Conv t0' B hB)]).
  exact (vplug_frames_origin n P Γ _ _ _ D A x B v' HD Hok ht Ho Ep).
Qed.

(** **VL5″ (WP-Q Q3), [plug_suffix_holds]**: the outermost frames [K2],
    any case frame ([frames_decoded]; D5′ drop, WP-urp-u8fix). *)
Theorem plug_suffix_holds_c : forall n P Γ v t h K1 K2 x t0' t2 A v',
  holds P Γ v t -> VGWhnf.vwhnfc n P v = Some v -> vview P v = (h, K1 ++ K2) ->
  holds P Γ x t0' -> forall (D : frames_of P Γ t0' K2 t2), frames_decoded D -> typing Σ Γ t2 A ->
  vplug n P K2 x = Some v' -> ∥ origin P Γ t2 A v' ∥.
Proof.
  intros n P Γ v t h K1 K2 x t0' t2 A v' Hh E Hv Hx D HD ht Ep. pose proof HS as (wfΣ & _ & _).
  pose proof (view_frames_ok n P Γ v t h _ Hh E Hv) as Hok. apply Forall_app in Hok as [_ Hok].
  destruct (frames_sub_typing _ _ _ D A ht) as [(B & hB)].
  assert (Ho : origin P Γ t0' B x) by (exists t0'; split; [exact Hx|exact (cumul_Refl typing Σ Γ Conv t0' B hB)]).
  exact (vplug_frames_origin_d n P Γ _ _ _ D A x B v' HD Hok ht Ho Ep).
Qed.

(** **VL5, [plug_holds]** on the view's own frames, any case frame
    ([frames_decoded]; D5′ drop, WP-urp-u8fix). *)
Theorem plug_holds_c : forall n P Γ v t h K x t0' t' A v',
  holds P Γ v t -> VGWhnf.vwhnfc n P v = Some v -> vview P v = (h, K) ->
  holds P Γ x t0' -> forall (D : frames_of P Γ t0' K t'), frames_decoded D -> typing Σ Γ t' A ->
  vplug n P K x = Some v' -> ∥ origin P Γ t' A v' ∥.
Proof.
  intros n P Γ v t h K x t0' t' A v' Hh E Hv Hx D HD ht Ep. pose proof HS as (wfΣ & _ & _).
  pose proof (view_frames_ok n P Γ v t h _ Hh E Hv) as Hok.
  destruct (frames_sub_typing _ _ _ D A ht) as [(B & hB)].
  assert (Ho : origin P Γ t0' B x) by (exists t0'; split; [exact Hx|exact (cumul_Refl typing Σ Γ Conv t0' B hB)]).
  exact (vplug_frames_origin_d n P Γ _ _ _ D A x B v' HD Hok ht Ho Ep).
Qed.

End Plug.
