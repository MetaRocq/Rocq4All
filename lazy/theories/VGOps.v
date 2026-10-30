(* Distributed under the terms of the MIT license. *)
(** * VGOps.v — the flag-generic copy of [ValueOps.v] (machine runs at
    [vF P]; [holds_of_ired] takes the run at [vF P]).
    The original header follows.

    ValueOps.v — WP-V3: the remaining clauses of spec v6.1 on V2's instance

    Part 1: typed conversion moved between the types of a term ([cv]), and
    its congruence along an annotated application spine ([cv_mkApps]).
    Part 2: [rep_of_ired], the generic "a machine operation's result
    holds": a well-formed result whose decoding is an IL reduct of the
    code of a typed term [S] holds a term convertible to [S] (V2's
    [force_step] for any operation).
    Part 3: [apply] ([vapply], [apply_holds], [apply_mono]).
    Part 4: [inject] ([vinject], [inject_holds]).
    Part 5: fuel and the fast test ([whnf_mono], [load_mono], [fast_decode],
    [load_total]). *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICClosedTyp
  PCUICWeakeningTyp PCUICWfUniverses PCUICAlphaAdmissible PCUICAnnotatedSpine.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine LazyReadback LazyReadbackFacts LazyReflect
  LazyFrontOk LazyFrontFacts LazyFrontEnv LazyFrontTotal LazyEngineProofs LazyEngineImpl LazyEngineTyped
  OriginSyntactic ValueDepth.
From MetaRocq.Lazy Require ValueTyped ValueTypedSubst ValueTypedRowsEval ValueTypedInst.
From MetaRocq.Lazy Require Import OriginTyped ValueOrigin ValueRep VGInstance.
#[local] Arguments existT [A]%_type_scope P%_function_scope x _.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Part 1 — conversion at every type of the left side, and its congruence *)

Section Cv.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition cv (Γ : context) (x y : term) : Type :=
  forall U, typing Σ Γ x U -> cumulSpec0 typing Σ Γ Conv x y U.

Lemma cv_of {Γ x y B} : cumulSpec0 typing Σ Γ Conv x y B -> cv Γ x y.
Proof.
  intros c U hU. pose proof (fst (cumul_typing wfΣ Γ Conv x y B c)) as hxB.
  exact (conversion_along_cumul_path Γ Conv x y B U (typing_unique_path wfΣ Γ x B U hxB hU) c).
Qed.

Lemma cv_refl {Γ x B} : typing Σ Γ x B -> cv Γ x x.
Proof. intros h. apply (cv_of (B := B)). exact (cumul_Refl typing Σ Γ Conv x B h). Qed.

Lemma cv_app {Γ na sA sB A B f f' a a' T} : typing Σ Γ (tApp na sA sB A B f a) T ->
  cv Γ f f' -> cv Γ a a' -> cv Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a').
Proof.
  intros h hf ha. destruct (inversion_tApp (wfΣ := wfΣ) h) as (hj & hB & hft & hat).
  apply (cv_of (B := B {0 := a})).
  eapply cumul_App;
    [reflexivity|apply compare_sort_refl|exact (typing_wf_sort wfΣ (unlift_TypUniv hj))
    |apply compare_sort_refl|exact (typing_wf_sort wfΣ hB)|exact hj| | |exact (hf _ hft)|exact (ha _ hat)].
  - apply cumul_Refl. exact (unlift_TypUniv hj).
  - apply cumul_Refl. exact hB.
Qed.

(** An argument record with its argument replaced. *)
Definition with_arg (a : app_annot) (x : term) : app_annot :=
  mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) x.

Lemma cv_mkApps {Γ} : forall args xs, All2 (fun a x => cv Γ a.(aa_arg) x) args xs ->
  forall f f' T, typing Σ Γ (mkApps f args) T -> cv Γ f f' ->
  cv Γ (mkApps f args) (mkApps f' (map2 with_arg args xs)).
Proof.
  induction 1 as [|a x args xs hax _ IH]; intros f f' T h hf; cbn; [exact hf|].
  apply (IH _ _ T h). destruct (annotated_mkApps_head (args := args) (f := mkApp a f) h) as [U hU].
  unfold mkApp, with_arg. cbn. exact (cv_app hU hf hax).
Qed.

Lemma map_aa_arg_with_arg : forall args xs, #|args| = #|xs| -> map aa_arg (map2 with_arg args xs) = xs.
Proof. induction args as [|a args IH]; intros [|x xs] E; cbn in *; try discriminate; [reflexivity|]. f_equal. auto. Qed.

End Cv.

(** ** Part 2 — [rep_of_ired] removed (GF-1: no callers; results hold by the closure typing) *)

(** ** Part 3 — [apply] *)

(** The machine's order is reflexive on every value: recursion through a
    thunk's suspension is structural ([Thunk.force th] unfolds to a
    subterm of [th]). *)
Fixpoint tle_refl (v : ILLazyMachine.tvalue) {struct v} : ILLazyMono.tle v v :=
  let go := fix go (l : list ILLazyMachine.tvalue) : ILLazyMono.tles l l :=
    match l with
    | [] => ILLazyMono.tles_nil
    | x :: l => ILLazyMono.tles_cons x x l l (tle_refl x) (fun h => h) (go l)
    end in
  match v with
  | ILLazyMachine.Tclos t rho => ILLazyMono.tle_clos t rho rho (go rho)
  | ILLazyMachine.Tpap f args skip => ILLazyMono.tle_pap f f args args skip (tle_refl f) (go args)
  | ILLazyMachine.Tfix mfix rho i => ILLazyMono.tle_fix mfix rho rho i (go rho)
  | ILLazyMachine.Tthunk ope th =>
      match ope with
      | (og, p, e) => ILLazyMono.tle_thunk og p e e th th (go e) (tle_refl (Thunk.Thunk.force th))
      end
  | ILLazyMachine.Tblock r np bt prho fs => ILLazyMono.tle_block r np bt prho prho fs fs (go prho) (go fs)
  | ILLazyMachine.Tprod na vA vB => ILLazyMono.tle_prod na vA vA vB vB (tle_refl vA) (tle_refl vB)
  | ILLazyMachine.Taccu a args => ILLazyMono.tle_accu a a args args (tle_atom_refl a) (go args)
  | ILLazyMachine.Tbot => ILLazyMono.tle_bot ILLazyMachine.Tbot
  end
with tle_atom_refl (a : ILLazyMachine.tatom) {struct a} : ILLazyMono.tle_atom a a :=
  let go := fix go (l : list ILLazyMachine.tvalue) : ILLazyMono.tles l l :=
    match l with
    | [] => ILLazyMono.tles_nil
    | x :: l => ILLazyMono.tles_cons x x l l (tle_refl x) (fun h => h) (go l)
    end in
  match a with
  | ILLazyMachine.TAid g => ILLazyMono.tla_id g
  | ILLazyMachine.TActor r => ILLazyMono.tla_ctor r
  | ILLazyMachine.TAclos v => ILLazyMono.tla_clos v v (tle_refl v)
  | ILLazyMachine.TAlet na d A b rho => ILLazyMono.tla_let na d A b rho rho (go rho)
  | ILLazyMachine.TAfix r fp => ILLazyMono.tla_fix r r fp fp (tle_refl r) (tle_refl fp)
  | ILLazyMachine.TAproj p v => ILLazyMono.tla_proj p v v (tle_refl v)
  | ILLazyMachine.TAswitch ci pars pr v brs rho => ILLazyMono.tla_switch ci pars pr v v brs rho rho (tle_refl v) (go rho)
  | ILLazyMachine.TAapp v => ILLazyMono.tla_app v v (tle_refl v)
  end.

Fixpoint tles_refl (l : list ILLazyMachine.tvalue) : ILLazyMono.tles l l :=
  match l with
  | [] => ILLazyMono.tles_nil
  | x :: l => ILLazyMono.tles_cons x x l l (tle_refl x) (fun h => h) (tles_refl l)
  end.

Definition vapply (n : nat) (P : vprog) (v : ILLazyMachine.tvalue) (vs : list ILLazyMachine.tvalue)
  : option ILLazyMachine.tvalue :=
  let w := ILLazyMachine.apply (vF P) (LazyFront.lp_mr (vp_P P)) ILLazyMachine.gr_none ILLazyMachine.hk_none n (vp_G P) v vs in
  if ILLazyMachine.is_bot w then None else Some w.

Lemma gtle_link F n n' P : n <= n' -> ILLazyMono.gtle (vlink F n P) (vlink F n' P).
Proof. intros H. apply ILLazyMono.tlink_mono, H. Qed.

(** Fix 3: every operation runs on the stored table, whatever its fuel. *)
Lemma gtle_G P : ILLazyMono.gtle (vp_G P) (vp_G P).
Proof. rewrite vp_G_vF. apply gtle_link, le_n. Qed.

Theorem apply_mono : forall n n' P d v vs v' u,
  n <= n' -> vapply n P v vs = Some v' -> vdec P d v' = Some u ->
  exists v'', vapply n' P v vs = Some v'' /\ vdec P d v'' = Some u.
Proof.
  intros n n' P d v vs v' u Hn. unfold vapply.
  pose proof (ILLazyMono.apply_mono (vF P) (LazyFront.lp_mr (vp_P P)) n n'
    (vp_G P) (vp_G P) v v vs vs Hn (gtle_G P) (tle_refl v) (tles_refl vs)) as Hle.
  set (w := ILLazyMachine.apply _ _ ILLazyMachine.gr_none ILLazyMachine.hk_none n _ v vs) in *. set (w' := ILLazyMachine.apply _ _ ILLazyMachine.gr_none ILLazyMachine.hk_none n' _ v vs) in *.
  destruct (ILLazyMachine.is_bot w) eqn:Eb; [discriminate|]. intros E. injection E as <-.
  rewrite (ILLazyTerm.is_bot_false _ (LazyEngineProofs.tle_not_bot w w' Hle (ILLazySound.is_bot_false w Eb))).
  intros Hd. exists w'. split; [reflexivity|]. unfold vdec, vdecode in *.
  destruct (LazyReadback.trbw w) as [x|] eqn:Ex; [|discriminate].
  rewrite (LazyReadbackFacts.trbw_mono w w' x Ex Hle). exact Hd.
Qed.

Section Inst.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).

Definition vorigin (P : vprog) (Γ : context) (t A : term) (v' : ILLazyMachine.tvalue) : Type :=
  ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A.

(** The program's facts at a context it knows. *)
Lemma inst_at : spec_env (Σ := Σ) (declarations := declarations) -> forall P Γ,
  vctx_ok declarations P Γ -> wf_local Σ Γ ->
  LazyFrontOk.front_ok declarations (trans_local Γ) lvl (vtbd P #|Γ|) (LazyFront.lp_rd (vp_P P))
    (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_body (vp_P P)) (vL P #|Γ|) /\
  ILMachine.mr_rd (LazyFront.lp_mr (vp_P P)) = LazyFront.lp_rd (vp_P P).
Proof.
  intros (wfΣ & hInj & translated) P Γ (Ed & Er & Γ0 & Δ & -> & Ec & HΔ) wfΓ. rewrite Ed in Er.
  pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0.
  destruct (prog_at_ext (vp_P P) Γ0 _ (f_HE wfΣ translated Γ0 wfΓ0) (f_FO wfΣ translated P Γ0 Er Ec wfΓ0)
    (f_mr P Er) (f_ng P Er) (f_body P Er) Δ HΔ) as [FO Emr].
  rewrite (vtbd_eq P Γ0 Ec), (vL_eq P Γ0 Ec) in FO. split; assumption.
Qed.

(** [holds], unpacked (the witness read at [Γ]: typed there and
    convertible to the held term, [rep_c_conv]) and packed. *)
Lemma holds_unpack (HS : spec_env (Σ := Σ) (declarations := declarations)) {P Γ v t} : holds P Γ v t ->
  vctx_ok declarations P Γ /\ ILLazyInv.twf (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) v /\
  ∥ ∑ r B, (ILLazyDecode.tdec v (canon (decls := declarations) (vtbd P #|Γ|) (trans r)) /\
          Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans r))) ×
    typing Σ Γ r B × cumulSpec0 typing Σ Γ Conv r t B ∥ /\ vdec P #|Γ| v = Some (trans t).
Proof.
  pose proof HS as (wfΣ & hInj & _).
  intros [Hc [Hw [[Hr] Hd]]]. pose proof Hc as [Ed _].
  destruct (rep_c_conv wfΣ hInj Hw Hr) as [X]. rewrite Ed in X. split; [exact Hc|].
  split; [exact (vtwf_twf P v Hw)|].
  split; [constructor; exact X|exact Hd].
Qed.

(** W3b-1: the [nb] invariant a held value carries (the typed machine's input). *)
Lemma holds_twf_nb {P Γ v t} : holds P Γ v t -> vtwf P v.
Proof. intros (_ & Hw & _). exact Hw. Qed.

Lemma holds_vwit {P Γ v t} : holds P Γ v t -> ∥ vwit Σ P Γ v t ∥.
Proof. intros (_ & _ & Hr & _). exact Hr. Qed.

Lemma holds_pack {P Γ v t} :
  vctx_ok declarations P Γ -> vtwf P v ->
  ∥ vwit Σ P Γ v t ∥ -> vdec P #|Γ| v = Some (trans t) ->
  holds P Γ v t.
Proof. intros Hc Hw Hr Hd. split; [exact Hc|]. split; [exact Hw|]. split; [exact Hr|exact Hd]. Qed.

(** The arguments of a typed annotated application are typed at their domains. *)
Lemma args_typed {Γ} : forall args f T, typing Σ Γ (mkApps f args) T ->
  All (fun a => typing Σ Γ a.(aa_arg) a.(aa_dom)) args.
Proof.
  induction args as [|a args IH]; intros f T ht; constructor.
  - cbn in ht. destruct (annotated_mkApps_head ht) as [U hU]. unfold mkApp in hU.
    exact (snd (snd (snd (PCUICNormalSound.inversion_App_parts hU)))).
  - exact (IH _ _ ht).
Qed.

(** The witnesses of a list of held values, as a typed spine of the machine
    ([vspine] at the annotations' domains, [vty_retype]). *)
Lemma collect (HS : spec_env (Σ := Σ) (declarations := declarations)) {P Γ} : forall args vs,
  All (fun a => typing Σ Γ a.(aa_arg) a.(aa_dom)) args ->
  Forall2 (fun v a => holds P Γ v a) vs (map aa_arg args) ->
  Forall (vtwf P) vs /\
  ∥ ∑ xs, All2 (fun a x => cv (Σ := Σ) Γ a.(aa_arg) x) args xs ×
      ValueTyped.vspine Σ (vp_decls P) (vtbd P) (vL P) Γ vs (map2 with_arg args xs) ∥.
Proof.
  pose proof HS as (wfΣ & hInj & _).
  induction args as [|a args IH]; intros vs Ht H; inversion H as [|v a' vs' as' Hv Hvs E1 E2]; subst.
  - split; [constructor|]. constructor. exists []. split; constructor.
  - inversion Ht as [|? ? ha Hts]; subst.
    destruct Hv as (_ & Hw & [Hr] & _). destruct (vwit_typed wfΣ hInj Hw (sq Hr)) as [(s & B & hv & hs & cst)].
    destruct (IH vs' Hts Hvs) as [Hws [(xs & Hcv & Hsp)]].
    pose proof (cv_of wfΣ (cumul_Sym typing Σ Γ Conv s (aa_arg a) B cst)) as cas.
    split; [constructor; assumption|]. constructor. exists (s :: xs). split; [constructor; assumption|].
    cbn [map2]. constructor; [|exact Hsp]. cbn [with_arg aa_arg aa_dom].
    apply (ValueTypedRowsEval.vty_retype wfΣ hInj _ _ _ hv).
    exact (snd (cumul_typing wfΣ Γ Conv _ _ _ (cas _ ha))).
Qed.

Lemma Forall2_tdecs {vs xs} (f : term -> IL.il) (R : term -> Prop) :
  Forall2 (fun v x => ILLazyDecode.tdec v (f x) /\ R x) vs xs -> ILLazyDecode.tdecs vs (map f xs).
Proof. induction 1 as [|v x vs xs [H _] _ IH]; constructor; assumption. Qed.

(** W3b-1: the typed [apply] ([vty_apply_at]) and the readback of its
    typed result ([holds_of_vty]). *)
Theorem apply_holds : spec_env (Σ := Σ) (declarations := declarations) -> forall n P Γ f args A v vs v',
  typing Σ Γ (mkApps f args) A -> holds P Γ v f ->
  Forall2 (fun v a => holds P Γ v a) vs (map aa_arg args) ->
  vapply n P v vs = Some v' ->
  ∥ vorigin P Γ (mkApps f args) A v' ∥.
Proof.
  intros HS n P Γ f args A v vs v' ht Hv Hvs Ha. pose proof HS as (wfΣ & hInj & translated).
  pose proof (typing_wf_local ht) as wfΓ.
  destruct Hv as (Hc & Hw & [Hr] & _). destruct (vwit_typed wfΣ hInj Hw (sq Hr)) as [(sf & Bf & hvf & hf & csf)].
  destruct (collect HS args vs (args_typed args f A ht) Hvs) as [Hws [(xs & Hcv & Hsp)]].
  set (S := mkApps sf (map2 with_arg args xs)).
  pose proof (cv_mkApps wfΣ args xs Hcv f sf A ht (cv_of wfΣ (cumul_Sym typing Σ Γ Conv sf f Bf csf))) as cS.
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

End Inst.

(** ** Part 5 — fuel, the fast test, and the totality of [load] *)

(** [whnf] is forcing: it does not read its fuel (a suspension runs at the
    fuel of its creation). *)
Theorem whnf_mono : forall n n' P d v v' u,
  n <= n' -> vwhnf' n P v = Some v' -> vdec P d v' = Some u ->
  exists v'', vwhnf' n' P v = Some v'' /\ vdec P d v'' = Some u.
Proof. intros n n' P d v v' u _ H1 H2. exists v'. split; [exact H1|exact H2]. Qed.

(** The fast test: the instance's first version answers [false] (sound;
    the kernel's code+environment comparison reads the thunks' ghosts,
    which extraction erases, so it needs a run-time tag: V6). *)
Definition vfast (P : vprog) (v w : ILLazyMachine.tvalue) : bool := false.

Theorem fast_decode : forall P d v w, vfast P v w = true -> vdec P d v = vdec P d w.
Proof. discriminate. Qed.

Lemma vdec_thunk P d F n P0 c : vdec P d (vthunk F n P0 c) = Some (LazyReadback.il_to_tterm (vtbd P d) 0 (ILDecode.dsubst [] 0 c)).
Proof. unfold vdec, vdecode, vthunk. rewrite LazyReadbackFacts.trbw_thunk, LazyReadbackFacts.trbws_nil. reflexivity. Qed.

Theorem load_mono : forall delta (declarations : Ast.Env.global_declarations) n n' Γ ts P vs,
  n <= n' -> vload delta n declarations Γ ts = Some (P, vs) ->
  exists P' vs', vload delta n' declarations Γ ts = Some (P', vs') /\
    forall d, map (vdec P' d) vs' = map (vdec P d) vs.
Proof.
  intros delta decls n n' Γ ts P vs Hn E. destruct (vload_inv _ _ _ _ _ _ _ E) as (P0 & Er & -> & ->).
  pose proof (LazyFrontOk.reduce_front_mono n n' decls Γ (goal_of ts) P0 Hn Er) as Er'.
  set (P' := mkvprog P0 decls Γ n' (goal_of ts) delta).
  exists P', (map (fun t => vthunk (vF P') n' P0 (vcode P0 decls t)) ts).
  split; [rewrite vload_eq; rewrite Er'; reflexivity|].
  intros d. rewrite !map_map. apply map_ext. intros t. rewrite !vdec_thunk. reflexivity.
Qed.

Section LoadTotal.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.

(** On a NONEMPTY typed goal list (typing gives the context's well
    formedness; for the empty list the spec's premise does not, gap G9). *)
Theorem load_total_ne : spec_env (Σ := Σ) (declarations := declarations) -> forall delta Γ ts As,
  All2 (fun t A => typing Σ Γ t A) ts As -> ts <> [] ->
  EngineSpec.request_cofree declarations (trans_local Γ) (map trans ts) ->
  exists n P vs, vload delta n declarations (trans_local Γ) (map trans ts) = Some (P, vs).
Proof.
  intros (wfΣ & hInj & translated) delta Γ ts As HT Hne Hcf.
  destruct HT as [|t A ts' As' ht HT']; [contradiction|].
  pose proof (typing_wf_local ht) as wfΓ.
  pose proof (LazyEngineImpl.front_env wfΣ translated (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ translated) Γ wfΓ) as EF.
  assert (pf : LazyFrontOk.pfrag declarations (goal_of (map trans (t :: ts'))) = true).
  { change (goal_of (map trans (t :: ts'))) with (Ast.mkApps (Ast.tSort Sort.type0) (map trans (t :: ts'))).
    apply LazyEngineTyped.pfrag_mkApps_intro; [reflexivity|].
    constructor; [exact (LazyEngineTyped.pfrag_agree wfΣ Γ t A ht declarations translated)|].
    clear - gcc HT' wfΣ translated. induction HT' as [|t' A' ts As ht' _ IH]; constructor; [|exact IH].
    exact (LazyEngineTyped.pfrag_agree wfΣ Γ t' A' ht' declarations translated). }
  destruct (LazyFrontOk.reduce_front_total declarations (trans_local Γ) _ EF pf
    (LazyFrontRaw.front_cofree_of _ _ _ (LazyEngineImpl.EnvRawWf.env_raw_of wfΣ translated) EF pf
      (LazyFrontRaw.request_cofree_goal _ _ _ _ Hcf))) as (n0 & P0 & HP).
  destruct (HP n0 (le_n _)) as (Er & _ & _).
  set (P := mkvprog P0 declarations (trans_local Γ) n0 (goal_of (map trans (t :: ts'))) delta).
  exists n0, P, (map (fun x => vthunk (vF P) n0 P0 (vcode P0 declarations x)) (map trans (t :: ts'))).
  rewrite vload_eq. rewrite Er. reflexivity.
Qed.

End LoadTotal.
