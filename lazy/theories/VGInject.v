(* Distributed under the terms of the MIT license. *)
(** * VGInject.v — the flag-generic copy of [ValueInject.v] (WP-V2 §14,
    D2): suspensions and witnesses well formed at the machine flags
    [vF P]; statements otherwise verbatim.

    Original header: [inject] and [inject_holds] (spec v6.6.1)

    [vinject P d env t]: the thunk of [t]'s strict code at depth [#|env|]
    (the environment's indices are the code's [Irel]s, the context's are
    hypothesis atoms read through [vtbd P d]) over [env] — the kernel's
    `mk_clos (usubs_consv env e) t`.  [None] when the program does not
    know a leaf of [t] or the code is not scoped (checked: no proof input
    at run time).

    [inject_holds] by the third way (v6.6, `Red1aSubst.v` §6): the
    witnesses [rs] of the environment — an assumption's value's own
    witness, a let's value's [subst0 rs' b] (its value is [inject]'s thunk
    of the body, [env_lets]) — make [subst0 rs t] a witness of the thunk
    ([tdec] of a thunk is its code under the environment's decodings,
    [tr_subst]), typed at [subst0 ts T] and convertible to [subst0 ts t]
    ([held_at_typing]); the held term is the thunk's readback, a reduct of
    the witness ([holds_of_ired] at the identity reduction). *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICSubslet.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound.
From IL2 Require Thunk.
From MetaRocq.Lazy Require LazyFront LazyFrontFacts LazyFrontTotal LazyReflect LazyEngineProofs ValueDepth VGView OriginSyntactic.
From MetaRocq.Lazy Require Import ValueOrigin ValueRep VGInstance VGOps Red1aSubst VGWhnf.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** 1. The operation *)

(** WP-KP item 1c: membership through the program's indexes
    ([LazyFront.lp_ix], pinned to [lindex_of] of its lists by
    [lp_ix_eq]), where it scanned the lists; E1: a constructor through its
    entry ([LazyFront.ctor_memb]).  [memb_at_lists] is the old test,
    implied by it ([memb_at_lists_of]). *)
Definition memb_at (P0 : LazyFront.lazy_prog) (k : nat) (l : LazyFront.leaf) : bool :=
  let ix := LazyFront.lp_ix P0 in
  match l with
  | LazyFront.Latom (LazyFront.AHyp j) =>
      Nat.ltb j k || LazyFront.ix_has LazyFront.akey LazyFront.eqb_latom (LazyFront.ix_atoms ix) (LazyFront.AHyp (j - k))
  | LazyFront.Latom a => LazyFront.ix_has LazyFront.akey LazyFront.eqb_latom (LazyFront.ix_atoms ix) a
  | LazyFront.Lctor i n u => LazyFront.ctor_memb P0 i n u
  | LazyFront.Lind i b => LazyFront.ix_has LazyFront.ikey LazyFront.eq_ind (LazyFront.ix_inds ix) (i, b)
  | LazyFront.Linst u o => LazyFront.ix_has LazyFront.ukey LazyFront.eq_inst (LazyFront.ix_insts ix) (u, o)
  | LazyFront.Lproj p => LazyFront.ix_has LazyFront.pkey LazyFront.eq_proj (LazyFront.ix_projs ix) p
  | LazyFront.Lbad => false
  end.

Definition memb_at_lists (Ls : LazyFront.lists) (k : nat) (l : LazyFront.leaf) : bool :=
  match l with
  | LazyFront.Latom (LazyFront.AHyp j) =>
      Nat.ltb j k || existsb (LazyFront.eqb_latom (LazyFront.AHyp (j - k))) (LazyFront.l_atoms Ls)
  | LazyFront.Latom a => existsb (LazyFront.eqb_latom a) (LazyFront.l_atoms Ls)
  | LazyFront.Lctor i n u => existsb (LazyFront.eq_ctor (i, n, u)) (LazyFront.l_ctors Ls)
  | LazyFront.Lind i b => existsb (LazyFront.eq_ind (i, b)) (LazyFront.l_inds Ls)
  | LazyFront.Linst u o => existsb (LazyFront.eq_inst (u, o)) (LazyFront.l_insts Ls)
  | LazyFront.Lproj p => existsb (LazyFront.eq_proj p) (LazyFront.l_projs Ls)
  | LazyFront.Lbad => false
  end.

Lemma memb_at_lists_of P0 k l : memb_at P0 k l = true -> memb_at_lists (LazyFront.lp_lists P0) k l = true.
Proof.
  unfold memb_at. rewrite (LazyFront.lp_ix_eq P0).
  destruct l as [[]| | | | |]; cbn [LazyFront.lindex_of LazyFront.ix_atoms LazyFront.ix_inds
    LazyFront.ix_insts LazyFront.ix_projs memb_at_lists];
    rewrite ?(LazyFrontFacts.ix_has_of _ LazyFrontFacts.eqb_latom_iff),
            ?(LazyFrontFacts.ix_has_of _ LazyFrontFacts.eq_ind_iff),
            ?(LazyFrontFacts.ix_has_of _ LazyFrontFacts.eq_inst_iff),
            ?(LazyFrontFacts.ix_has_of _ LazyFrontFacts.eq_proj_iff); try exact (fun h => h).
  intros H. apply LazyFrontFacts.ctor_memb_sound in H.
  apply (LazyFrontFacts.existsb_eqa_In _ LazyFrontFacts.eq_ctor_iff), H.
Qed.

Lemma existsb_in {X} (f : X -> X -> bool) (Hf : forall x y, f x y = true <-> x = y) x l :
  existsb (f x) l = true -> In x l.
Proof. intros H. apply existsb_exists in H as (y & Hy & E). apply Hf in E. subst. exact Hy. Qed.

Lemma memb_at_lists_sound Ls k l : memb_at_lists Ls k l = true -> ValueDepth.L_at (LazyFrontFacts.tbl_mem Ls) k l.
Proof.
  destruct l as [a| | | | |]; cbn; try discriminate.
  - destruct a; cbn; intros H;
      try exact (existsb_in _ LazyFrontFacts.eqb_latom_iff _ _ H).
    apply orb_true_iff in H as [H|H]; [left; apply Nat.ltb_lt, H|].
    destruct (Nat.ltb_spec j k); [left; exact H0|right; split; [exact H0|]].
    exact (existsb_in _ LazyFrontFacts.eqb_latom_iff _ _ H).
  - intros H. exact (existsb_in _ LazyFrontFacts.eq_ctor_iff _ _ H).
  - intros H. exact (existsb_in _ LazyFrontFacts.eq_ind_iff _ _ H).
  - intros H. exact (existsb_in _ LazyFrontFacts.eq_inst_iff _ _ H).
  - intros H. exact (existsb_in _ LazyFrontFacts.eq_proj_iff _ _ H).
Qed.

Lemma memb_at_sound P0 k l : memb_at P0 k l = true -> ValueDepth.L_at (LazyFrontFacts.tbl_mem (LazyFront.lp_lists P0)) k l.
Proof. intros H. apply memb_at_lists_sound, memb_at_lists_of, H. Qed.

Definition icode (P : vprog) (d k : nat) (t : Ast.term) : IL.il :=
  LazyFront.trans_at (vp_decls P) (vtbd P d) (LazyFront.front_level (vp_decls P)) LazyFront.strict_policy k t.

Definition vinject (P : vprog) (d : nat) (env : list ILLazyMachine.tvalue) (t : Ast.term) : option ILLazyMachine.tvalue :=
  let c := icode P d #|env| t in
  if forallb (memb_at (vp_P P) (d - #|vp_ctx P|))
       (LazyFront.leaves_at (LazyFront.front_level (vp_decls P)) (vp_decls P) #|env| t)
     && IL.iclosed #|env| c && IL.ifix_ok c
  then Some (VGView.vsusp P c env) else None.

Lemma vinject_inv P d env t v : vinject P d env t = Some v ->
  v = VGView.vsusp P (icode P d #|env| t) env /\
  Forall (vL P d) (LazyFront.leaves_at (LazyFront.front_level (vp_decls P)) (vp_decls P) #|env| t) /\
  IL.iclosed #|env| (icode P d #|env| t) = true /\ IL.ifix_ok (icode P d #|env| t) = true.
Proof.
  unfold vinject. destruct (forallb _ _) eqn:E1; [|discriminate].
  destruct (IL.iclosed _ _) eqn:E2; [|discriminate]. destruct (IL.ifix_ok _) eqn:E3; [|discriminate].
  intros [= <-]. split; [reflexivity|]. split; [|split; reflexivity].
  apply Forall_forall. intros l Hl. eapply forallb_forall in E1; [|exact Hl]. unfold vL. exact (memb_at_sound _ _ _ E1).
Qed.

(** ** 2. The suspension: decoding and well-formedness *)

Section Susp.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).

Local Abbreviation twfn P := (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).

(** W3c-1: at the non-block fragment ([vholds]' [twf_nb]; [G_link_ok_nb], [whnf_sound_nb]). *)
Lemma vsusp_twf P Γ c env : vctx_ok declarations P Γ ->
  Forall (twfn P) env -> IL.iclosed #|env| c = true -> IL.ifix_ok c = true ->
  twfn P (VGView.vsusp P c env).
Proof.
  intros Hc Henv Hcl Hfx. pose proof Hc as (Ed & Er & _). rewrite Ed in Er.
  unfold VGView.vsusp. constructor; [exact Henv|split; assumption|].
  rewrite Thunk.Thunk.force_delay.
  set (w := ILLazyMachine.whnf _ _ ILLazyMachine.gr_none ILLazyMachine.hk_none _ _ _ _).
  destruct (ILLazyMachine.is_bot w) eqn:Eb.
  - left. destruct w; try discriminate. reflexivity.
  - right. pose proof (ILLazySound.is_bot_false _ Eb) as Hne.
    destruct (ILLazySound.whnf_sound_nb _ _ _ _ _ (vF_ired_nb P _ _) _ _ _ env (f_vG P Er) Henv Hcl Hfx Hne) as (Hw & Hnt & Hdw).
    split; [exact Hw|]. split; [exact (LazyEngineProofs.not_thunk _ Hnt)|].
    intros T HT. inversion HT as [| | |p0 e0 th0 es Hes Hc0 E1 E2| | | |]; subst. exact (Hdw es Hes).
Qed.

(** W3c-1: [icode] is the code of its term ([code_at]; W3-PLAN §1.3's [code_at_icode]). *)
Lemma code_at_icode P Γ k k' t : k = k' ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at (LazyFront.front_level (vp_decls P)) (vp_decls P) k (trans t)) ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ k' (icode P #|Γ| k (trans t)) t.
Proof.
  intros <- HL. split; [|split; [exact HL|apply ValueTypedInst.nmh_trans_at]].
  unfold icode, ValueTyped.tsd. apply LazyReflect.strip_tr.
Qed.

(** W3c-1: a suspension of a code in a typed environment, at the program's table, is
    closure-typed at the instance of the code's term ([ValueTypedInst.loaded_vsusp_vty]). *)
Lemma vsusp_vty_at : forall P Γ c env Δ s t0 A, vctx_ok declarations P Γ -> wf_local Σ Γ ->
  Forall (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
    (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) env ->
  IL.iclosed #|env| c = true -> IL.ifix_ok c = true ->
  ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ env s Δ ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ #|Δ| c t0 -> typing Σ (Γ ,,, Δ) t0 A ->
  ∥ ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ (VGView.vsusp P c env) (subst0 s t0) (subst0 s A) ∥.
Proof.
  intros P Γ c env Δ s t0 A Hc wfΓ henv hcl hfx hs hcode ht.
  destruct (vty_G_at HS P Γ Hc wfΓ) as [hG [hGt]].
  pose proof HS as (wfΣ & hInj & translated).
  destruct Hc as (Ed & Er & Γ0 & Δ0 & EΓ & Ec & _).
  subst Γ. pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0.
  pose proof (vF_ired_nb P (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) as HrP.
  revert henv hs hcode hG hGt HrP.
  destruct P as [P0 d c0 fu g dl Gon HGon G HG dc Hdc]; cbn [vF vp_decls vp_ctx vp_P vp_fuel vp_goal vp_G vp_delta] in *. subst d c0.
  intros henv hs hcode hG hGt HrP.
  constructor. unfold VGView.vsusp; cbn [vF vp_P vp_fuel vp_G vp_delta].
  exact (ValueTypedInst.loaded_vsusp_vty wfΣ hInj translated fu Γ0 g P0 Er wfΓ0
    _ _ (LazyFront.lp_F P0) (LazyFront.lp_glob P0)
    HrP _ fu G c env Δ s t0 A hG henv hcl hfx hGt hs hcode ht).
Qed.

(** W3b-5: [vsusp_vty_at] at any thunk forcing to the machine's run at any fuel
    ([ValueTypedInst.loaded_vthunk_vty]). *)
Lemma vthunk_vty_at : forall P Γ n c env th Δ s t0 A, vctx_ok declarations P Γ -> wf_local Σ Γ ->
  Forall (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
    (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) env ->
  IL.iclosed #|env| c = true -> IL.ifix_ok c = true ->
  Thunk.Thunk.force th = ILLazyMachine.whnf (vF P) (LazyFront.lp_mr (vp_P P)) ILLazyMachine.gr_none
    ILLazyMachine.hk_none n (vp_G P) c env ->
  ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ env s Δ ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ #|Δ| c t0 -> typing Σ (Γ ,,, Δ) t0 A ->
  ∥ ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ (ILLazyMachine.Tthunk (None, c, env) th) (subst0 s t0) (subst0 s A) ∥.
Proof.
  intros P Γ n c env th Δ s t0 A Hc wfΓ henv hcl hfx Eth hs hcode ht.
  destruct (vty_G_at HS P Γ Hc wfΓ) as [hG [hGt]].
  pose proof HS as (wfΣ & hInj & translated).
  destruct Hc as (Ed & Er & Γ0 & Δ0 & EΓ & Ec & _).
  subst Γ. pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0.
  pose proof (vF_ired_nb P (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) as HrP.
  revert henv hs hcode hG hGt HrP Eth.
  destruct P as [P0 d c0 fu g dl Gon HGon G HG dc Hdc]; cbn [vF vp_decls vp_ctx vp_P vp_fuel vp_goal vp_G vp_delta] in *. subst d c0.
  intros henv hs hcode hG hGt HrP Eth.
  constructor.
  exact (ValueTypedInst.loaded_vthunk_vty wfΣ hInj translated fu Γ0 g P0 Er wfΓ0
    _ _ (LazyFront.lp_F P0) (LazyFront.lp_glob P0)
    HrP _ n G c env th Δ s t0 A hG henv hcl hfx hGt Eth hs hcode ht).
Qed.

(** W3b-3: [vsusp_vty_at] pinned ([ValueInject.vsusp_vty_rb]'s twin): the suspension's derivation
    reads back as the instance of the code's term at the readback of the environment's derivation. *)
Lemma vsusp_vty_rb : forall P Γ c env Δ s t0 A, vctx_ok declarations P Γ -> wf_local Σ Γ ->
  Forall (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
    (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) env ->
  IL.iclosed #|env| c = true -> IL.ifix_ok c = true ->
  forall hs : ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ env s Δ,
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ #|Δ| c t0 -> typing Σ (Γ ,,, Δ) t0 A ->
  ∥ ∑ h : ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ (VGView.vsusp P c env) (subst0 s t0) (subst0 s A),
      ValueTypedReadback.rb h = subst0 (ValueTypedReadback.rbs hs) t0 ∥.
Proof.
  intros P Γ c env Δ s t0 A Hc wfΓ henv hcl hfx hs hcode ht.
  destruct (vty_G_at HS P Γ Hc wfΓ) as [hG [hGt]].
  pose proof HS as (wfΣ & hInj & translated).
  destruct Hc as (Ed & Er & Γ0 & Δ0 & EΓ & Ec & _).
  subst Γ. pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0.
  pose proof (vF_ired_nb P (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))) as HrP.
  revert henv hs hcode hG hGt HrP.
  destruct P as [P0 d c0 fu g dl Gon HGon G HG dc Hdc]; cbn [vF vp_decls vp_ctx vp_P vp_fuel vp_goal vp_G vp_delta] in *. subst d c0.
  intros henv hs hcode hG hGt HrP.
  constructor. unfold VGView.vsusp; cbn [vF vp_P vp_fuel vp_G vp_delta].
  exists (ValueTypedInst.loaded_vsusp_vty wfΣ hInj translated fu Γ0 g P0 Er wfΓ0
    _ _ (LazyFront.lp_F P0) (LazyFront.lp_glob P0)
    HrP _ fu G c env Δ s t0 A hG henv hcl hfx hGt hs hcode ht).
  reflexivity.
Qed.

Lemma vsusp_tdec P c env es : ILLazyDecode.tdecs env es -> IL.iclosed #|env| c = true ->
  ILLazyDecode.tdec (VGView.vsusp P c env) (ILDecode.dsubst es 0 c).
Proof. intros Hes Hcl. unfold VGView.vsusp. constructor; assumption. Qed.

Local Abbreviation canon P Γ t := (canon (decls := declarations) (vtbd P #|Γ|) (trans t)).

(** The code of the substituted term is the code under the witnesses' codes. *)
Lemma icode_subst P (Γ : context) (rs : list term) (t : term) : vp_decls P = declarations ->
  forallb (fun r => IL.iclosed 0 (canon P Γ r)) rs = true ->
  ILDecode.dsubst (map (fun r => canon P Γ r) rs) 0 (icode P #|Γ| #|rs| (trans t)) = canon P Γ (subst0 rs t).
Proof.
  intros Ed Hcl. unfold ILDecode.dsubst, icode. rewrite Ed, LazyReflect.strip_tr.
  unfold ValueOrigin.canon. rewrite OriginSyntactic.tred_trans_subst.
  pose proof (LazyReflect.tr_subst declarations (vtbd P #|Γ|) (LazyFront.front_level declarations) (trans t) (map trans rs) 0 0)
    as E. cbn [Nat.add] in E. rewrite length_map, Nat.add_0_r, map_map in E. rewrite E; [reflexivity|].
  rewrite forallb_map. exact Hcl.
Qed.

End Susp.

(** ** 3. The environment's witnesses *)

Section Env.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation canon P Γ t := (canon (decls := declarations) (vtbd P #|Γ|) (trans t)).
Local Abbreviation twf P := (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).

Definition env_holds_i (P : vprog) (Γ Ξ : context) (env : list ILLazyMachine.tvalue) (ts : list term) : Prop :=
  #|env| = #|ts| /\
  forall i d v t, nth_error Ξ i = Some d -> decl_body d = None ->
    nth_error env i = Some v -> nth_error ts i = Some t -> holds P Γ v t.

Definition env_lets_i (P : vprog) (d : nat) (Ξ : context) (env : list ILLazyMachine.tvalue) : Prop :=
  forall i decl b, nth_error Ξ i = Some decl -> decl_body decl = Some b ->
    nth_error env i = vinject P d (skipn (S i) env) (trans b).

(** W3c-1: the environment is closure-typed ([ValueTyped.vtys]) at witnesses [rs] held of
    [ts] ([held_at]): an assumption's value at its own witness, retyped at the instance of the
    slot's type ([vty_retype], the type from [held_subslet]); a let's value — [inject]'s
    suspension of the body — at [subst0 rs b] ([vsusp_vty_at], the kernel's closure term). *)
Lemma env_witnesses P Γ : vctx_ok declarations P Γ -> forall Ξ env ts, wf_local Σ (Γ ,,, Ξ) ->
  env_holds_i P Γ Ξ env ts -> env_lets_i P #|Γ| Ξ env -> subslet Σ Γ ts Ξ ->
  ∥ ∑ rs, (#|rs| = #|env|) × held_at (Σ := Σ) Γ rs ts Ξ ×
     ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ env rs Ξ ∥ /\
  Forall (twf P) env.
Proof.
  intros Hc. pose proof Hc as (Ed & _). pose proof HS as (wfΣ & hInj & translated).
  induction Ξ as [|dcl Ξ IH]; intros env ts wfx [Hlen Hh] Hl Hs.
  - inversion Hs; subst. destruct env; [|discriminate]. split; [|constructor].
    constructor. exists []. split; [reflexivity|]. split; [|constructor].
    intros i r t decl _ _ E. destruct i; discriminate.
  - pose proof (wf_local_app_l _ _ _ wfx) as wΓ.
    destruct env as [|v0 env]; [inversion Hs; subst; discriminate|].
    assert (Hh' : env_holds_i P Γ Ξ env (tl ts)).
    { split; [destruct ts; [discriminate|cbn in *; lia]|]. intros i d v t Hd Hb Hv Ht.
      destruct ts as [|t0 ts]; [discriminate|]. exact (Hh (S i) d v t Hd Hb Hv Ht). }
    assert (Hl' : env_lets_i P #|Γ| Ξ env).
    { intros i decl b Hd Hb. exact (Hl (S i) decl b Hd Hb). }
    pose proof wfx as wfx0. cbn [app_context] in wfx0.
    inversion Hs as [|Ξ0 ts' na0 sT t0 T Hs' Ht0|Ξ0 ts' na0 sT b0 T Hs' Hb]; subst; cbn [tl] in Hh'; depelim wfx0.
    + (* assumption *)
      destruct (IH env ts' wfx0 Hh' Hl' Hs') as [[(rs & Elen & Hat & Hvs)] Hw].
      destruct (Hh 0 _ v0 t0 eq_refl eq_refl eq_refl eq_refl) as (_ & Hw0 & [Hr0] & _).
      destruct (vwit_typed wfΣ hInj Hw0 (sq Hr0)) as [(r & B & h & hB & cr)].
      assert (Hat' : held_at (Σ := Σ) Γ (r :: rs) (t0 :: ts') (Ξ ,, vass na0 sT T)).
      { intros [|i] r' t' decl Er Et Edcl; cbn in Er, Et, Edcl.
        - injection Er as <-. injection Et as <-. injection Edcl as <-. cbn. exists B. split; [exact (ValueTyped.vty_typing wfΣ hInj h)|exact cr].
        - exact (Hat i r' t' decl Er Et Edcl). }
      assert (El : #|r :: rs| = #|t0 :: ts'|) by (cbn in *; lia).
      destruct (held_subslet wfΣ wfx (held_subst_of_nth (Σ := Σ) El Hs Hat') Hs) as [hrs _].
      inversion hrs as [|? ? ? ? ? ? _ hr'|]; subst.
      split; [|constructor; assumption].
      constructor. exists (r :: rs). split; [cbn; lia|]. split; [exact Hat'|].
      eapply ValueTyped.vtys_ass; [exact Hvs|].
      exact (ValueTypedRowsEval.vty_retype wfΣ hInj _ _ _ h hr').
    + (* let *)
      destruct (IH env ts' wfx0 Hh' Hl' Hs') as [[(rs & Elen & Hat & Hvs)] Hw].
      pose proof (Hl 0 _ b0 eq_refl eq_refl) as Ev. cbn [nth_error skipn] in Ev. symmetry in Ev.
      destruct (vinject_inv _ _ _ _ _ Ev) as (-> & HLb & Hcl & Hfx).
      destruct (ValueTyped.vtys_length Hvs) as [l1 l2].
      pose proof (hb := l.1). cbn in hb.
      destruct (vsusp_vty_at HS P Γ _ env Ξ rs b0 T Hc wΓ Hw Hcl Hfx Hvs
                  (code_at_icode P Γ #|env| #|Ξ| b0 (eq_trans l1 l2) HLb) hb) as [hv].
      split; [|constructor; [exact (vsusp_twf HS P Γ _ env Hc Hw Hcl Hfx)|exact Hw]].
      constructor. exists (subst0 rs b0 :: rs). split; [cbn; lia|]. split.
      * intros [|i] r' t' decl Er Et Edcl; cbn in Er, Et, Edcl.
        -- injection Er as <-. injection Edcl as <-. reflexivity.
        -- exact (Hat i r' t' decl Er Et Edcl).
      * eapply ValueTyped.vtys_def; [exact Hvs|exact hv|].
        exact (cumul_Refl typing Σ _ Conv _ _ (ValueTyped.vty_typing wfΣ hInj hv)).
Qed.

(** **VL0b** (v6.6.1; W3c-1: on the closure typing).  The injected suspension is typed at
    [subst0 rs t] ([vsusp_vty_at]), which [held_at_typing] relates to [subst0 ts t]; the held
    term is its readback ([holds_of_vty]). *)
Theorem inject_holds : forall P Γ env ts Ξ t T v,
  vctx_ok declarations P Γ -> env_holds_i P Γ Ξ env ts -> env_lets_i P #|Γ| Ξ env ->
  subslet Σ Γ ts Ξ -> typing Σ (Γ ,,, Ξ) t T ->
  vinject P #|Γ| env (trans t) = Some v ->
  ∥ vorigin (Σ := Σ) (declarations := declarations) P Γ (subst0 ts t) (subst0 ts T) v ∥.
Proof.
  intros P Γ env ts Ξ t T v Hc Hh Hl Hs ht Ev. pose proof HS as (wfΣ & hInj & translated).
  pose proof (typing_wf_local ht) as wfx.
  pose proof (wf_local_app_l _ _ _ wfx) as wΓ.
  destruct (env_witnesses P Γ Hc Ξ env ts wfx Hh Hl Hs) as [[(rs & Elen & Hat & Hvs)] Hw].
  assert (Elen' : #|rs| = #|ts|) by (rewrite Elen; exact (proj1 Hh)).
  destruct (held_at_typing wfΣ Elen' Hat Hs ht) as (_ & _ & hS & cS).
  destruct (vinject_inv _ _ _ _ _ Ev) as (-> & HLt & Hcl & Hfx).
  destruct (ValueTyped.vtys_length Hvs) as [l1 l2].
  destruct (vsusp_vty_at HS P Γ _ env Ξ rs t T Hc wΓ Hw Hcl Hfx Hvs
              (code_at_icode P Γ #|env| #|Ξ| t (eq_trans l1 l2) HLt) ht) as [hv].
  pose proof (vsusp_twf HS P Γ _ env Hc Hw Hcl Hfx) as Hwv.
  destruct (holds_of_vty_full HS P Γ _ _ _ Hc wΓ Hwv hv) as [(Hu & c & _)].
  constructor. exists (ValueTypedReadback.rb hv). split; [exact Hu|].
  exact (cumul_Trans typing Σ Γ Conv _ _ _ _ (wf_local_closed_context wΓ) cS
           (PCUICNormalSound.conversion_retype wfΣ c hS)).
Qed.

End Env.

(** ** 4. [holds_clos] and its two clauses

    The spec lets the instance define [holds_clos] as the statements its
    consumers make about [apply] (`ValueSpec.v`, [holds_clos]'s comment:
    "every clause that consumes it is a statement about [apply], so the
    instance may define it as such").  It mentions [apply], [fresh] and
    [holds] only — not the driver's comparison (the reviewer's
    non-circularity check).  [closure_enter_holds] and
    [closure_subst_holds] are then its two projections.  A third,
    instance-internal clause (run 7, for [plug_holds]): the closure's
    readback, its [#|Δ|] binders dropped, is the canonical code of [b]
    at depth [#|Δ|], and [b]'s leaves are loaded (the plugged case's witness code is built from it,
    packet §13).  The content is
    [view_holds]' obligation to establish it for each closure the view
    builds (λ bodies, Π codomains, block bodies, case predicates and
    branches). *)

Definition vfresh_args (P : vprog) (d : nat) (Δ : context) : list ILLazyMachine.tvalue :=
  map (fun i => vfresh P (d + i)) (seq 0 #|Δ|).

Definition vholds_clos {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (decls : Ast.Env.global_declarations)
  (P : vprog) (Γ : context) (c : ILLazyMachine.tvalue) (Δ : context) (b : term) : Prop :=
  (forall n B v', assumptions Δ -> wf_local Σ (Γ ,,, Δ) -> typing Σ (Γ ,,, Δ) b B ->
     vapply n P c (vfresh_args P #|Γ| Δ) = Some v' ->
     ∥ vorigin (Σ := Σ) (declarations := decls) P (Γ ,,, Δ) b B v' ∥) /\
  (forall n vs ts C v', Forall2 (fun v t => vholds Σ decls P Γ v t) vs ts ->
     subslet Σ Γ (List.rev ts) Δ -> typing Σ Γ (subst0 (List.rev ts) b) C ->
     vapply n P c vs = Some v' ->
     ∥ vorigin (Σ := Σ) (declarations := decls) P Γ (subst0 (List.rev ts) b) C v' ∥) /\
  (exists U, LazyReadback.trbw c = Some U /\
     LazyReadback.drop_lams #|Δ| U =
       LazyFront.trans_at decls (vtbd P #|Γ|) (LazyFront.front_level decls) LazyFront.strict_policy #|Δ| (trans b) /\
     Forall (vL P #|Γ|) (LazyFront.leaves_at (LazyFront.front_level decls) decls #|Δ| (trans b))).

Section Clos.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.

Theorem closure_enter_holds : spec_env (Σ := Σ) (declarations := declarations) -> forall n P Γ Δ c b B v',
  vholds_clos Σ declarations P Γ c Δ b -> assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  typing Σ (Γ ,,, Δ) b B ->
  vapply n P c (vfresh_args P #|Γ| Δ) = Some v' ->
  ∥ vorigin (Σ := Σ) (declarations := declarations) P (Γ ,,, Δ) b B v' ∥.
Proof. intros _ n P Γ Δ c b B v' [H _]. exact (H n B v'). Qed.

Theorem closure_subst_holds : spec_env (Σ := Σ) (declarations := declarations) -> forall n P Γ Δ c b vs ts C v',
  vholds_clos Σ declarations P Γ c Δ b -> Forall2 (fun v t => vholds Σ declarations P Γ v t) vs ts ->
  subslet Σ Γ (List.rev ts) Δ -> typing Σ Γ (subst0 (List.rev ts) b) C ->
  vapply n P c vs = Some v' ->
  ∥ vorigin (Σ := Σ) (declarations := declarations) P Γ (subst0 (List.rev ts) b) C v' ∥.
Proof. intros _ n P Γ Δ c b vs ts C v' [_ [H _]]. exact (H n vs ts C v'). Qed.

End Clos.
