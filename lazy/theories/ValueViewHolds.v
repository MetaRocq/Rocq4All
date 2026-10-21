(* Distributed under the terms of the MIT license. *)
(** * ValueViewHolds.v — [view_holds] for the instance (WP-V3, item 1)

    The view of a held weak-head value [v] is a view of its annotated
    term [t].  The held invariant gives a witness [r] (at a context [Γr]
    of the program, convertible to [Γ]) whose code is [v]'s decoding and
    which reduces to [t].  Along the value's spine the witness is frozen
    ([ValueFrozen]), so the reduction is componentwise ([Red1aSpine]):
    every child value is held at the matching subterm of [t], with the
    matching subterm of [r] as its witness ([cw], [holds_of_cw]).

    - §1: the spec's view inductives over the instance's [holds] (the
      module re-declares the spec's and converts, as for [flex_head]).
    - §2: child witnesses.
    - §3: the frozen spine ([VHn]).
    - §4: the top level. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping
  PCUICClosedTyp PCUICAlphaAdmissible.
From MetaRocq.PCUIC Require PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono ILStepCalc.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine LazyReadback LazyReadbackFacts LazyReadbackTrans LazyReflect
  LazyFrontOk LazyFrontFacts LazyEngineProofs LazyAstLemmas LazyEngineFrag LazyEngineTyped LazyReadbackWhnf ValueDepth
  OriginSyntactic OriginReady.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueRep ValueInstance ValueOps ValueView ValueSteps ValueInject
  Red1aSpine.
From MetaRocq.Lazy Require ValueWhnf ValueFrozen Red1aCtx Normalization TemplateRed OriginSyntactic.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ILLazyMachine.

(** ** 1. The view inductives over the instance's [holds] *)

Section Mirror.
(* The generated recursors take minutes (and are not needed: the
   view facts are only built). *)
Local Unset Elimination Schemes.
Context {cf : checker_flags} (Σ : global_env_ext) (declarations : Ast.Env.global_declarations).
Local Abbreviation holds := (vholds Σ declarations).
Local Abbreviation holds_clos := (vholds_clos Σ declarations).

Definition vcase_of (P : vprog) (Γ : context) (ci : case_info) (p : predicate term) (brs : list (branch term))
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

Inductive vframes_of (P : vprog) (Γ : context) (x : term) : list (vframe tvalue) -> term -> Type :=
| vfr_nil : vframes_of P Γ x [] x
| vfr_app vs args K t :
    Forall2 (fun v a => holds P Γ v a) vs (map aa_arg args) ->
    vframes_of P Γ (mkApps x args) K t -> vframes_of P Γ x (FApp vs :: K) t
| vfr_proj p u pars s K t :
    vframes_of P Γ (tProj p u pars s x) K t -> vframes_of P Γ x (FProj p :: K) t
| vfr_fix fixapp na sA sB A B f K t :
    holds P Γ fixapp f ->
    vframes_of P Γ (tApp na sA sB A B f x) K t -> vframes_of P Γ x (FFix fixapp :: K) t
| vfr_case ci p brs mdecl idecl pars pinvs pred brs' K t :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    vcase_of P Γ ci p brs mdecl idecl pars pinvs pred brs' ->
    vframes_of P Γ (tCase ci p x brs) K t ->
    vframes_of P Γ x (FCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred brs' :: K) t.

Definition vblock_of (P : vprog) (Γ : context) (mfix : list (aname * tvalue * nat * tvalue))
  (mfix' : mfixpoint) : Type :=
  #|mfix| = #|mfix'| /\
  forall i na ty ra b d,
    nth_error mfix i = Some (na, ty, ra, b) -> nth_error mfix' i = Some d ->
    na = d.(dname) /\ ra = d.(rarg) /\ holds P Γ ty d.(dtype) /\
    holds_clos P Γ b (fix_context mfix') d.(dbody).

Inductive vhead_of (P : vprog) (Γ : context) : term -> vhead tvalue -> Type :=
| vho_sort s : vhead_of P Γ (tSort s) (HSort s)
| vho_prod na sA sB A B dom cod :
    holds P Γ dom A -> holds_clos P Γ cod [vass na sA A] B ->
    vhead_of P Γ (tProd na sA sB A B) (HProd na dom cod)
| vho_lambda na sA sB A B b dom body :
    holds P Γ dom A -> holds_clos P Γ body [vass na sA A] b ->
    vhead_of P Γ (tLambda na sA sB A B b) (HLambda na dom body)
| vho_level l : l < #|Γ| -> vhead_of P Γ (tRel (#|Γ| - 1 - l)) (HLevel l)
| vho_const c u : vhead_of P Γ (tConst c u) (HConst c u)
| vho_fix mfix mfix' idx : vblock_of P Γ mfix mfix' -> vhead_of P Γ (tFix mfix' idx) (HFix mfix idx)
| vho_cofix mfix mfix' idx : vblock_of P Γ mfix mfix' -> vhead_of P Γ (tCoFix mfix' idx) (HCoFix mfix idx)
| vho_case ci p c brs mdecl idecl pars pinvs pred cv brs' :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    vcase_of P Γ ci p brs mdecl idecl pars pinvs pred brs' -> holds P Γ cv c ->
    vhead_of P Γ (tCase ci p c brs) (HCase ci p.(puinst) pars (Some pinvs) (map decl_name p.(pcontext)) pred cv brs').

Definition vapp_frame (vs : list tvalue) (K : list (vframe tvalue)) : list (vframe tvalue) :=
  match vs with [] => K | _ => FApp vs :: K end.

Inductive vview_of (P : vprog) (Γ : context) (t : term) : vhead tvalue -> list (vframe tvalue) -> tvalue -> Type :=
| vvo_head x B h K hv :
    vhead_of P Γ x h -> typing Σ Γ x B -> holds P Γ hv x ->
    vframes_of P Γ x K t -> vview_of P Γ t h K hv
| vvo_ind i u args vs K hv :
    Forall2 (fun v a => holds P Γ v a) vs args ->
    vframes_of P Γ (tInd i u args) K t -> vview_of P Γ t (HInd i u) (vapp_frame vs K) hv
| vvo_construct i k u args vs K hv :
    Forall2 (fun v a => holds P Γ v a) vs args ->
    vframes_of P Γ (tConstruct i k u args) K t -> vview_of P Γ t (HConstruct i k u) (vapp_frame vs K) hv.

End Mirror.

(** ** 2. Child witnesses *)

Section Child.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : ValueInstance.spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Variables (P : vprog) (Γ Γr : context).
Hypotheses (Hc : vctx_ok declarations P Γ) (Hcr : vctx_ok declarations P Γr)
  (wΓ : wf_local Σ Γ) (wΓr : wf_local Σ Γr) (hconv : conv_ctx Σ Γ Γr).
Local Abbreviation tb := (vtbd P #|Γ|).
Local Abbreviation L := (vL P #|Γ|).
Local Abbreviation img := (LazyReadback.il_to_tterm (vtbd P #|Γ|) 0).
Local Abbreviation cnn x := (canon (decls := declarations) (vtbd P #|Γ|) (trans x)).
Local Abbreviation twf := (ILLazyInv.twf (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).

(** A child value [c], its witness [rc] (a subterm of the parent's
    witness, at [Γr]) and its held term [sc] (a subterm of the parent's
    held term). *)
Definition cw (c : tvalue) (rc sc : term) : Type :=
  twf c × (ILLazyDecode.tdec c (cnn rc) /\ Forall L (LazyFront.leaves_at lvl declarations 0 (trans rc))) ×
  (∑ B, typing Σ Γr rc B) × reds_a Σ Γr rc sc ×
  (exists U, LazyReadback.trbw c = Some U /\ img U = trans sc).

Lemma holds_of_cw c rc sc : cw c rc sc -> vholds Σ declarations P Γ c sc.
Proof.
  intros (Hw & [Hd HL] & (B & hr) & rs & (U & EU & EI)). pose proof Hc as (Ed & _).
  split; [exact Hc|]. split; [exact Hw|]. split.
  - constructor. exists Γr. split; [split; [exact Hcr|split; [exact wΓ|split; [exact wΓr|exact hconv]]]|].
    exists rc, B. rewrite Ed. split; [split; assumption|]. split; [exact hr|exact rs].
  - unfold vdec, vdecode. rewrite EU, EI. reflexivity.
Qed.

(** A list of children (arguments of an application). *)
Lemma args_cw : forall vs rs ss xs,
  Forall twf vs -> ILLazyDecode.tdecs vs xs -> xs = map (fun a => cnn a.(aa_arg)) rs ->
  Forall (fun a => Forall L (LazyFront.leaves_at lvl declarations 0 (trans a.(aa_arg)))) rs ->
  All (fun a => ∑ B, typing Σ Γr a.(aa_arg) B) rs ->
  Red1aSpine.args_reds (Σ := Σ) Γr rs ss ->
  (exists us, LazyReadback.trbws vs = Some us /\ map img us = map (fun a => trans a.(aa_arg)) ss) ->
  Forall2 (fun v a => vholds Σ declarations P Γ v a) vs (map aa_arg ss).
Proof.
  intros vs rs ss xs Hw Hd. revert rs ss.
  induction Hd as [|v vs x xs Hd1 Hds IH]; intros rs ss Ex HL Ht Hr (us & Eus & Eimg).
  - destruct rs; [|discriminate]. inversion Hr; subst. constructor.
  - destruct rs as [|a rs]; [discriminate|]. cbn in Ex. injection Ex as Ex Exs. subst x.
    inversion Hr as [|? a' ? ss' [Ea ra] Hr']; subst.
    apply Forall_cons_iff in Hw as [Hw1 Hws]. apply Forall_cons_iff in HL as [HL1 HLs].
    inversion Ht as [|? ? Ht1 Hts]; subst.
    rewrite LazyReadbackFacts.trbws_cons in Eus.
    destruct (LazyReadback.trbw v) as [u|] eqn:Eu; [|discriminate].
    destruct (LazyReadback.trbws vs) as [us'|] eqn:Eus'; [|discriminate]. injection Eus as <-.
    cbn [map] in Eimg. injection Eimg as Ei Eis.
    constructor.
    + apply (holds_of_cw _ a.(aa_arg)). split; [exact Hw1|]. split; [split; [exact Hd1|exact HL1]|]. split; [exact Ht1|].
      split; [exact ra|]. exists u. split; [exact Eu|exact Ei].
    + exact (IH Hws rs ss' eq_refl HLs Hts Hr' (ex_intro _ us' (conj eq_refl Eis))).
Qed.

End Child.

(** ** 3. The frozen spine *)

Lemma tmkApps_inj h l h' l' : Ast.mkApps h l = Ast.mkApps h' l' -> Ast.isApp h = false -> Ast.isApp h' = false ->
  h = h' /\ l = l'.
Proof.
  intros E Hh Hh'. destruct l as [|a l], l' as [|b l'].
  - split; [exact E|reflexivity].
  - change (Ast.mkApps h []) with h in E. rewrite ValueFrozen.tmkApps_cons in E by exact Hh'. subst h. discriminate.
  - change (Ast.mkApps h' []) with h' in E. rewrite ValueFrozen.tmkApps_cons in E by exact Hh. subst h'. discriminate.
  - rewrite !ValueFrozen.tmkApps_cons in E by assumption. injection E as -> -> ->. split; reflexivity.
Qed.

Section Spine.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : ValueInstance.spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Variables (P : vprog) (Γ Γr : context).
Hypotheses (Hc : vctx_ok declarations P Γ) (Hcr : vctx_ok declarations P Γr)
  (wΓ : wf_local Σ Γ) (wΓr : wf_local Σ Γr) (hconv : conv_ctx Σ Γ Γr).
Local Abbreviation tb := (vtbd P #|Γ|).
Local Abbreviation T := (LazyFront.lp_tb (vp_P P)).
Local Abbreviation L := (vL P #|Γ|).
Local Abbreviation img := (LazyReadback.il_to_tterm (vtbd P #|Γ|) 0).
Local Abbreviation ts := (LazyFront.trans_at declarations (vtbd P #|Γ|) lvl LazyFront.strict_policy).
Local Abbreviation cnn x := (canon (decls := declarations) (vtbd P #|Γ|) (trans x)).
Local Abbreviation twf := (ILLazyInv.twf (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).
Local Abbreviation holds := (vholds Σ declarations P Γ).

Lemma wfΣ : wf Σ. Proof. exact (fst HS). Qed.

Lemma Hlen : #|Γr| = #|Γ|.
Proof. symmetry. exact (Red1aCtx.conv_ctx_length hconv). Qed.

Lemma spine_args_typed {r B h spine} : typing Σ Γr r B -> r = mkApps h spine ->
  All (fun a => ∑ B, typing Σ Γr a.(aa_arg) B) spine.
Proof.
  intros hr ->.
  assert (G : forall l, (forall k a, nth_error l k = Some a -> ∑ B, typing Σ Γr a.(aa_arg) B) ->
    All (fun a => ∑ B, typing Σ Γr a.(aa_arg) B) l).
  { induction l as [|a l IH]; intros H; constructor; [exact (H 0 a eq_refl)|]. apply IH. intros k b E. exact (H (S k) b E). }
  apply G. intros k a E. exists a.(aa_dom). exact (fst (OriginReady.spine_argument_typing hr E)).
Qed.

Definition VHn (w : tvalue) : Type := forall r s acc t B,
  typing Σ Γr r B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans r)) -> twf w ->
  ILLazyInv.is_thunk w = false -> ILLazyDecode.tdec w (cnn r) ->
  (exists U, LazyReadback.trbw w = Some U /\ img U = trans s) ->
  reds_a Σ Γr r s -> frozen (Σ := Σ) Γr r -> vframes_of Σ declarations P Γ s acc t ->
  ∥ vview_of Σ declarations P Γ t (fst (vspine P w acc)) (snd (vspine P w acc)) (vhead_val P w) ∥.

Lemma spine_leaves (targs : list Ast.term) spine :
  targs = map (fun a => trans a.(aa_arg)) spine ->
  Forall (fun a => LazyFrontOk.pfrag declarations a = true /\ Forall L (LazyFront.leaves_at lvl declarations 0 a)) targs ->
  Forall (fun a => Forall L (LazyFront.leaves_at lvl declarations 0 (trans a.(aa_arg)))) spine.
Proof.
  intros -> H. apply Forall_map_inv in H. eapply Forall_impl; [exact H|]. cbn. intros a [_ h]. exact h.
Qed.

(** The arguments of a frozen spine node, held (the frame [FApp]). *)
Lemma frame_app vs spine l' x acc t :
  Forall twf vs -> ILLazyDecode.tdecs vs (map (fun a => cnn a.(aa_arg)) spine) ->
  Forall (fun a => Forall L (LazyFront.leaves_at lvl declarations 0 (trans a.(aa_arg)))) spine ->
  All (fun a => ∑ B, typing Σ Γr a.(aa_arg) B) spine ->
  Red1aSpine.args_reds (Σ := Σ) Γr spine l' ->
  (exists us, LazyReadback.trbws vs = Some us /\ map img us = map (fun a => trans a.(aa_arg)) l') ->
  vframes_of Σ declarations P Γ (mkApps x l') acc t ->
  vframes_of Σ declarations P Γ x (cons_app vs acc) t.
Proof.
  intros Hw Hd HL Ht Hr Hu Hf. destruct vs as [|v vs].
  - pose proof (ILLazyDecode.tdecs_length _ _ Hd) as El. destruct spine; [|discriminate].
    destruct l'; [exact Hf|]. exfalso. inversion Hr.
  - apply vfr_app with (args := l'); [|exact Hf].
    exact (args_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ _ _ _ Hw Hd eq_refl HL Ht Hr Hu).
Qed.

Lemma vh_proj p w0 args : VHn w0 -> VHn (Taccu (ILLazyMachine.TAproj p w0) args).
Proof.
  intros IH r s acc t B hr HL Hw Ht Hd (U & EU & EI) rs Hz Hfr. pose proof HS as (wfΣ' & hInj & translated).
  inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
  inversion Ha as [| | | | |? ? Hw0 Ht0 _| |]; subst.
  assert (Hd2 : exists tw tas, ILLazyDecode.tdec w0 tw /\ ILLazyDecode.tdecs args tas /\
    IL.mkIApps (IL.Iproj p tw) tas = cnn r).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2]. inversion Hda as [| | | | |? ? tw Hdw E3 E4| |].
    exists tw, tas. subst. split; [exact Hdw|split; [exact Hds|reflexivity]]. }
  clear Hd. destruct Hd2 as (tw & tas & Hdw & Hds & ETr).
  pose proof (pfrag_of' (decls := declarations) (Σ := Σ) wfΣ' translated hr) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans r) (IL.Iproj p tw) tas (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym ETr)) as (th & targs & Es & Hna & Eh & Etas).
  pose proof pf as pf'. pose proof HL as HL'. rewrite Es in pf', HL'.
  destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L th targs Hna pf' HL') as (pfh & HLh & Hargs').
  destruct (LazyEngineFrag.ts_inv_proj declarations tb lvl 0 th p tw (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (q & c0 & -> & -> & Ep).
  destruct (LazyEngineTyped.origin_spine hr Es eq_refl I) as [h [spine [U' [-> [eh [ess hh]]]]]].
  destruct (OriginSyntactic.tred_proj_inv eh) as (u & pars & sr & c1 & -> & ->).
  destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ') hh) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  rewrite LazyReflect.lv_proj in HLh. apply Forall_cons_iff in HLh as [_ HLh']. apply Forall_cons_iff in HLh' as [_ HLc].
  destruct (reds_mkApps_frozen wfΣ' Γr (tProj q u pars sr c1) eq_refl spine s Hz rs) as (h' & l' & -> & rh & rl & Hzh).
  destruct (reds_proj_frozen wfΣ' _ _ _ _ _ _ _ Hzh rh) as (c1' & -> & rc).
  pose proof (frozen_proj_inner _ _ _ _ _ _ Hzh) as Hzc.
  rewrite LazyReadbackFacts.trbw_accu in EU. cbn [LazyReadback.trbw_atom] in EU.
  destruct (LazyReadback.trbw w0) as [uw|] eqn:Euw; [|discriminate].
  destruct (LazyReadback.trbws args) as [us|] eqn:Eus; [|discriminate]. injection EU as <-.
  rewrite LazyReadbackWhnf.img_spine_nonatom in EI by first [intros ? ? ?; discriminate | reflexivity].
  rewrite trans_mkApps in EI. cbn [LazyReadback.il_to_tterm trans] in EI.
  destruct (tmkApps_inj _ _ _ _ EI eq_refl eq_refl) as [Eh' Eargs]. injection Eh' as Eq Ec.
  cbn [vspine vhead_val].
  apply (IH c1 c1' _ t _ hc HLc Hw0 Ht0 Hdw (ex_intro _ uw (conj Euw Ec)) rc Hzc).
  match goal with |- vframes_of _ _ _ _ _ (FProj ?pp :: _) _ => replace pp with q by (rewrite <- Eq; reflexivity) end.
  apply vfr_proj with (u := u) (pars := pars) (s := sr).
  rewrite <- ess in Etas. rewrite map_map in Etas. subst tas.
  apply (frame_app args spine l'); [exact Hargs|exact Hds|exact (spine_leaves _ _ (eq_sym ess) Hargs')
    |exact (spine_args_typed hr eq_refl)|exact rl|exists us; split; [exact Eus|exact Eargs]|exact Hfr].
Qed.

(** *** Frozen heads *)

Ltac mkneq := match goal with
  | H : mkApps ?h ?l = ?x |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) H)
  | H : ?x = mkApps ?h ?l |- _ => exfalso; exact (mkApps_head_neq h l x eq_refl eq_refl ltac:(discriminate) (eq_sym H))
  end.

(** A whne term's erasure has a rel, constant, case, projection or
    fixpoint at the bottom of its spine. *)
Lemma whne_trans_head {Γ' w th targs} : EngineSpec.whne_s Σ Γ' w -> trans w = Ast.mkApps th targs -> Ast.isApp th = false ->
  match th with Ast.tRel _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tFix _ _ => False | _ => True end -> False.
Proof.
  intros H E Ha Hth.
  destruct (Normalization.trans_spine_view Ha E) as (h & spine & -> & Hh & [[(Eh & _)|(i & u & l & -> & _)]|(i & k & u & l & -> & _)]).
  all: pose proof (whne_hkind _ _ _ H) as Hk; unfold hkind in Hk; rewrite head_mkApps in Hk.
  - destruct h; try discriminate Hh; cbn in Hk; try lia; rewrite <- Eh in Hth; cbn in Hth; exact Hth.
  - cbn in Hk; lia.
  - cbn in Hk; lia.
Qed.

Lemma pfrag_r {r B} : typing Σ Γr r B -> LazyFrontOk.pfrag declarations (trans r) = true.
Proof.
  intros hr. pose proof HS as (wfΣ' & hInj & translated).
  exact (pfrag_of' (decls := declarations) (Σ := Σ) wfΣ' translated hr).
Qed.

Lemma canon_prod_whne {r B na A B' tas} : typing Σ Γr r B -> EngineSpec.whne_s Σ Γr r ->
  cnn r = IL.mkIApps (IL.Iprod na A B') tas -> False.
Proof.
  intros hr H Ec. pose proof (pfrag_r hr) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans r) (IL.Iprod na A B') tas (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) Ec) as (th & targs & Es & Hna & Eh & _).
  pose proof pf as pf'. rewrite Es in pf'. destruct (LazyEngineFrag.pfrag_mkApps _ _ _ Hna pf') as [pfh _].
  destruct (LazyEngineFrag.ts_inv_prod declarations tb lvl 0 th na A B' (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (A0 & B0 & ->).
  exact (whne_trans_head H Es eq_refl I).
Qed.

Lemma canon_lam_whne {r B na A b tas} : typing Σ Γr r B -> EngineSpec.whne_s Σ Γr r ->
  cnn r = IL.mkIApps (IL.Ilam na A b) tas -> False.
Proof.
  intros hr H Ec. pose proof (pfrag_r hr) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans r) (IL.Ilam na A b) tas (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) Ec) as (th & targs & Es & Hna & Eh & _).
  pose proof pf as pf'. rewrite Es in pf'. destruct (LazyEngineFrag.pfrag_mkApps _ _ _ Hna pf') as [pfh _].
  destruct (LazyReflect.ts_inv_lam declarations tb lvl 0 th na A b (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (A0 & b0 & -> & _).
  exact (whne_trans_head H Es eq_refl I).
Qed.

Lemma canon_ctor_whne {r B c tas} : typing Σ Γr r B -> EngineSpec.whne_s Σ Γr r ->
  cnn r = IL.mkIApps (IL.Ictor c) tas -> False.
Proof.
  intros hr H Ec. pose proof (pfrag_r hr) as pf.
  destruct (LazyReflect.ts_inv_ctor declarations tb lvl 0 (trans r) c tas (LazyFrontOk.pfrag_rfrag _ _ pf) Ec) as (i & k & u & targs & Es & _).
  exact (whne_trans_head H Es eq_refl I).
Qed.

Lemma whne_rel_inv {Γ' i} : EngineSpec.whne_s Σ Γ' (tRel i) -> option_map decl_body (nth_error Γ' i) = Some None.
Proof.
  intros H. remember (tRel i) as x eqn:Ex. destruct H; try discriminate; try mkneq. injection Ex as ->. assumption.
Qed.

Lemma whne_const_inv {Γ' c u} : EngineSpec.whne_s Σ Γ' (tConst c u) ->
  ∑ decl, declared_constant Σ c decl × (decl.(cst_body) = None).
Proof.
  intros H. remember (tConst c u) as x eqn:Ex. destruct H; try discriminate; try mkneq.
  injection Ex as -> ->. exists decl. split; assumption.
Qed.

(** A frozen variable or constant does not reduce. *)
Lemma reds_rel_whne {Γ' i t} : EngineSpec.whne_s Σ Γ' (tRel i) -> reds_a Σ Γ' (tRel i) t -> t = tRel i.
Proof.
  intros H rs. remember (tRel i) as x eqn:Ex. destruct rs as [x|x y z r rs]; [reflexivity|]. subst x. exfalso.
  pose proof (whne_rel_inv H) as Eb.
  remember (tRel i) as x0 eqn:Ex0. destruct r; try discriminate; try mkneq.
  injection Ex0 as ->. rewrite e in Eb. cbn in Eb. rewrite e0 in Eb. discriminate.
Qed.

Lemma reds_const_whne {Γ' c u t} : EngineSpec.whne_s Σ Γ' (tConst c u) -> reds_a Σ Γ' (tConst c u) t -> t = tConst c u.
Proof.
  intros H rs. remember (tConst c u) as x eqn:Ex. destruct rs as [x|x y z r rs]; [reflexivity|]. subst x. exfalso.
  destruct (whne_const_inv H) as (decl' & D' & Eb).
  remember (tConst c u) as x0 eqn:Ex0. destruct r; try discriminate; try mkneq.
  injection Ex0 as -> ->.
  pose proof (PCUICGlobalEnv.declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) d) (declared_constant_to_gen (wfΣ := wfΣ) D')) as ->.
  congruence.
Qed.

Ltac trans_head_inv E :=
  first [ destruct (trans _); discriminate E
        | match type of E with context [map trans ?l] => destruct l; discriminate E end
        | match type of E with trans_prim _ ?p = _ => destruct p as [? []]; discriminate E end ].

Lemma trans_rel_inv h j : trans h = Ast.tRel j -> h = tRel j.
Proof.
  intros E. destruct h; cbn in E; try discriminate; try (injection E as ->; reflexivity).
  all: trans_head_inv E.
Qed.

Lemma trans_const_inv h c u : trans h = Ast.tConst c u -> h = tConst c u.
Proof.
  intros E. destruct h; cbn in E; try discriminate; try (injection E as -> ->; reflexivity).
  all: trans_head_inv E.
Qed.

(** *** The view of a variable or constant atom *)

Lemma FO_Γ : LazyFrontOk.front_ok declarations (trans_local Γ) lvl tb (LazyFront.lp_rd (vp_P P))
  (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_body (vp_P P)) L.
Proof. exact (proj1 (ValueOps.inst_at HS P Γ Hc wΓ)). Qed.

Lemma Hng : forall a, LazyFrontFacts.tbl_mem (LazyFront.lp_lists (vp_P P)) (LazyFront.Latom a) ->
  LazyFront.tb_atom T a < LazyFront.lp_ng (vp_P P).
Proof. pose proof Hc as (_ & Er & _). exact (ValueInstance.f_ng P Er). Qed.

Lemma atom_hyp_view j args acc : L (LazyFront.Latom (LazyFront.AHyp j)) -> j < #|Γ| ->
  vspine P (Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AHyp j))) args) acc = (HLevel (#|Γ| - 1 - j), cons_app args acc) /\
  vhead_val P (Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AHyp j))) args) = Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AHyp j))) [].
Proof.
  intros HLj Hj. pose proof (vctx_len Hc) as Hl. pose proof (ValueView.L_inv P Γ FO_Γ _ HLj) as Hi.
  cbn [LazyReadbackTrans.leaf_inv] in Hi.
  cbn [vspine vhead_val]. unfold atom_view.
  destruct (Nat.ltb_spec j (#|Γ| - #|vp_ctx P|)) as [Hjk|Hjk].
  - assert (Eb : LazyFront.tb_atom tb (LazyFront.AHyp j) = (LazyFront.lp_ng (vp_P P) + (#|Γ| - #|vp_ctx P| - 1 - j))%nat)
      by exact (ValueDepth.tb_at_binder T _ _ j Hjk).
    rewrite Eb. destruct (Nat.leb_spec (LazyFront.lp_ng (vp_P P)) (LazyFront.lp_ng (vp_P P) + (#|Γ| - #|vp_ctx P| - 1 - j))); [|lia].
    split; [f_equal; f_equal; lia|reflexivity].
  - assert (Eb : LazyFront.tb_atom tb (LazyFront.AHyp j) = LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx P|))))
      by exact (ValueDepth.tb_at_hyp T _ _ j Hjk).
    rewrite Eb in Hi |- *. cbn in HLj. destruct HLj as [Hlt|[_ HL0]]; [lia|].
    pose proof (Hng _ HL0) as Hg.
    destruct (Nat.leb_spec (LazyFront.lp_ng (vp_P P)) (LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx P|))))); [lia|].
    unfold vtbd in Hi. cbn [ValueDepth.tb_at LazyFront.tb_atom_of] in Hi.
    destruct (Nat.ltb_spec (LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx P|)))) (LazyFront.lp_ng (vp_P P))); [|lia].
    destruct (LazyFront.tb_atom_of T (LazyFront.tb_atom T (LazyFront.AHyp (j - (#|Γ| - #|vp_ctx P|))))) eqn:Ea; try discriminate.
    injection Hi as Hi. split; [f_equal; f_equal; lia|reflexivity].
Qed.

Lemma atom_const_view c u args acc : L (LazyFront.Latom (LazyFront.AConst c u)) ->
  vspine P (Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AConst c u))) args) acc = (HConst c u, cons_app args acc) /\
  vhead_val P (Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AConst c u))) args) = Taccu (TAid (LazyFront.tb_atom tb (LazyFront.AConst c u))) [].
Proof.
  intros HLa. destruct (ValueView.atom_loaded P Γ FO_Γ Hng (vctx_len Hc) _ HLa ltac:(discriminate)) as (Ea & Hg & Hi).
  cbn [vspine vhead_val]. unfold atom_view. rewrite Ea.
  destruct (Nat.leb_spec (LazyFront.lp_ng (vp_P P)) (LazyFront.tb_atom T (LazyFront.AConst c u))); [lia|].
  rewrite Hi. split; reflexivity.
Qed.

(** The head value of a variable or constant atom, held at the head itself. *)
Lemma id_head_cw g h U' : ILLazyInv.twf_atom (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) (TAid g) ->
  ts 0 (trans h) = IL.Iatom g -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans h)) -> typing Σ Γr h U' ->
  img (IL.Iatom g) = trans h -> holds (Taccu (TAid g) []) h.
Proof.
  intros Ha Eh HLh hh Ei. apply (holds_of_cw P Γ Γr Hc Hcr wΓ wΓr hconv _ h h).
  split; [constructor; [exact Ha|constructor]|]. split.
  { split; [|exact HLh]. change (cnn h) with (ts 0 (trans h)). rewrite Eh.
    exact (ILLazyDecode.td_accu _ [] _ [] (ILLazyDecode.tda_id g) ILLazyDecode.tds_nil). }
  split; [exists U'; exact hh|]. split; [exact (rs_refl _)|].
  exists (IL.Iatom g). split; [reflexivity|exact Ei].
Qed.

Lemma vh_id g args : VHn (Taccu (TAid g) args).
Proof.
  intros r s acc t B hr HL Hw Ht Hd (U & EU & EI) rs Hz Hfr. pose proof HS as (wfΣ' & hInj & translated).
  inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
  assert (Hd2 : exists tas, ILLazyDecode.tdecs args tas /\ IL.mkIApps (IL.Iatom g) tas = cnn r).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2]. inversion Hda; subst.
    exists tas. split; [exact Hds|reflexivity]. }
  clear Hd. destruct Hd2 as (tas & Hds & ETr).
  pose proof (pfrag_r hr) as pf.
  destruct (LazyEngineFrag.ts_atom_spine declarations tb lvl 0 (trans r) g tas (LazyFrontOk.pfrag_rfrag _ _ pf) (eq_sym ETr))
    as (th & targs & Es & Hna & Hfh & [(Eh & Etas & Hnc)|(mfix & i & -> & _ & _)]).
  2:{ exfalso. exact (whne_trans_head (fst Hz) Es eq_refl I). }
  pose proof pf as pf'. pose proof HL as HL'. rewrite Es in pf', HL'.
  destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L th targs Hna pf' HL') as (pfh & HLh & Hargs').
  rewrite LazyReadbackFacts.trbw_accu in EU. cbn [LazyReadback.trbw_atom] in EU.
  destruct (LazyReadback.trbws args) as [us|] eqn:Eus; [|discriminate]. injection EU as <-.
  destruct (LazyEngineFrag.ts_atom_head declarations tb lvl 0 th g Hfh Hna Hnc Eh)
    as [(j & -> & _ & ->)|[(σ & -> & _)|[(c & u & -> & ->)|(i & u & -> & _)]]].
  - (* a variable *)
    rewrite Nat.sub_0_r in Eh, EI, Ha |- *.
    assert (Hj : j < #|Γ|).
    { pose proof (LazyEngineTyped.typed_rel wfΣ' Γr r B hr j targs) as H.
      rewrite Es in H. specialize (H (LazyEngineFrag.tp_refl _)). unfold trans_local in H. rewrite length_map in H.
      rewrite <- Hlen. exact H. }
    destruct (LazyEngineTyped.origin_spine hr Es eq_refl I) as [h [spine [U' [-> [eh [ess hh]]]]]].
    apply trans_rel_inv in eh as ->.
    destruct (reds_mkApps_frozen wfΣ' Γr (tRel j) eq_refl spine s Hz rs) as (h' & l' & -> & rh & rl & Hzh).
    pose proof (reds_rel_whne (fst Hzh) rh) as ->.
    pose proof HLh as HLh0. rewrite LazyReflect.lv_rel in HLh. cbn in HLh.
    inversion HLh as [|? ? HLj _]; subst. rewrite Nat.sub_0_r in HLj.
    pose proof (ValueView.L_inv P Γ FO_Γ _ HLj) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
        rewrite (ValueFrozen.img_atom_spine tb _ _ ltac:(rewrite Hi; discriminate)), Hi in EI.
    rewrite trans_mkApps in EI. cbn [LazyReadback.atom_term trans] in EI.
    destruct (tmkApps_inj _ _ _ _ EI eq_refl eq_refl) as [_ Eargs].
    destruct (atom_hyp_view j args acc HLj Hj) as [Ev Ehv]. rewrite Ev, Ehv. cbn [fst snd].
    constructor. apply (vvo_head _ _ _ _ _ (tRel j) U').
    + replace (tRel j) with (tRel (#|Γ| - 1 - (#|Γ| - 1 - j))) by (f_equal; lia). apply vho_level. lia.
    + exact (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hh).
    + apply (id_head_cw _ (tRel j) U' Ha Eh HLh0 hh).
      pose proof (ValueFrozen.img_atom_spine tb _ [] ltac:(rewrite Hi; discriminate)) as E0. rewrite Hi in E0. etransitivity; [exact E0|]. cbn. rewrite ?Nat.add_0_r. reflexivity.
    + rewrite map_map in Hds.
      apply (frame_app args spine l'); [exact Hargs|exact Hds|exact (spine_leaves _ _ eq_refl Hargs')
        |exact (spine_args_typed hr eq_refl)|exact rl|exists us; split; [exact Eus|exact Eargs]|exact Hfr].
  - exfalso. exact (whne_trans_head (fst Hz) Es eq_refl I).
  - (* a constant *)
    destruct (LazyEngineTyped.origin_spine hr Es eq_refl I) as [h [spine [U' [-> [eh [ess hh]]]]]].
    apply trans_const_inv in eh as ->.
    destruct (reds_mkApps_frozen wfΣ' Γr (tConst c u) eq_refl spine s Hz rs) as (h' & l' & -> & rh & rl & Hzh).
    pose proof (reds_const_whne (fst Hzh) rh) as ->.
    pose proof HLh as HLh0. rewrite LazyReflect.lv_const in HLh.
    inversion HLh as [|? ? HLa _]; subst.
    pose proof (ValueView.L_inv P Γ FO_Γ _ HLa) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
    rewrite (ValueFrozen.img_atom_spine tb _ _ ltac:(rewrite Hi; discriminate)), Hi in EI.
    rewrite trans_mkApps in EI. cbn [LazyReadback.atom_term trans] in EI.
    destruct (tmkApps_inj _ _ _ _ EI eq_refl eq_refl) as [_ Eargs].
    destruct (atom_const_view c u args acc HLa) as [Ev Ehv]. rewrite Ev, Ehv. cbn [fst snd].
    constructor. apply (vvo_head _ _ _ _ _ (tConst c u) U').
    + apply vho_const.
    + exact (context_conversion_typing (wfΣ := wfΣ') hconv wΓ hh).
    + apply (id_head_cw _ (tConst c u) U' Ha Eh HLh0 hh).
      pose proof (ValueFrozen.img_atom_spine tb _ [] ltac:(rewrite Hi; discriminate)) as E0. rewrite Hi in E0. etransitivity; [exact E0|]. cbn. rewrite ?Nat.add_0_r. reflexivity.
    + rewrite map_map in Hds.
      apply (frame_app args spine l'); [exact Hargs|exact Hds|exact (spine_leaves _ _ eq_refl Hargs')
        |exact (spine_args_typed hr eq_refl)|exact rl|exists us; split; [exact Eus|exact Eargs]|exact Hfr].
  - exfalso. exact (whne_trans_head (fst Hz) Es eq_refl I).
Qed.

(** *** Shapes that are never frozen-witnessed *)

(** The program's flags have β and ζ on (the instance runs il2 at
    [lazy_flags]): a closure or let accumulator is not well formed. *)
Lemma F_beta : ILRed.f_beta (LazyFront.lp_F (vp_P P)) = true.
Proof. rewrite (ValueView.EF P Γ FO_Γ). reflexivity. Qed.

Lemma F_zeta : ILRed.f_zeta (LazyFront.lp_F (vp_P P)) = true.
Proof. rewrite (ValueView.EF P Γ FO_Γ). reflexivity. Qed.

Lemma vh_aclos w args : VHn w -> VHn (Taccu (TAclos w) args).
Proof.
  intros _ r s acc t B hr HL Hw. exfalso.
  inversion Hw as [| | | | | |? ? Ha _]; subst. inversion Ha as [|? |? ? Eb _| | | | |]; subst.
  rewrite F_beta in Eb. discriminate.
Qed.

Lemma vh_alet na d A b rho args : VHn (Taccu (TAlet na d A b rho) args).
Proof.
  intros r s acc t B hr HL Hw. exfalso.
  inversion Hw as [| | | | | |? ? Ha _]; subst. inversion Ha as [| | |? ? ? ? ? Ez _ _ _| | | |]; subst.
  rewrite F_zeta in Ez. discriminate.
Qed.

(** A product applied: its witness has a product at the bottom of its spine. *)
Lemma vh_aapp w args : VHn w -> VHn (Taccu (TAapp w) args).
Proof.
  intros _ r s acc t B hr HL Hw Ht Hd _ _ Hz _. exfalso.
  inversion Hw as [| | | | | |? ? Ha _]; subst. inversion Ha as [| | | | | | |na0 vA vB _]; subst.
  assert (Hd2 : exists na tA B' tas, IL.mkIApps (IL.Iprod na tA B') tas = cnn r).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2]. inversion Hda as [| | | | | | |? ? Hdv E3 E4]; subst.
    inversion Hdv as [| | | | | |? ? ? tA ? ? B' _ _ E5 E6|]; subst. do 4 eexists. reflexivity. }
  destruct Hd2 as (na & tA & B' & tas & E). exact (canon_prod_whne hr (fst Hz) (eq_sym E)).
Qed.

(** A constructor accumulator: its witness has a constructor at the
    bottom of its spine. *)
Lemma vh_actor c args : VHn (Taccu (TActor c) args).
Proof.
  intros r s acc t B hr HL Hw Ht Hd _ _ Hz _. exfalso.
  assert (Hd2 : exists tas, IL.mkIApps (IL.Ictor c) tas = cnn r).
  { inversion Hd as [| | | | | | |? ? ta tas Hda Hds E1 E2]. inversion Hda; subst. exists tas. reflexivity. }
  destruct Hd2 as (tas & E). exact (canon_ctor_whne hr (fst Hz) (eq_sym E)).
Qed.

Lemma vh_block c np bt prho fs : VHn (Tblock c np bt prho fs).
Proof.
  intros r s acc t B hr HL Hw Ht Hd _ _ Hz _. exfalso.
  assert (Hd2 : exists tas, IL.mkIApps (IL.Ictor c) tas = cnn r).
  { inversion Hd as [| | | | |? ? ? ? ? es ts0 _ _ _ E1 E2| |]; subst. eexists. reflexivity. }
  destruct Hd2 as (tas & E). exact (canon_ctor_whne hr (fst Hz) (eq_sym E)).
Qed.

Lemma vh_prod na vA vB : VHn (Tprod na vA vB).
Proof.
  intros r s acc t B hr HL Hw Ht Hd _ _ Hz _. exfalso.
  assert (Hd2 : exists tA B', IL.Iprod na tA B' = cnn r).
  { inversion Hd as [| | | | | |? ? ? tA ? ? B' _ _ E1 E2|]; subst. exists tA, B'. reflexivity. }
  destruct Hd2 as (tA & B' & E). exact (canon_prod_whne (tas := []) hr (fst Hz) (eq_sym E)).
Qed.

Lemma vh_clos c rho : VHn (Tclos c rho).
Proof.
  intros r s acc t B hr HL Hw Ht Hd _ _ Hz _. exfalso.
  inversion Hw as [? ? _ _ _ Hl| | | | | |]; subst.
  destruct c as [| | |na A b| | | | | | | |]; try discriminate Hl.
  assert (Hd2 : exists es, ILDecode.dsubst es 0 (IL.Ilam na A b) = cnn r).
  { inversion Hd as [? ? es _ _ _ E1 E2| | | | | | |]; subst. exists es. reflexivity. }
  destruct Hd2 as (es & E). rewrite ILStepCalc.dsubst_lam in E.
  exact (canon_lam_whne (tas := []) hr (fst Hz) (eq_sym E)).
Qed.

Lemma vh_thunk o th : VHn (Tthunk o th).
Proof. intros r s acc t B hr HL Hw Ht. discriminate Ht. Qed.

Lemma vh_bot : VHn Tbot.
Proof. intros r s acc t B hr HL Hw. exfalso. exact (ILLazyInv.twf_not_bot _ _ _ Hw). Qed.

(** *** Partial applications *)

(** (As [ValueHeadFixed.dsubst_fix_rel].) *)
Lemma dsubst_fix_rel' es mfix i d : nth_error mfix i = Some d -> ILRed.fd_rel_ok d = true ->
  exists mfix' d', ILDecode.dsubst es 0 (IL.Ifix mfix i) = IL.Ifix mfix' i /\ nth_error mfix' i = Some d' /\
    IL.fd_rarg d' = IL.fd_rarg d /\ ILRed.fix_rel_ok mfix' i = true.
Proof.
  intros E H. destruct d as [[[na ty] ra] b]. unfold ILDecode.dsubst. cbn [IL.strip IL.isubst]. do 2 eexists. split; [reflexivity|].
  rewrite !nth_error_map, E. cbn. split; [reflexivity|]. split; [reflexivity|].
  unfold ILRed.fix_rel_ok. rewrite !nth_error_map, E. cbn. eapply ILRed.fd_rel_ok_dsubst. exact H.
Qed.

Lemma rfrag_fix_types mfix0 i : LazyReflect.rfrag declarations (Ast.tFix mfix0 i) = true ->
  forallb (fun df => LazyReflect.rfrag declarations df.(TemplateBasicAst.dtype)) mfix0 = true.
Proof.
  intros Hrf. unfold LazyReflect.rfrag in Hrf. cbn [LazyAstLemmas.htest] in Hrf. LazyAstLemmas.bsplit. LazyAstLemmas.fall.
  apply LazyAstLemmas.forallb_Forall_iff.
  match goal with H : Forall _ mfix0 |- _ => eapply Forall_impl; [exact H|] end.
  intros y Hy. cbn beta in Hy. apply andb_prop in Hy as [Hy _]. exact Hy.
Qed.

Lemma trans_fix_inv h m0 i : trans h = Ast.tFix m0 i -> ∑ m, (h = tFix m i) × (m0 = map OriginSyntactic.tred_erased_def m).
Proof.
  intros E. destruct h; try (rewrite OriginSyntactic.tred_trans_fix in E; injection E as E1 E2; subst; eexists; split; reflexivity).
  all: exfalso; cbn in E; try discriminate; trans_head_inv E.
Qed.

(** A partial application.  A closure applied is a λ (never frozen); a
    fixpoint applied past its recursive argument (the skip bit) has a
    relevant constructor there, a fix redex (never frozen).  The
    fixpoint below its recursive argument ([skip = false]) is the case
    left to the caller. *)
Lemma vh_pap f args skip : (forall mfix rho i, f = Tfix mfix rho i -> skip = false -> VHn (Tpap f args skip)) ->
  VHn (Tpap f args skip).
Proof.
  intros Hfix r s acc t B hr HL Hw Ht Hd EU rs Hz Hfr. pose proof HS as (wfΣ' & hInj & translated).
  inversion Hw as [|? ? ? Hwf Hargs Hpap| | | | |]; subst.
  destruct f as [c rho| |mfix rho i| | | | |]; cbn in Hpap; try contradiction.
  - (* a closure *)
    exfalso. inversion Hwf as [? ? _ _ _ Hl| | | | | |]; subst.
    destruct c as [| | |na A b| | | | | | | |]; try discriminate Hl.
    assert (Hd2 : exists es tas, IL.mkIApps (ILDecode.dsubst es 0 (IL.Ilam na A b)) tas = cnn r).
    { inversion Hd as [|? ? ? tf tas Hdf Hds E1 E2| | | | | |]; subst.
      inversion Hdf as [? ? es _ _ _ E3 E4| | | | | | |]; subst. exists es, tas. reflexivity. }
    destruct Hd2 as (es & tas & E). rewrite ILStepCalc.dsubst_lam in E. exact (canon_lam_whne hr (fst Hz) (eq_sym E)).
  - destruct skip; [|exact (Hfix mfix rho i eq_refl eq_refl r s acc t B hr HL Hw Ht Hd EU rs Hz Hfr)].
    exfalso. destruct Hpap as (d & Ed & _ & Hrel & _ & (a & Ea & Hca) & _).
    assert (Hd2 : exists es tas, ILLazyDecode.tdecs args tas /\ IL.mkIApps (ILDecode.dsubst es 0 (IL.Ifix mfix i)) tas = cnn r).
    { inversion Hd as [|? ? ? tf tas Hdf Hds E1 E2| | | | | |]; subst.
      inversion Hdf as [| |? ? ? es _ _ _ E3 E4| | | | |]; subst. exists es, tas. split; [exact Hds|reflexivity]. }
    destruct Hd2 as (es & tas & Hds & E).
    destruct (dsubst_fix_rel' es mfix i d Ed Hrel) as (mfix' & d' & Edf & Ed' & Er & Hrel').
    rewrite Edf in E. pose proof (pfrag_r hr) as pf.
    destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans r) (IL.Ifix mfix' i) tas (LazyFrontOk.pfrag_rfrag _ _ pf)
      ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym E)) as (th & targs & Es & Hna & Eh & Etas).
    pose proof pf as pf'. rewrite Es in pf'. destruct (LazyEngineFrag.pfrag_mkApps _ _ _ Hna pf') as [pfh _].
    destruct (LazyReflect.ts_inv_fix declarations tb lvl 0 th mfix' i (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (mfix0 & -> & Em').
    assert (Hrel0 : TemplateRed.tred_fix_relevance mfix0 i = Some Relevant).
    { apply (LazyReflect.fix_rel_ok_ts declarations tb lvl 0); [exact (rfrag_fix_types _ _ (LazyFrontOk.pfrag_rfrag _ _ pfh))|].
      replace (LazyReflect.fixmap declarations tb lvl 0 mfix0) with mfix' by (rewrite Em'; reflexivity). exact Hrel'. }
    destruct (LazyEngineTyped.origin_spine hr Es eq_refl I) as [h [spine [U' [-> [eh [ess hh]]]]]].
    destruct (trans_fix_inv _ _ _ eh) as (m & -> & Em0).
    (* the recursive argument *)
    rewrite Em', nth_error_map in Ed'. destruct (nth_error mfix0 i) as [df|] eqn:Edf0; [|discriminate].
    injection Ed' as <-. cbn [IL.fd_rarg] in Er.
    rewrite Em0, nth_error_map in Edf0. destruct (nth_error m i) as [dm|] eqn:Edm; [|discriminate].
    injection Edf0 as <-. cbn [OriginSyntactic.tred_erased_def TemplateBasicAst.rarg] in Er.
    assert (Unf : unfold_fix m i = Some (rarg dm, subst0 (fix_subst m) (dbody dm))) by (unfold unfold_fix; rewrite Edm; reflexivity).
    destruct (ILLazyDecode.tdecs_nth _ _ _ _ Hds Ea) as (ta & Eta & Hda).
    rewrite Etas, <- ess, map_map, nth_error_map, <- Er in Eta.
    destruct (nth_error spine (rarg dm)) as [arg|] eqn:Earg; [|discriminate]. cbn [option_map] in Eta. injection Eta as <-.
    pose proof (ValueFrozen.fix_arg_relevance wfΣ' hInj hr Unf Earg) as Hra. rewrite <- Em0, Hrel0 in Hra.
    injection Hra as Hra.
    pose proof (frozen_fix_arg _ _ _ _ _ _ _ Hz Unf Earg (eq_sym Hra)) as Hza.
    pose proof (fst (OriginReady.spine_argument_typing hr Earg)) as harg.
    destruct a as [| | | |c np bt prho fs| |[| | | | | | |] aargs|]; try discriminate Hca.
    + inversion Hda as [| | | | |? ? ? ? ? es' ts0 _ _ _ E1 E2| |]; subst.
      exact (canon_ctor_whne harg (fst Hza) (eq_sym E2)).
    + assert (Hd3 : exists tas', IL.mkIApps (IL.Ictor n) tas' = cnn arg.(aa_arg)).
      { inversion Hda as [| | | | | | |? ? ta' tas' Hda' _ E1 E2]. inversion Hda'; subst. exists tas'. exact E2. }
      destruct Hd3 as (tas' & E3). exact (canon_ctor_whne harg (fst Hza) (eq_sym E3)).
Qed.

End Spine.
