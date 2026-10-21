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
From MetaRocq.Lazy Require ValueWhnf ValueFrozen Red1aCtx.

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

End Spine.
