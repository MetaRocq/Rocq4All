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
